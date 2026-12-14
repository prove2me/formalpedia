-- Prove2me | solution 1 for IntADSat.prop_A_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:31:56.618641+00:00
-- url     : https://prove2.me/submissions/58ad653c-a769-444e-8bd6-44dce5d84391

import Mathlib
import Definitions.hex_dd.hex_b9.Def_UniformADProbes_Trace_algebra
import Definitions.hex_cf.hex_a3.Def_IntADSat_wordModule

set_option autoImplicit false
open UniformADProbes.Trace

open IntADSat
open Matrix

namespace P2M_546fa469

variable {K : Type} [Field K] {n : ℕ}

lemma wordEval_of_mul (H M : Matrix (Fin n) (Fin n) K) (b : Bool) (w : Word) :
    wordEval H M (FreeMonoid.of b * w) = (if b then M else H) * wordEval H M w := by
  simp [wordEval, FreeMonoid.toList_mul, FreeMonoid.toList_of]

lemma wordEval_one' (H M : Matrix (Fin n) (Fin n) K) : wordEval H M 1 = 1 := by
  simp [wordEval]

/-- For a symmetric matrix, `(X u) ⬝ w = u ⬝ (X w)`. -/
lemma symm_dot {X : Matrix (Fin n) (Fin n) K} (hX : Xᵀ = X) (u w : Fin n → K) :
    (X *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (X *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX]

lemma span_invariant (H M : Matrix (Fin n) (Fin n) K) (e : Fin n → K) (b : Bool) :
    ∀ v ∈ Submodule.span K (Set.range fun w : Word => (wordEval H M w) *ᵥ e),
      (if b then M else H) *ᵥ v ∈
        Submodule.span K (Set.range fun w : Word => (wordEval H M w) *ᵥ e) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨FreeMonoid.of b * w, ?_⟩
    simp only [wordEval_of_mul, Matrix.mulVec_mulVec]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

lemma main (H M : Matrix (Fin n) (Fin n) K) (hH : Hᵀ = H) (hM : Mᵀ = M) :
    Submodule.span K (Set.range fun w : Word => (wordEval H M w) *ᵥ (fun _ => (1:K))) ≠ ⊤ ↔
      ∃ W : Submodule K (Fin n → K), W ≠ ⊥ ∧ (∀ w ∈ W, ∑ i, w i = 0) ∧
        (∀ w ∈ W, H *ᵥ w ∈ W) ∧ (∀ w ∈ W, M *ᵥ w ∈ W) := by
  set S := Submodule.span K (Set.range fun w : Word => (wordEval H M w) *ᵥ (fun _ => (1:K)))
    with hS
  have he : (fun _ => (1:K)) ∈ S := by
    apply Submodule.subset_span
    exact ⟨1, by simp [wordEval_one']⟩
  constructor
  · intro hne
    obtain ⟨φ, hφ0, hφS⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
    let f : Fin n → K := fun i => φ (fun j => if i = j then 1 else 0)
    have hφf : ∀ v, φ v = v ⬝ᵥ f := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp [dotProduct, f, smul_eq_mul]
    let W : Submodule K (Fin n → K) :=
      { carrier := {w | ∀ m ∈ S, m ⬝ᵥ w = 0}
        add_mem' := fun {a b} ha hb m hm => by
          rw [dotProduct_add, ha m hm, hb m hm, add_zero]
        zero_mem' := fun m _ => dotProduct_zero m
        smul_mem' := fun c x hx m hm => by
          rw [dotProduct_smul, hx m hm, smul_zero] }
    have hmemW : ∀ w, w ∈ W ↔ ∀ m ∈ S, m ⬝ᵥ w = 0 := fun w => Iff.rfl
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro hW
      apply hφ0
      have hf : f ∈ W := (hmemW f).2 fun m hm => by
        rw [← hφf]; exact hφS hm
      rw [hW, Submodule.mem_bot] at hf
      ext v
      simp [hφf, hf]
    · intro w hw
      have := (hmemW w).1 hw _ he
      simpa [dotProduct] using this
    · intro w hw
      refine (hmemW _).2 fun m hm => ?_
      rw [← symm_dot hH]
      exact (hmemW w).1 hw _ (by simpa using span_invariant H M _ false m hm)
    · intro w hw
      refine (hmemW _).2 fun m hm => ?_
      rw [← symm_dot hM]
      exact (hmemW w).1 hw _ (by simpa using span_invariant H M _ true m hm)
  · rintro ⟨W, hW0, hWsum, hWH, hWM⟩ hS_top
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have key : ∀ l : List Bool, ∀ w ∈ W,
        ((l.foldr (fun b z => (if b then M else H) * z) (1 : Matrix (Fin n) (Fin n) K)) *ᵥ
          (fun _ => (1:K))) ⬝ᵥ w = 0 := by
      intro l
      induction l with
      | nil =>
        intro w hw
        simpa [dotProduct] using hWsum w hw
      | cons b l ih =>
        intro w hw
        rw [List.foldr_cons, ← Matrix.mulVec_mulVec]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          rw [symm_dot hH]
          exact ih _ (hWH w hw)
        · simp only [if_true]
          rw [symm_dot hM]
          exact ih _ (hWM w hw)
    have hall : ∀ v ∈ S, v ⬝ᵥ w = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, rfl⟩ := hx
        exact key u.toList w hwW
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    apply hw0
    ext i
    have := hall (Pi.single i 1) (hS_top ▸ Submodule.mem_top)
    simpa using this

end P2M_546fa469

theorem solution (K : Type) [Field K] {n : ℕ} (G : SimpleGraph (Fin n)) :
    wordModule K G ≠ ⊤ ↔
      ∃ W : Submodule K (Fin n → K), W ≠ ⊥ ∧ (∀ w ∈ W, ∑ i, w i = 0) ∧
        (∀ w ∈ W, ((adjacency G).map (Int.cast : ℤ → K)).mulVec w ∈ W) ∧
        (∀ w ∈ W, ((degreeMatrix G).map (Int.cast : ℤ → K)).mulVec w ∈ W) := by
  have h1 : ((adjacency G).map (Int.cast : ℤ → K))ᵀ = (adjacency G).map (Int.cast : ℤ → K) := by
    rw [← Matrix.transpose_map]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, adjacency]
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ G.Adj j i := fun h' => h h'.symm
      simp [h, h']
  have h2 : ((degreeMatrix G).map (Int.cast : ℤ → K))ᵀ =
      (degreeMatrix G).map (Int.cast : ℤ → K) := by
    rw [← Matrix.transpose_map]
    simp [degreeMatrix]
  unfold wordModule
  exact P2M_546fa469.main _ _ h1 h2
