-- Prove2me | solution 1 for QuadMatIneq.Stabilization.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:56:02.024999+00:00
-- url     : https://prove2.me/submissions/56769973-2b42-4d87-9c56-e602c2de09b0

import Mathlib
import Definitions.hex_76.hex_9f.Def_QuadMatIneq_Stabilization_QMI

open Matrix

theorem solution {k : ℕ} (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hS : S.PosSemidef)
    (x : Fin (k + 1) → ℝ) (hx : x ≠ 0) :
    ∃ Xb : Matrix (Fin (k + 1)) (Fin k) ℝ,
      (x ᵥ* S) ᵥ* Xb = 0 ∧
        IsUnit (Matrix.of fun i : Fin (k + 1) => (Fin.cons (x i) (Xb i) : Fin (k + 1) → ℝ)) := by
  set u := x ᵥ* S with hu
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => u ⬝ᵥ y
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun c a => by simp [dotProduct_smul] }
  have hf : ∀ y, f y = u ⬝ᵥ y := fun _ => rfl
  obtain ⟨W, hWc, hWk⟩ : ∃ W : Submodule ℝ (Fin (k + 1) → ℝ),
      IsCompl (ℝ ∙ x) W ∧ W ≤ LinearMap.ker f := by
    by_cases hfx : f x = 0
    · have h1 : x ⬝ᵥ (S *ᵥ x) = 0 := by rw [dotProduct_mulVec, ← hf, hfx]
      have h2 : S *ᵥ x = 0 := (hS.dotProduct_mulVec_zero_iff x).1 (by simpa using h1)
      have hST : Sᵀ = S := by
        have := hS.isHermitian.eq
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      have hu0 : u = 0 := by rw [hu, ← mulVec_transpose, hST, h2]
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ x)
      refine ⟨W, hW, fun y _ => ?_⟩
      simp [LinearMap.mem_ker, hf, hu0]
    · refine ⟨LinearMap.ker f, ⟨?_, ?_⟩, le_rfl⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro y hy
        obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
        rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at hy2
        rcases hy2 with h | h
        · simp [h]
        · exact absurd h hfx
      · rw [codisjoint_iff]
        exact f.span_singleton_sup_ker_eq_top hfx
  have hdim : Module.finrank ℝ W = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hWc
    rw [finrank_span_singleton hx, Module.finrank_fin_fun] at h
    omega
  let b : Module.Basis (Fin k) ℝ W := Module.finBasisOfFinrankEq ℝ W hdim
  refine ⟨Matrix.of fun i j => (b j : Fin (k + 1) → ℝ) i, ?_, ?_⟩
  · ext j
    have : f (b j) = 0 := hWk (b j).2
    rw [hf] at this
    simpa [vecMul, dotProduct] using this
  · rw [← linearIndependent_cols_iff_isUnit]
    have hcol : (Matrix.of fun i : Fin (k + 1) =>
        (Fin.cons (x i) ((Matrix.of fun i j => (b j : Fin (k + 1) → ℝ) i) i) :
          Fin (k + 1) → ℝ)).col =
        Fin.cons x (fun j => (b j : Fin (k + 1) → ℝ)) := by
      ext j i
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.col]
    rw [hcol, linearIndependent_finCons]
    have hli : LinearIndependent ℝ (fun j => (b j : Fin (k + 1) → ℝ)) :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    refine ⟨hli, ?_⟩
    have hspan : Submodule.span ℝ (Set.range fun j => (b j : Fin (k + 1) → ℝ)) = W := by
      change Submodule.span ℝ (Set.range (W.subtype ∘ b)) = W
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    rw [hspan]
    intro hxW
    have : x ∈ (ℝ ∙ x) ⊓ W := Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self x, hxW⟩
    rw [hWc.inf_eq_bot, Submodule.mem_bot] at this
    exact hx this
