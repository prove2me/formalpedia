-- Prove2me | solution 1 for QAdvOpNorm.fact_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:14:32.971547+00:00
-- url     : https://prove2.me/submissions/ce64ccbd-cad8-4012-82aa-3051b3b7eacc

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open QAdvOpNorm

namespace Fact24Aux

/-- `ω_M^a ω_M^b = ω_M^{a+b}`. -/
lemma omega_add (M a b : ℕ) : omega M a * omega M b = omega M (a + b) := by
  unfold omega
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The matrix of the orthogonal projection acts as the projection. -/
lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = WithLp.ofLp (K.starProjection (WithLp.toLp 2 w)) := by
  have h := Matrix.ofLp_toEuclideanCLM (n := ι) (𝕜 := ℂ) (projMat K) (WithLp.toLp 2 w)
  rw [WithLp.ofLp_toLp] at h
  rw [← h]
  unfold projMat
  rw [StarAlgEquiv.apply_symm_apply]

lemma projMat_fixed_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = w ↔ WithLp.toLp 2 w ∈ K := by
  rw [projMat_mulVec, ← Submodule.starProjection_eq_self_iff]
  constructor
  · intro h
    have := congrArg (WithLp.toLp 2) h
    rwa [WithLp.toLp_ofLp] at this
  · intro h
    rw [h, WithLp.ofLp_toLp]

lemma tensorId_mulVec {ι R : Type} [Fintype ι] [Fintype R] [DecidableEq R]
    (X : Matrix ι ι ℂ) (v : ι × R → ℂ) (H : ι) (r : R) :
    (tensorId R X *ᵥ v) (H, r) = (X *ᵥ (fun H' => v (H', r))) H := by
  simp only [tensorId, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun H' _ => ?_)
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    have : r ≠ r' := fun h => hr' h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma tensor_fixed_iff {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (v : ι × R → ℂ) :
    tensorId R (projMat K) *ᵥ v = v ↔ ∀ r, WithLp.toLp 2 (fun H => v (H, r)) ∈ K := by
  constructor
  · intro h r
    rw [← projMat_fixed_iff]
    funext H
    have := congrFun h (H, r)
    rw [tensorId_mulVec] at this
    exact this
  · intro h
    funext ⟨H, r⟩
    rw [tensorId_mulVec]
    have := (projMat_fixed_iff K (fun H' => v (H', r))).mpr (h r)
    exact congrFun this H



/-- Multiplication by the phase `ω_N^{u H(x)}` on `ℂ^{S_N}` as a linear map. -/
noncomputable def phaseMul (N : ℕ) (x : Fin N) (u : Fin N) :
    EuclideanSpace ℂ (Equiv.Perm (Fin N)) →ₗ[ℂ] EuclideanSpace ℂ (Equiv.Perm (Fin N)) where
  toFun w := WithLp.toLp 2 (fun H => omega N ((u : ℕ) * (H x : ℕ)) * w H)
  map_add' w w' := by
    ext H; simp only [PiLp.toLp_apply, PiLp.add_apply]; ring
  map_smul' c w := by
    ext H; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma phaseMul_apply (N : ℕ) (x u : Fin N) (w : EuclideanSpace ℂ (Equiv.Perm (Fin N)))
    (H : Equiv.Perm (Fin N)) : (phaseMul N x u w) H = omega N ((u : ℕ) * (H x : ℕ)) * w H := rfl

/-- The normalisation constant of `|v_α⟩`. -/
noncomputable def cst (N : ℕ) (α : Fin N → Option (Fin N)) : ℂ :=
  ((Real.sqrt ((Nat.factorial (N - ppSize α) : ℕ) : ℝ))⁻¹ : ℂ)

lemma cst_ne_zero (N : ℕ) (α : Fin N → Option (Fin N)) : cst N α ≠ 0 := by
  unfold cst
  have h : (0 : ℝ) < Real.sqrt ((Nat.factorial (N - ppSize α) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
  exact inv_ne_zero (by exact_mod_cast h.ne')

open Classical in
lemma vState_apply (N : ℕ) (α : Fin N → Option (Fin N)) (H : Equiv.Perm (Fin N)) :
    (vState N α) H = if ppConsistent α H then cst N α else 0 := by
  first
  | rfl
  | (unfold vState cst; rfl)

lemma mem_permL (N P : ℕ) (α : Fin N → Option (Fin N)) (hα : IsPartialPerm α)
    (hs : ppSize α ≤ P) : vState N α ∈ permL N P :=
  Submodule.subset_span ⟨⟨α, hα, hs⟩, rfl⟩

lemma permL_mono (N P : ℕ) : permL N P ≤ permL N (P + 1) := by
  unfold permL
  apply Submodule.span_mono
  rintro _ ⟨⟨α, hα, hs⟩, rfl⟩
  exact ⟨⟨α, hα, by omega⟩, rfl⟩

/-- Extending a partial permutation by `x ↦ z` with `x ∉ dom α`, `z ∉ range α`. -/
lemma extend_isPartialPerm (N : ℕ) (α : Fin N → Option (Fin N)) (hα : IsPartialPerm α)
    (x z : Fin N) (hz : ∀ y, α y ≠ some z) :
    IsPartialPerm (Function.update α x (some z)) := by
  intro a b w ha hb
  by_cases hax : a = x
  · by_cases hbx : b = x
    · rw [hax, hbx]
    · rw [hax, Function.update_self] at ha
      rw [Function.update_of_ne hbx] at hb
      cases ha
      exact absurd hb (hz b)
  · by_cases hbx : b = x
    · rw [hbx, Function.update_self] at hb
      rw [Function.update_of_ne hax] at ha
      cases hb
      exact absurd ha (hz a)
    · rw [Function.update_of_ne hax] at ha
      rw [Function.update_of_ne hbx] at hb
      exact hα a b w ha hb

lemma extend_size (N : ℕ) (α : Fin N → Option (Fin N)) (x z : Fin N) (hx : α x = none) :
    ppSize (Function.update α x (some z)) = ppSize α + 1 := by
  unfold ppSize
  have : (Finset.univ.filter fun y => ((Function.update α x (some z)) y).isSome) =
      insert x (Finset.univ.filter fun y => (α y).isSome) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [Function.update_of_ne hyx]; simp [hyx]
  rw [this, Finset.card_insert_of_notMem]
  simp [hx]

lemma extend_consistent (N : ℕ) (α : Fin N → Option (Fin N)) (x z : Fin N) (hx : α x = none)
    (H : Equiv.Perm (Fin N)) :
    ppConsistent (Function.update α x (some z)) H ↔ ppConsistent α H ∧ H x = z := by
  constructor
  · intro h
    refine ⟨fun y w hy => ?_, h x z (by rw [Function.update_self])⟩
    have hyx : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
    exact h y w (by rw [Function.update_of_ne hyx]; exact hy)
  · rintro ⟨h1, h2⟩ y w hy
    by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self] at hy
      cases hy
      exact h2
    · rw [Function.update_of_ne hyx] at hy
      exact h1 y w hy

/-- One query maps `L^perm_P` into `L^perm_{P+1}`. -/
lemma phaseMul_vState_mem (N P : ℕ) (x u : Fin N) (α : Fin N → Option (Fin N))
    (hα : IsPartialPerm α) (hs : ppSize α ≤ P) :
    phaseMul N x u (vState N α) ∈ permL N (P + 1) := by
  classical
  rcases hx : α x with _ | z0
  · -- `x ∉ dom α`: split according to the value `H(x) = z`
    set S : Finset (Fin N) := Finset.univ.filter (fun z => ∀ y, α y ≠ some z) with hSdef
    have heq : phaseMul N x u (vState N α) =
        ∑ z ∈ S, (omega N ((u : ℕ) * (z : ℕ)) * cst N α / cst N (Function.update α x (some z))) •
          vState N (Function.update α x (some z)) := by
      ext H
      rw [phaseMul_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
      simp_rw [vState_apply]
      by_cases hc : ppConsistent α H
      · rw [if_pos hc]
        have hHS : H x ∈ S := by
          rw [hSdef, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
          have := hc y (H x) hy
          have hyx : y = x := H.injective this
          rw [hyx, hx] at hy
          cases hy
        rw [Finset.sum_eq_single (H x)]
        · rw [if_pos ((extend_consistent N α x (H x) hx H).mpr ⟨hc, rfl⟩)]
          field_simp [cst_ne_zero N (Function.update α x (some (H x)))]
        · intro z _ hz
          rw [if_neg (fun h => hz ((extend_consistent N α x z hx H).mp h).2.symm)]
          ring
        · intro h; exact absurd hHS h
      · rw [if_neg hc, mul_zero]
        symm
        refine Finset.sum_eq_zero (fun z _ => ?_)
        rw [if_neg (fun h => hc ((extend_consistent N α x z hx H).mp h).1)]
        ring
    rw [heq]
    refine Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ ?_)
    rw [hSdef, Finset.mem_filter] at hz
    apply mem_permL
    · exact extend_isPartialPerm N α hα x z hz.2
    · rw [extend_size N α x z hx]; omega
  · -- `x ∈ dom α`: the phase is constant on the support of `|v_α⟩`
    have heq : phaseMul N x u (vState N α) = omega N ((u : ℕ) * (z0 : ℕ)) • vState N α := by
      ext H
      rw [phaseMul_apply, PiLp.smul_apply, smul_eq_mul, vState_apply]
      by_cases hc : ppConsistent α H
      · rw [if_pos hc, hc x z0 hx]
      · rw [if_neg hc]; ring
    rw [heq]
    exact Submodule.smul_mem _ _ (permL_mono N P (mem_permL N P α hα hs))

lemma phaseMul_mem (N P : ℕ) (x u : Fin N) (w : EuclideanSpace ℂ (Equiv.Perm (Fin N)))
    (hw : w ∈ permL N P) : phaseMul N x u w ∈ permL N (P + 1) := by
  have hle : permL N P ≤ (permL N (P + 1)).comap (phaseMul N x u) := by
    conv_lhs => unfold permL
    rw [Submodule.span_le]
    rintro _ ⟨⟨α, hα, hs⟩, rfl⟩
    exact phaseMul_vState_mem N P x u α hα hs
  exact hle hw

end Fact24Aux

open Fact24Aux in
/-- Fact 2.4 (Database size increase for random permutations [ABC+26]; arXiv:2609.37467v1,
p. 12). Let `R` contain the query registers and any auxiliary registers. For every integer
`P ≥ 0`, a phase-oracle query `O` on `OR` satisfies `O(L^perm_P ⊗ H_R) ⊆ L^perm_{P+1} ⊗ H_R`
(QRPM, `H ∈ S_N`, responses in `Z_N`). The query registers of `R` are read off by the label map
`q : R → [N] × Z_N`. -/
theorem solution (N : ℕ) (hN : 0 < N) (R : Type) [Fintype R] [DecidableEq R]
    (q : R → Fin N × Fin N) (P : ℕ) (v : Equiv.Perm (Fin N) × R → ℂ)
    (hv : tensorId R (projMat (permL N P)) *ᵥ v = v) :
    tensorId R (projMat (permL N (P + 1))) *ᵥ ((qrpmSpace N hN).purPhaseOp q *ᵥ v) =
      (qrpmSpace N hN).purPhaseOp q *ᵥ v := by

  rw [tensor_fixed_iff] at hv
  refine (tensor_fixed_iff (permL N (P + 1)) _).mpr ?_
  intro r
  have hmem := phaseMul_mem N P (q r).1 (q r).2 _ (hv r)
  convert hmem using 1
  ext H
  simp only [phaseMul, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  simp only [OracleSpace.purPhaseOp]
  erw [Matrix.mulVec_diagonal]
  rfl
