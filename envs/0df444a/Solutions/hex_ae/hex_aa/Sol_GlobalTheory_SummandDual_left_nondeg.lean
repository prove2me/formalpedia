-- Prove2me | solution 1 for GlobalTheory.SummandDual.left_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:16:29.233003+00:00
-- url     : https://prove2.me/submissions/2a2534cb-11be-4513-8d88-acf7ad0355de

import Definitions.hex_c0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankEqOfNondegenerate
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestriction
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualFamiliesContinuous
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory GlobalTheory.SummandDual Matrix

section
variable {LL : Type} [Field LL] {a n : ℕ}

theorem aux_pr (x y : Fin a → Fin n → LL) : pr LL a n x y = ∑ b, x b ⬝ᵥ y b := rfl

theorem aux_pr_single (b : Fin a) (k : Fin n) (u' : Fin a → Fin n → LL) :
    pr LL a n (Pi.single b (Pi.single k 1)) u' = u' b k := by
  rw [aux_pr, Finset.sum_eq_single b]
  · rw [Pi.single_eq_same, single_dotProduct, one_mul]
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, zero_dotProduct]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem aux_decomp (u : Fin a → Fin n → LL) :
    u = ∑ b, ∑ k, u b k • (Pi.single b (Pi.single k 1) : Fin a → Fin n → LL) := by
  funext c l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk), mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  · intro d _ hd
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Pi.single_eq_of_ne (Ne.symm hd)]
    simp
  · intro h; exact absurd (Finset.mem_univ c) h

theorem aux_exists_rep (φ : (Fin a → Fin n → LL) →ₗ[LL] LL) :
    ∃ u' : Fin a → Fin n → LL, ∀ u, φ u = pr LL a n u u' := by
  refine ⟨fun b k => φ (Pi.single b (Pi.single k 1)), fun u => ?_⟩
  have e : φ = (pr LL a n).flip (fun b k => φ (Pi.single b (Pi.single k 1))) := by
    refine LinearMap.ext (fun v => ?_)
    conv_lhs => rw [aux_decomp v]
    conv_rhs => rw [aux_decomp v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, map_smul, LinearMap.flip_apply, aux_pr_single]
  exact LinearMap.congr_fun e u

theorem aux_zero_of (u' : Fin a → Fin n → LL) (h : ∀ u, pr LL a n u u' = 0) : u' = 0 := by
  funext b k
  rw [← aux_pr_single b k u', h]
  rfl

theorem aux_pr_equiv {G : Type} [Group G] (T U : Fin a → (G →* Matrix (Fin n) (Fin n) LL)) (χ : G → LL)
    (hU : ∀ b g, U b g = χ g • (T b g⁻¹).transpose) (g : G) (u u' : Fin a → Fin n → LL) :
    pr LL a n (fun b => (T b g).mulVec (u b)) (fun b => (U b g).mulVec (u' b)) = χ g * pr LL a n u u' := by
  rw [aux_pr, aux_pr, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [hU, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mulVec]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.SummandDual
variable {LL : Type} [Field LL] {a n : ℕ}
theorem _root_.solution (R C : Submodule LL (Fin a → Fin n → LL)) (hRC : IsCompl R C) (u : Fin a → Fin n → LL)
    (hu : u ∈ R) (h : ∀ u' ∈ ann C, pr LL a n u u' = 0) : u = 0  := by
  funext b k
  let π := Submodule.projectionOnto R C hRC
  let φ : (Fin a → Fin n → LL) →ₗ[LL] LL :=
    (LinearMap.proj k).comp ((LinearMap.proj b).comp (R.subtype.comp π))
  obtain ⟨u', hu'⟩ := aux_exists_rep φ
  have hann : u' ∈ ann C := by
    intro y hy
    show pr LL a n y u' = 0
    rw [← hu']
    have : π y = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hRC).mpr hy
    show ((π y : Fin a → Fin n → LL)) b k = 0
    rw [this]; rfl
  have h1 := h u' hann
  rw [← hu'] at h1
  have h2 : π u = ⟨u, hu⟩ := Submodule.projectionOnto_apply_left hRC ⟨u, hu⟩
  have h3 : ((π u : Fin a → Fin n → LL)) b k = 0 := h1
  rw [h2] at h3
  exact h3

