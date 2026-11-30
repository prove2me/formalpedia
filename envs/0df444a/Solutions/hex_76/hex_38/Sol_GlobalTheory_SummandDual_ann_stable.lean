-- Prove2me | solution 1 for GlobalTheory.SummandDual.ann_stable
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:16:30.14307+00:00
-- url     : https://prove2.me/submissions/27328fc5-d07f-4949-9a53-d1c8d400d4f2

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
variable {G : Type} [Group G] (T U : Fin a → (G →* Matrix (Fin n) (Fin n) LL)) (χ : G → LL)
theorem _root_.solution (hU : ∀ b g, U b g = χ g • (T b g⁻¹).transpose) (C : Submodule LL (Fin a → Fin n → LL))
    (hC : ∀ g, ∀ u ∈ C, (fun b => (T b g).mulVec (u b)) ∈ C) (g : G) (u' : Fin a → Fin n → LL)
    (hu' : u' ∈ ann C) : (fun b => (U b g).mulVec (u' b)) ∈ ann C  := by
  intro u hu
  have hv : (fun b => (T b g⁻¹).mulVec (u b)) ∈ C := hC g⁻¹ u hu
  have e : u = fun b => (T b g).mulVec ((fun b => (T b g⁻¹).mulVec (u b)) b) := by
    funext b
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  show pr LL a n u (fun b => (U b g).mulVec (u' b)) = 0
  conv_lhs => rw [e]
  rw [aux_pr_equiv T U χ hU]
  have := hu' _ hv
  rw [this, mul_zero]

