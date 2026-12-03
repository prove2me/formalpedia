-- Prove2me | solution 1 for GlobalTheory.keyIn_normal_form_and_archimedean_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:13.800402+00:00
-- url     : https://prove2.me/submissions/22d00e4b-5462-4bdc-98fb-a6b6199bfeaa

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_be.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsThetaFnAndNeZeroOfIsFn
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_VolumeFundamentalDomainPeriodLattice
import Definitions.hex_f3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SetIntegralPeriodLatticeEqVolumeMulCube
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Theorems.hex_19.hex_eb.Thm_GlobalTheory_KeyNormalForm_normal_form_of_parts
import Theorems.hex_25.hex_ef.Thm_GlobalTheory_exists_eq_mul_canonical_theta_of_sign_multiplier
import Theorems.hex_6f.hex_db.Thm_GlobalTheory_isDiff_sum_smul_of_isLieComb
import Theorems.hex_25.hex_ba.Thm_GlobalTheory_isThetaFn_and_ne_zero_of_isFn
import Theorems.hex_23.hex_15.Thm_GlobalTheory_setIntegral_periodLattice_eq_volume_mul_cube
import Theorems.hex_ec.hex_7b.Thm_GlobalTheory_unimodular_and_tangent_of_isAH
import Theorems.hex_9a.hex_5a.Thm_GlobalTheory_volume_fundamentalDomain_periodLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ThetaUnifAV → ∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (Hm W : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (χ : u.Λ → ℂ)
      (θ : (Fin x.P.g → ℂ) → ℂ) (Fd : Set (Fin x.P.g → ℂ)) (nth nη : ℝ),
      u.IsAH Hm χ → u.IsRig x.rig → u.IsFn x.th θ → (∀ i, u.IsDiff (W i) (x.v i)) →
      IsAddFundamentalDomain u.Λ Fd volume →
      nth = (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (z ⬝ᵥ Hm.mulVec (star z)).re)) / (volume Fd).toReal →
      nη = (volume Fd).toReal / (Real.pi ^ x.P.g * ‖W.det‖ ^ 2) →
      ∃ (u' : HolUnif x.P.A x.P.L x.P.g) (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ),
        τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
        (∀ z, z ∈ u'.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧
        u'.IsRig x.rig ∧ c ≠ 0 ∧ u'.IsFn x.th (fun z => c * thetaChar τ a b z) ∧ M.det ≠ 0 ∧
        (∀ i, u'.IsDiff ((2 * Real.pi * Complex.I)⁻¹ • M i) (x.v i)) ∧
        ‖M.det ^ 4 / c ^ 8‖ * nth ^ 4 * nη ^ 2 = (2 * Real.pi) ^ (2 * x.P.g) :=
  KeyNormalForm.normal_form_of_parts unimodular_and_tangent_of_isAH isDiff_sum_smul_of_isLieComb
    isThetaFn_and_ne_zero_of_isFn exists_eq_mul_canonical_theta_of_sign_multiplier
    volume_fundamentalDomain_periodLattice setIntegral_periodLattice_eq_volume_mul_cube
end GlobalTheory
