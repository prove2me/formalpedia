-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.TestRest.isFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:27.864163+00:00
-- url     : https://prove2.me/submissions/389a34e4-88fd-4413-a3e5-468cfee87816

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Definitions.hex_c1.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePowerSumMulZeroStatement
import Definitions.hex_11.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RemainderTermSummableStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_dc.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBound
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_permExp_degree
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_degFl_permExp
import Theorems.hex_9a.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_rli_rl
import Theorems.hex_a9.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_flagI_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_flagI_rl
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_psumAt_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_T_flag_degree_power_sum_mul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TestRest
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {f j k : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
theorem _root_.solution (e : Ψ ≃ Fin f) (hf : Fintype.card Ψ = f) : RestTerms.IsFlagIntegral f j k (flagI e j k) where
  kills m τ G h1 _ _ := by
    obtain ⟨t, rfl⟩ := e.surjective τ
    rw [flagI_apply, psumAt_eq, map_mul, rli_rl]
    exact GlobalTheory.T.flag_degree_power_sum_mul_zero Ψ (j + k) t m _ h1
  ne_zero := by
    subst hf
    refine ⟨rl e j k (monomial (permExp fun _ => 1) 1), ?_, ?_⟩
    · have h := (isHomogeneous_monomial (R := ℝ) (1 : ℝ) (permExp_degree (Ψ := Ψ) (j + k))).rename_isHomogeneous
        (f := fun x : Ψ × Fin (j + k) => (e x.1, x.2))
      exact h
    · rw [flagI_rl, degFl_permExp]
      exact pow_ne_zero _ (by norm_num)
end GlobalTheory.CompanionTheory.Ar.Top.TestRest
