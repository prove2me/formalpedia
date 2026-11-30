-- Prove2me | solution 1 for PositivityTheory.Xgn.A_normal_join.isIntegrallyClosedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:19.483229+00:00
-- url     : https://prove2.me/submissions/4cfdecdc-9d24-4b3f-8fcc-deac7b71189d

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_9d.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_normal_join
import Theorems.hex_58.hex_02.Thm_PositivityTheory_Xgn_A_normal_join_exists_pow_mul_isIntegral
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_74.hex_55.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_mseg_join
import Theorems.hex_4d.hex_37.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_ratio_eq
import Theorems.hex_9a.hex_3b.Thm_PositivityTheory_Xgn_A_coherent_gens_mem_spanOver
import Theorems.hex_b3.hex_9f.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_normal_join
open PositivityTheory.Xgn.A_coherent_gens (mem_spanOver spanOver_le)
open PositivityTheory.Xgn.A_chart_noeth_frac (mseg_join ratio_eq)
open ReciprocityTheory.ChartRestriction.G.Geo (exists_pow_mul_mem_chartRing div_mem_chartRing)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
namespace PositivityTheory.Xgn.A_normal_join
theorem _root_.solution (R R' : Subalgebra O Ω) {u : Ω} (hu0 : u ≠ 0) (hu : IsIntegral R u)
    (h1 : ∀ a, IsIntegral R a → u⁻¹ * a ∈ R') (h2 : ∀ a ∈ R', ∃ n : ℕ, IsIntegral R (u ^ n * a)) :
    IsIntegrallyClosedIn R' Ω := by
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {v} hv => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_mul_isIntegral R R' hu h2 hv
  have hi : u⁻¹ ∈ R' := by simpa using h1 1 isIntegral_one
  have ha := mul_mem (pow_mem hi n) (h1 _ (hu.mul hn))
  have e : u⁻¹ ^ n * (u⁻¹ * (u * (u ^ n * v))) = v := by
    rw [inv_mul_cancel_left₀ hu0, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hu0)]
  rw [e] at ha
  exact ⟨⟨v, ha⟩, rfl⟩
end PositivityTheory.Xgn.A_normal_join
