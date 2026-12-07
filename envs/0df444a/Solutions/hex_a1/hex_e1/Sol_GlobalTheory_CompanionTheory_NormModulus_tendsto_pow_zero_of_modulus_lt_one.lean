-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormModulus.tendsto_pow_zero_of_modulus_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:53.109594+00:00
-- url     : https://prove2.me/submissions/376ad874-000b-4e63-96cf-ce4e454eb563

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Theorems.hex_73.hex_ad.Thm_GlobalTheory_CompanionTheory_NormModulus_modulus_pow_nat
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_61.hex_d1.Thm_GroundTheory_LocalField_one_lt_residueCard_nnreal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormModulus
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CompanionTheory.NormModulus
theorem _root_.solution {a : K} (ha : modulus a < 1) :
    Filter.Tendsto (fun n : ℕ => a ^ n) Filter.atTop (nhds 0) := by
  refine (hasBasis_nhds_zero_valBall (K := K)).tendsto_right_iff.2 fun n _ => ?_
  have hlim : Filter.Tendsto (fun k : ℕ => modulus a ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one zero_le ha
  have hq : (0 : ℝ≥0) < (residueCard K : ℝ≥0) ^ (-(n - 1)) :=
    zpow_pos (zero_lt_one.trans one_lt_residueCard_nnreal) _
  filter_upwards [hlim.eventually (gt_mem_nhds hq)] with k hk
  by_cases h0 : a ^ k = 0
  · rw [h0]; exact zero_mem _
  rw [SetLike.mem_coe, mem_valBall_iff_le_ord h0]
  rw [← modulus_pow_nat, modulus_of_ne_zero h0] at hk
  have := (zpow_lt_zpow_iff_right₀ one_lt_residueCard_nnreal).1 hk
  omega
end GlobalTheory.CompanionTheory.NormModulus
