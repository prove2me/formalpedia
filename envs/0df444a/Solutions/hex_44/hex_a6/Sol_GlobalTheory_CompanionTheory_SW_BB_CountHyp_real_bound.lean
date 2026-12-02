-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BB.CountHyp.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:02:24.758617+00:00
-- url     : https://prove2.me/submissions/abe0356d-ae6c-4493-a6e4-2e65467e00ee

import Mathlib
import Definitions.hex_b5.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaIntegralOverCoordinatesStatement
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_a2.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureNonzeroVectorsBoundStatement
import Definitions.hex_2e.hex_0c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesActionStatement
import Definitions.hex_e0.hex_6c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdelicLatticeMembershipIffStatement
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MeasurableFiniteLevelLatticeSetStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_d6.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilArchimedeanDensity
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB GlobalTheory.CompanionTheory.SW.BB.CountHyp
namespace GlobalTheory.CompanionTheory.SW.BB.CountHyp
theorem _root_.solution {C₀ c R : ℝ} (hc : 1 ≤ c) (hR : 0 < R) (a b : ℕ) :
    C₀ * ((c * R) ^ a + (c * R) ^ b) ≤ (|C₀| * (c ^ a + c ^ b)) * (R ^ a + R ^ b) := by
  have hc0 : 0 < c := by linarith
  have ha : 0 < c ^ a := by positivity
  have hb : 0 < c ^ b := by positivity
  have hRa : 0 < R ^ a := by positivity
  have hRb : 0 < R ^ b := by positivity
  have h1 : C₀ * ((c * R) ^ a + (c * R) ^ b) ≤ |C₀| * ((c * R) ^ a + (c * R) ^ b) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  refine h1.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_pow, mul_pow]
  nlinarith [mul_pos ha hRb, mul_pos hb hRa]
end GlobalTheory.CompanionTheory.SW.BB.CountHyp
