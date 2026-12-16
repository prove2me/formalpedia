-- Prove2me | solution 1 for GlobalTheory.CovGminTop.num_step
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:14:00.542526+00:00
-- url     : https://prove2.me/submissions/a73c5493-3687-47d2-97a2-e6631311c1df

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_86.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorMemSpanTwistedTraceImage
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeepsCuspLatticeNorm
import Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenDomainWeightBoundStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParameterStrictAntitoneStatement
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundsForFamilyStatement
import Definitions.hex_51.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelCharacterBoundStatement
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositive
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalGenusBound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f9.hex_ba.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtNormSquare_num_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.AllWt GlobalTheory.LevDesc
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory GlobalTheory.CovGminTop
theorem _root_.solution {C Z l k PP : ℝ} (hC : 0 ≤ C) (hl : C + 45 ≤ Z) (hk : 1 ≤ k) (hPP : Z ^ 12 ≤ PP) (h : l ≤ 45 * Z ^ 2) :
    l + C * Z ^ 2 * k ≤ PP * k := by
  have hZ : 45 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hZ2 : 0 ≤ Z ^ 2 := by positivity
  have hZ3 : 0 ≤ Z ^ 3 := by positivity
  have hk0 : 0 ≤ k := by linarith
  have a1 : l ≤ Z ^ 3 := by nlinarith
  have a2 : C * Z ^ 2 ≤ Z ^ 3 := by nlinarith
  have a3 : 2 * Z ^ 3 ≤ Z ^ 12 := by
    have h9 : 45 ≤ Z ^ 9 := by
      calc (45:ℝ) ≤ Z := hZ
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : Z ^ 12 = Z ^ 3 * Z ^ 9 := by ring
    nlinarith
  have b1 : l + C * Z ^ 2 * k ≤ Z ^ 3 * k + Z ^ 3 * k := by nlinarith
  have b2 : Z ^ 3 * k + Z ^ 3 * k ≤ Z ^ 12 * k := by nlinarith
  have b3 : Z ^ 12 * k ≤ PP * k := by nlinarith
  linarith
