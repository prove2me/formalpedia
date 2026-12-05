-- Prove2me | solution 1 for GlobalTheory.T.parahoricHeckeGenericEigenvalue_map_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:30:53.927708+00:00
-- url     : https://prove2.me/submissions/4021bca7-760b-4724-b24a-36d00f5d8d86

import Mathlib
import Definitions.hex_5b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeGenericEigenvalueMapMul
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_ed.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeGenericEigenvalueMapMulStatement
import Theorems.hex_4d.hex_a1.Thm_GlobalTheory_ParHecke_genVal_map_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
set_option maxHeartbeats 1000000
theorem solution : ∀ (q r N n : ℕ) (B : Multiset ℂˣ) (c : ℂˣ), genVal q r N (B.map (· * c)) n = (c : ℂ) ^ n * genVal q r N B n := by
  first | exact @GlobalTheory.ParHecke.genVal_map_mul | exact GlobalTheory.ParHecke.genVal_map_mul | (intros; apply GlobalTheory.ParHecke.genVal_map_mul <;> assumption)
