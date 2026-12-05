-- Prove2me | solution 1 for P2M_GlobalTheory_LowerHeckeEig_esymm_map_mul_right__c2e427e4faca
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:09:29.219493+00:00
-- url     : https://prove2.me/submissions/6b4cd758-b733-4b35-86c6-5b13ad7936b9

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_5b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedHeightLatticeIndexIdentityStatement
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetRepsMaximalIdealMatrixModMulStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentDiagDoubleCosetRepresentativesStatement
import Definitions.hex_7e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricBiTransformingLowerUnipotentDiagValueStatement
import Definitions.hex_8b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPowStatement
import Definitions.hex_08.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockCoefficientIsSphericalHeckeEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
open GlobalTheory GlobalTheory.LowerHeckeEig
theorem solution (t : ℂ) (M : Multiset ℂ) (j : ℕ) :
    (M.map fun b => b * t).esymm j = t ^ j * M.esymm j := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => ?_)
  have hc := (Multiset.mem_powersetCard.1 hs).2
  simp only [Function.comp, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hc]
  ring
