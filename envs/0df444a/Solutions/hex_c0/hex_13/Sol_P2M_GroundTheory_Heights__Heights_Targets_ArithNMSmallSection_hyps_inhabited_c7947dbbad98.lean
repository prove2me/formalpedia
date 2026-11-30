-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ArithNMSmallSection_hyps_inhabited_c7947dbbad98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:06.66231+00:00
-- url     : https://prove2.me/submissions/1a28882f-7294-4e4f-ac14-62cbdcf1f10d

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
import Theorems.hex_b0.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isSemipositiveRel_a532f63c3660
import Theorems.hex_f5.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_unitPoint_isArithVar_bee5c872afd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace ArithNMSmallSection
theorem _root_.solution :
    Geo.IsArithVar (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) (0 + 1) ∧
      (⊥ : Ideal (Geo.MRing (blockIdx fun _ : Unit ↦ 0))) ≤ Geo.mCoordIdeal unitPoint ∧
      Geo.IsSemipositiveRel ⊥ (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) NMPointZero.line ∧
      Geo.IsConjInvariantH NMPointZero.line ∧
      IsAmpleOnModel (ι := blockIdx fun _ : Unit ↦ 0) unitPoint NMPointZero.line.a ∧
      0 < NMPointZero.oneSystem Unit (blockIdx fun _ : Unit ↦ 0)
        (Geo.mCoordIdeal unitPoint) (0 + 1) (fun _ => NMPointZero.line) :=
  ⟨unitPoint_isArithVar, bot_le, NMPointZero.isSemipositiveRel _ _, fun _ => rfl, NMPointZero.isAmpleOnModel,
    one_pos⟩
end ArithNMSmallSection
end GroundTheory.Heights₂.Heights.Targets
