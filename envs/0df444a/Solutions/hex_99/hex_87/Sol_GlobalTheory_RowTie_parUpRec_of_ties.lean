-- Prove2me | solution 1 for GlobalTheory.RowTie.parUpRec_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:05:34.601764+00:00
-- url     : https://prove2.me/submissions/fce8f2be-62e4-4a74-88cd-242db95212a0

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoLocAppendSingleton
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentificationStatement
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChangeStatement
import Definitions.hex_4b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParUpRecOfTies
import Theorems.hex_24.hex_b5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaEigenspaceImage_thetaTMapsIntoEig_iff_map_le
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_ParUpRoad_main
import Theorems.hex_a0.hex_be.Thm_GlobalTheory_PtOfLocSplit_main
import Theorems.hex_58.hex_94.Thm_GlobalTheory_RowLaws_main
import Theorems.hex_d9.hex_ca.Thm_GlobalTheory_RowTie_splitLift_of_pairLift
import Theorems.hex_54.hex_6e.Thm_GlobalTheory_T_localParameterLaws_of_weilDeligneIdentification
import Theorems.hex_b8.hex_0d.Thm_GlobalTheory_T_pointDeterminedBySplitComponents_of_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ (D : D7), GlobalTheory.RowTie.WDTie D.nd D.naut → GlobalTheory.RowCopy.ThetaOne D →
    (∀ i, GlobalTheory.RowTie.PairLift D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.BCEx D.nd D.naut i) →
    (∀ i, GlobalTheory.RowTie.SplitBC D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.RepOfLoc D.nd D.naut i) →
    ∀ i, GlobalTheory.RowCopy.ParUpRec D.nd D.naut i := by
  intro D T hθ hpair hbc hsplit hrep i x hx Sig hSig
  have h := GlobalTheory.ParUpRoad.main _ _ _ D.nd D.naut hθ (GlobalTheory.T.localParameterLaws_of_weilDeligneIdentification _ _ _ D.nd D.naut T).1
    (fun i => splitLift_of_pairLift _ _ _ D.nd D.naut i (hpair i))
    (fun i => GlobalTheory.T.pointDeterminedBySplitComponents_of_baseChange _ _ _ D.nd D.naut i (hbc i) (hsplit i) (hrep i))
  exact (GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage.thetaTMapsIntoEig_iff_map_le D.nd D.naut).1 h i x Sig hx hSig
end GlobalTheory.RowTie
