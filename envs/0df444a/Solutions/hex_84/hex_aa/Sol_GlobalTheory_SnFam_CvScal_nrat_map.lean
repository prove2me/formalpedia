-- Prove2me | solution 1 for GlobalTheory.SnFam.CvScal.nrat_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:51:05.277757+00:00
-- url     : https://prove2.me/submissions/78b06e1f-4ee7-49b9-bae8-c1c08545260b

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
import Theorems.hex_29.hex_12.Thm_GlobalTheory_SnFam_CvScal_fd_Xsp
import Theorems.hex_fc.hex_06.Thm_GlobalTheory_SnFam_CvScal_map_eq_self
import Theorems.hex_e6.hex_41.Thm_GlobalTheory_SnFam_CvScal_nrat_mapsTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SnFam GlobalTheory.SnFam.CvScal
variable {D : D7}
theorem solution {T : D.host.E} {F : LFlag (VS D) D.R.rS T} {n} (hn : n ∈ NRat F) :
    (Xsp F).map (n : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F := by
  exact haveI := fd_Xsp F
  map_eq_self n (nrat_mapsTo hn)
