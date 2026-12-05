-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.grel_out
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:57.008909+00:00
-- url     : https://prove2.me/submissions/20216f48-ea4f-459b-90c9-4c079d13704b

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_92.hex_2e.Thm_GlobalTheory_Unfold_Model_grel_equivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Z : LocDat D} {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {Tn T'n : ℕ}
  {F : LFlag (VS D) D.R.rS (Tn : D.host.E)} {F' : LFlag (VS D) D.R.rS (T'n : D.host.E)}
theorem solution (hB : Based Z FP Tn T'n F F') (y : Dat Z FP) :
    GRel F F' (Quot.mk (GRel (Z := Z) (FP := FP) F F') y).out y := by
  exact ((grel_equivalence hB).eqvGen_iff).1 (Quot.eqvGen_exact (Quot.out_eq _))
