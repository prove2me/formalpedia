-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.NgX_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:33.123202+00:00
-- url     : https://prove2.me/submissions/25083d63-3b60-4966-973b-85377fe2a997

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_fb.hex_3c.Thm_GlobalTheory_Unfold_Model_gmap_inf
import Theorems.hex_3f.hex_f4.Thm_GlobalTheory_Unfold_Model_gmap_sup
import Theorems.hex_23.hex_e1.Thm_GlobalTheory_Unfold_Model_gmap_X
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace GlobalTheory.Unfold.Model
theorem _root_.solution {h : GV D} (hh : h ∈ H0 F F') (Λ : LV D) (g : ℕ) :
    NgX (Formalism.HermitianLatticesTheory.gmap h Λ) g F F' = Formalism.HermitianLatticesTheory.gmap h (NgX Λ g F F') := by
  rw [NgX, NgX, gmap_sup, gmap_sup, XLam, XLam, XLam, XLam, gmap_inf, gmap_inf, gmap_X F hh.2.1, gmap_X F' hh.2.2]
  congr 2
  exact (Submodule.map_smul'' _ _ _).symm
end GlobalTheory.Unfold.Model
