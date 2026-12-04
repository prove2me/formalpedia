-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.glue_inf_Wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:39.917267+00:00
-- url     : https://prove2.me/submissions/86207f02-45c3-4203-9c82-dfc2d2aa5c48

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_51.hex_ec.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue_of_mid
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    (XS D F0 ⊔ L ⊔ YS D) ⊓ toO (hS D) (Wb D) = L := by
  have k := fun w (hw : w ∈ Wb D) => (hypFrame D).mem_glue_of_mid (A := idA D) (B := idB D)
    (fun w hw => (mem_Wb D w).1 (hL w hw)) ((mem_Wb D w).1 hw)
  rw [glue_eq he]
  exact Submodule.ext fun w => ⟨fun a => (k w a.2).1 a.1, fun a => ⟨(k w (hL w a)).2 a, hL w a⟩⟩
end GlobalTheory.LoopC.RowGlue
