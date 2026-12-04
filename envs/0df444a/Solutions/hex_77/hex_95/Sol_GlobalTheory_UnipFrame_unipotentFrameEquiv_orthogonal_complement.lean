-- Prove2me | solution 1 for GlobalTheory.UnipFrame.unipotentFrameEquiv_orthogonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:24.881881+00:00
-- url     : https://prove2.me/submissions/6ce30396-04a3-4792-acb5-aca14705b666

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
import Theorems.hex_fe.hex_88.Thm_GlobalTheory_UnipFrame_prF_of_inW
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_UnipFrame_nE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
  (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1
namespace GlobalTheory.UnipFrame
theorem _root_.solution {w : V} (hw : InW Fr w) :
    nE Fr y hy1 w = w - ∑ j, H.h w (y j) • Fr.f j.castSucc := by
  rw [nE_apply, Nl_perp Fr y (fun b => (hw b).1), prF_of_inW Fr hw, sub_eq_add_neg]
end GlobalTheory.UnipFrame
