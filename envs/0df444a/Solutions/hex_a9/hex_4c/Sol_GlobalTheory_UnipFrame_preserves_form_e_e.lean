-- Prove2me | solution 1 for GlobalTheory.UnipFrame.preserves_form_e_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:39.117306+00:00
-- url     : https://prove2.me/submissions/37458e53-8a9f-42a1-b867-1efa75423c6c

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
import Theorems.hex_81.hex_11.Thm_GlobalTheory_UnipFrame_n_e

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
theorem _root_.solution (a b : Fin r) :
    H.h (nE Fr y hy1 (Fr.f a.castSucc)) (nE Fr y hy1 (Fr.f b.castSucc)) =
      H.h (Fr.f a.castSucc) (Fr.f b.castSucc) := by
  rw [n_e, n_e]
end GlobalTheory.UnipFrame
