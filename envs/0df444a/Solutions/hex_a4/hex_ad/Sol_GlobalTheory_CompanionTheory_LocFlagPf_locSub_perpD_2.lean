-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocFlagPf.locSub_perpD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:18:56.87128+00:00
-- url     : https://prove2.me/submissions/b1ab2f56-1f54-4a2c-8433-666629ab3441

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_img
import Theorems.hex_da.hex_3b.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocFlagPf
theorem _root_.solution (v : InfinitePlace E) (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) :
    perpD (starRingEnd ℂ) (PositivityTheory.Rg.BcB.D4.locGL v d) (locSub v W) = locSub v (perpD (conjE E) d W) := by
  rw [perpD, perpD, locSub_img, locSub_perp]
end GlobalTheory.CompanionTheory.LocFlagPf
