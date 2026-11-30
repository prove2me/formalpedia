-- Prove2me | solution 1 for PositivityTheory.HtPt.Twomega.eq_zero_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:23.493044+00:00
-- url     : https://prove2.me/submissions/eca8cbdb-dcb1-4d0a-87bb-4e2c62f9fc01

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
import Theorems.hex_2c.hex_27.Thm_PositivityTheory_HtPt_Twomega_cong_iff
import Theorems.hex_c4.hex_ab.Thm_PositivityTheory_HtPt_Twomega_smod_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
namespace PositivityTheory.HtPt.Twomega
theorem _root_.solution [Module.Free O M] [Module.Finite O M] (hO : IsAdicComplete (Ideal.span {(p : O)}) O)
    (w : M) (h : ∀ n, ∃ u : M, w = 0 + (p ^ n) • u) : w = 0 := by
  let b := Module.Free.chooseBasis O M
  refine b.equivFun.injective (funext fun i => ?_)
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : O)})).2 fun n => SModEq.symm ?_
  exact (smod_iff n _ _).2 ((cong_iff b n 0 w).1 (h n) i)
end PositivityTheory.HtPt.Twomega
