-- Prove2me | solution 1 for GlobalTheory.FormalLog.ez_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T15:27:03.537469+00:00
-- url     : https://prove2.me/submissions/b78af53f-74d2-4fc4-a361-70df8c7a6e15

import Mathlib
import Definitions.hex_0d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalFamilyConstantCoeffZeroZeroSecondVar
import Definitions.hex_44.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffPrim
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_69.hex_bb.Thm_GlobalTheory_FormalLog_cz1
import Theorems.hex_46.hex_a0.Thm_GlobalTheory_FormalLog_czY
import Theorems.hex_ed.hex_1a.Thm_GlobalTheory_FormalLog_ev_X
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_FormalLog_ev_ev
import Theorems.hex_3c.hex_1a.Thm_GlobalTheory_FormalLog_ev_zeroFam
import Theorems.hex_74.hex_66.Thm_GlobalTheory_FormalLog_pt_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ} (G : FGLaw k d)
variable [Algebra ℚ k]
omit [Algebra ℚ k]
namespace GlobalTheory.FormalLog
theorem _root_.solution (h : PS k 1 d) : ev (n := 1) ![pt k d 0, 0] (ev (n := 2) ![pt k d 1] h) = C (constantCoeff h) := by
  rw [ev_ev cz1 czY]
  have e : (fun j c => ev (n := 1) ![pt k d 0, 0] ((![pt k (n := 2) d 1] : Fin 1 → Pt k 2 d) j c)) =
      fun (_ : Fin 1) (_ : Fin d) => (0 : PS k 1 d) := by
    funext j c; fin_cases j; simp [pt_apply, ev_X cz1]
  rw [e, ev_zeroFam]
end GlobalTheory.FormalLog
