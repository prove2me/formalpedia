-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.hasDeriv_xf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:26.600831+00:00
-- url     : https://prove2.me/submissions/ef8be9e4-f2e4-4ff4-bc3d-149aadd697bb

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (z : ℂ) (hz : z + t ∉ L.lattice) :
    HasDerivAt (xf L V t) (L.derivWeierstrassP (z + t)) z := by
  have h := F.PDeriv.hasDerivAt_P L hz
  first
  | exact (h.comp_add_const z t).add_const _
  | exact (HasDerivAt.comp_add_const z t h).add_const _
end Formalism.L2.Th1.E.AnaSysW
