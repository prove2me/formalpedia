-- Prove2me | solution 1 for GlobalTheory.Pst.LogExist.isLogP_logP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:03:40.600342+00:00
-- url     : https://prove2.me/submissions/388668be-cbdd-4951-bac1-28b3d053a5b1

import Mathlib
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlus
import Theorems.hex_4b.hex_3e.Thm_GlobalTheory_Pst_LogExist_ev_logP
import Theorems.hex_c0.hex_79.Thm_GlobalTheory_Pst_LogExist_factorial_mul_logSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LogExist
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Pst.LogExist
theorem _root_.solution {w : Per.AinfP l} (hw : w ∈ Per.kerP l) : IsLogP w (logP hw) := by
  intro n
  rw [ev_logP, ← factorial_mul_logSum, map_mul, map_natCast]
end GlobalTheory.Pst.LogExist
