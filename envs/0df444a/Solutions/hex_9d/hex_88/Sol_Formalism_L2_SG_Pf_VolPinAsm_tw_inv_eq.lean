-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.tw_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:12:04.999631+00:00
-- url     : https://prove2.me/submissions/a287ad26-b470-4e27-8d54-4dddcc749604

import Mathlib
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Theorems.hex_ef.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_mul
import Theorems.hex_6c.hex_be.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F'' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) {L : MatR D} (hLu : IsUnit L.det)
    (hZu : IsUnit (Zhat F0 F'').det) (hGr : IsUnit (gramOf (gg F0 F'')).det) (a : GLR D) :
    tw F0 F'' L hLu hZu hGr a⁻¹ = (tw F0 F'' L hLu hZu hGr a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← tw_mul, mul_inv_cancel, tw_one]
end Formalism.L2.SG.Pf.VolPinAsm
