-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.isBaseFrame_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:04:35.511836+00:00
-- url     : https://prove2.me/submissions/893dca2b-3513-4ba7-bf43-ce7015aedfb8

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Theorems.hex_ec.hex_61.Thm_Formalism_L2_SG_Pf_CarrierBase_transport_matrix_apply_anisotropic
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_SG_Pf_CarrierBase_herm_Qi
import Theorems.hex_0e.hex_39.Thm_Formalism_L2_SG_Pf_CarrierBase_inWb_Qi
import Theorems.hex_6c.hex_5b.Thm_Formalism_L2_SG_Pf_CarrierBase_transportMatrix_unitary_form
import Theorems.hex_63.hex_ef.Thm_Formalism_L2_SG_Pf_CarrierBase_transportMatrix_fixes_isotropic
import Theorems.hex_4a.hex_4e.Thm_Formalism_L2_SG_Pf_CarrierBase_tz_Qi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)
  {g : ℝ} {k r : ℕ} {Qm : Matrix (Fin X.B.I.n) (Fin (2 * r + k + 1)) ℂ}
  {Qim : Matrix (Fin (2 * r + k + 1)) (Fin X.B.I.n) ℂ}
namespace Formalism.L2.SG.Pf.CarrierBase
theorem _root_.solution (hr : r = D.R.rS) (hQ : IsTransp X v g k r Qm Qim) {Wp Wq : Type}
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    (Bs : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (hz : Bs.z = Qim *ᵥ rv X.B.I v (X.zR u))
    (hz' : Bs.z' = Qim *ᵥ rv X.B.I v (X.zR u')) (i : Fin D.R.k) :
    Formalism.FourierDecayAlt.D.IsBaseFrame Bs (Qim *ᵥ X.wfr u' v i) (m0Of X u u' v Qm Qim) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inWb_Qi X v hr hQ _ (fun a => (PtRepPf.frU X u' v).ew a i) (fun a => (PtRepPf.frU X u' v).fw a i)
  · rw [hz', herm_Qi X v hQ]
    exact (PtRepPf.frU X u' v).zw i
  · rw [herm_Qi X v hQ]
    have := (PtRepPf.frU X u' v).ww i i
    rw [if_pos rfl] at this
    exact this
  · exact ⟨transportMatrix_unitary_form X u u' v hQ, fun a _ => transportMatrix_fixes_isotropic X u u' v hr hQ a⟩
  · rw [hz, hz', tz_Qi X v hQ, tz_Qi X v hQ]
    unfold m0Of
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Qm Qim, hQ.2.1, Matrix.one_mulVec,
      transport_matrix_apply_anisotropic, Matrix.mulVec_smul]
end Formalism.L2.SG.Pf.CarrierBase
