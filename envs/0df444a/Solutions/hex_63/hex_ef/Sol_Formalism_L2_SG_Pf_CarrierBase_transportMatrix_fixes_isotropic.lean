-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierBase.transportMatrix_fixes_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:11:24.736682+00:00
-- url     : https://prove2.me/submissions/8b28609a-c8ce-452b-86f0-218dccafce44

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Theorems.hex_6a.hex_7d.Thm_Formalism_L2_SG_Pf_CarrierBase_transport_matrix_fix_isotropic_e
import Theorems.hex_d3.hex_e2.Thm_Formalism_L2_SG_Pf_CarrierBase_transport_matrix_fix_isotropic_f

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
theorem _root_.solution (hr : r = D.R.rS) (hQ : IsTransp X v g k r Qm Qim) (a : Fin r) :
    m0Of X u u' v Qm Qim *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a) = Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a) ∧
    m0Of X u u' v Qm Qim *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI k r a) = Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI k r a) := by
  have hq := hQ.2.2.2 a (Fin.cast hr a) rfl
  unfold m0Of Formalism.QuantumDeterminants.bvec
  constructor
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hq.1, Matrix.mulVec_smul, transport_matrix_fix_isotropic_e, ← hq.1,
      Matrix.mulVec_mulVec, hQ.1, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hq.2, Matrix.mulVec_smul, transport_matrix_fix_isotropic_f, ← hq.2,
      Matrix.mulVec_mulVec, hQ.1, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.CarrierBase
