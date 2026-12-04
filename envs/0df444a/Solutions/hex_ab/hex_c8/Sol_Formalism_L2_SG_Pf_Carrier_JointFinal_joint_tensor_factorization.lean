-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointFinal.joint_tensor_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:05.439843+00:00
-- url     : https://prove2.me/submissions/e319bb3c-7e30-45f1-a8e8-422a7494b346

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_98.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointFinal
import Theorems.hex_8b.hex_66.Thm_Formalism_L2_SG_Pf_Carrier_JointPf_jointTensor_of_steps
import Theorems.hex_ed.hex_32.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ooQuot_pin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointFinal
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier.JointFinal
theorem _root_.solution (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (hN : NuQPin X u u' νq) (hR : StRel X u u') (hLU : LocUni X u u')
    (hGP : GlobProd X u u')
    (hPJ : ∀ νl : Point D.host.E (D.R.rS + 1) → ∀ v : InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v)),
      (∀ w, OkPt X u u' w → LocPin X u u' w νl) → PlaceJ P sc i0 i0' νl) :
    P.JointTensor sc i0 i0' νq := by
  obtain ⟨νl, hpin, hQ⟩ := ooQuot_pin X u u' νq hN hR hLU hGP
  exact jointTensor_of_steps P sc i0 i0' νq νl hQ (hPJ νl hpin)
end Formalism.L2.SG.Pf.Carrier.JointFinal
