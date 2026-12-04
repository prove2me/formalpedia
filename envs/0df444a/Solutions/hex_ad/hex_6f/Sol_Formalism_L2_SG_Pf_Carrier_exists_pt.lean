-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:45:47.925545+00:00
-- url     : https://prove2.me/submissions/6631c019-8684-4d7c-9aef-5c2e0ea738bd

import Mathlib
import Definitions.hex_d8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJoint
import Definitions.hex_62.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeVIndep
import Theorems.hex_1f.hex_56.Thm_Formalism_L2_SG_Pf_Carrier_signFlip_involutive
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.DataInst
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) :
    ∃ p : Formalism.FourierDecayAlt.TB.Pt D.host.E, ptOfL (D := D) (D.R.rS + 1) p = some w := by
  set y := Formalism.L2.S.ptEquiv D.host.E (D.R.rS + 1) w with hy
  have hinv : Formalism.L2.SG.DataInst.signPt D.R.rS (Formalism.L2.SG.DataInst.signPt D.R.rS y.1) = y.1 :=
    signFlip_involutive _ _ _
  refine ⟨Formalism.L2.SG.DataInst.signPt D.R.rS y.1, ?_⟩
  have hcond : Formalism.L2.S.IsPtL
      (Formalism.L2.SG.DataInst.signPt D.R.rS (Formalism.L2.SG.DataInst.signPt D.R.rS y.1)) (D.R.rS + 1) := by
    rw [hinv]
    exact y.2
  unfold ptOfL Formalism.L2.SG.DataInst.ptOfList
  rw [dif_pos hcond]
  congr 1
  apply (Formalism.L2.S.ptEquiv D.host.E (D.R.rS + 1)).symm_apply_eq.mpr
  exact Subtype.ext hinv
end Formalism.L2.SG.Pf.Carrier
