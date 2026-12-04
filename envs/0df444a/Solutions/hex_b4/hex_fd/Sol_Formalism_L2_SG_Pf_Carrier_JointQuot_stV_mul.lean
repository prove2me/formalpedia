-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:39.261502+00:00
-- url     : https://prove2.me/submissions/1718ecf8-6e1c-40f9-8d5a-ed2e567ffcac

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Theorems.hex_60.hex_5a.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_nV_mul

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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (v : InfinitePlace X.B.I.F)
    (s t : Formalism.REAL.UJ (X.B.I.ε v)) (hs : s ∈ StV X u u' γ v) (ht : t ∈ StV X u u' γ v) :
    s * t ∈ StV X u u' γ v := by
  refine ⟨nV_mul X u v s t hs.1 ht.1, ?_⟩
  have e : (γ v)⁻¹ * (s * t) * γ v = ((γ v)⁻¹ * s * γ v) * ((γ v)⁻¹ * t * γ v) := by group
  rw [e]
  exact nV_mul X u' v _ _ hs.2 ht.2
end Formalism.L2.SG.Pf.Carrier.JointQuot
