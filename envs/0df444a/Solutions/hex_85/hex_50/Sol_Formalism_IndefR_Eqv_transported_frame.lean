-- Prove2me | solution 1 for Formalism.IndefR.Eqv.transported_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:19:53.057628+00:00
-- url     : https://prove2.me/submissions/aa73ca02-ba33-40db-a616-b912289d1095

import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
import Definitions.hex_fe.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NormIterFderivApplyLe
import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Theorems.hex_98.hex_36.Thm_Formalism_IndefR_Eqv_continuous_actO
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_67.hex_e2.Thm_Formalism_IndefR_Eqv_actO_smul
import Theorems.hex_7e.hex_08.Thm_Formalism_IndefR_Eqv_wo_real_iff
import Theorems.hex_b2.hex_de.Thm_P2M_Formalism_IndefR_Eqv_actO_inv__085c11485d42


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {L : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)} (hL : IsRealFrame L)
    (hPc : Continuous P) (hLP : ∀ w, L (P w) = eInf D • w) (g : GA D S) (h : GA D T) :
    IsRealFrame ((actOAdd g⁻¹ h⁻¹).comp L) ∧ Continuous (P.comp (actOAdd g h)) ∧
      ∀ w, ((actOAdd g⁻¹ h⁻¹).comp L) ((P.comp (actOAdd g h)) w) = eInf D • w := by
  have hLPM : ∀ w, ((actOAdd g⁻¹ h⁻¹).comp L) ((P.comp (actOAdd g h)) w) = eInf D • w := by
    intro w
    show actO S T g⁻¹ h⁻¹ (L (P (actO S T g h w))) = eInf D • w
    rw [hLP, actO_smul, actO_inv']
  refine ⟨⟨(continuous_actO g⁻¹ h⁻¹).comp hL.1, fun t => ?_, fun w hw => ⟨P (actO S T g h w), ?_⟩⟩,
    hPc.comp (continuous_actO g h), hLPM⟩
  · rw [wo_real_iff]
    show eInf D • actO S T g⁻¹ h⁻¹ (L t) = actO S T g⁻¹ h⁻¹ (L t)
    rw [← actO_smul, (wo_real_iff (L t)).mp (hL.2.1 t)]
  · have := hLPM w
    rw [(wo_real_iff w).mp hw] at this
    exact this
end Formalism.IndefR.Eqv
