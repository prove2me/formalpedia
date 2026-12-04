-- Prove2me | solution 1 for Formalism.L2.SG.LocWSOf.isBesselMapSm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:28:38.187067+00:00
-- url     : https://prove2.me/submissions/64d7cc4b-7eb6-426b-ba58-839eca901579

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.LocWSOf
theorem _root_.solution {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] {z : Fin (2 * r + k + 1) → ℂ}
    {ψ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → ℂ}
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} {B : H → Wp} (s : ℂ)
    (h : IsBesselMapSm (k := k) (r := r) z ψ σ π B) :
    IsBesselMapSm (k := k) (r := r) z ψ σ π (fun v => s • B v) := by
  obtain ⟨hadd, hsm, heq, hcw⟩ := h
  unfold IsBesselMapSm
  refine ⟨fun v hv w hw => ?_, fun c v hv => ?_, fun h' hh m hm v hv => ?_, ?_⟩
  · beta_reduce
    rw [hadd v hv w hw, smul_add]
  · beta_reduce
    rw [hsm c v hv, smul_comm]
  · beta_reduce
    rw [heq h' hh m hm v hv, map_smul, smul_comm]
  · obtain ⟨Cc, Ws, hW, hb⟩ := hcw
    unfold IsCWCont
    refine ⟨‖s‖ * Cc, Ws, hW, fun v hv => ?_⟩
    beta_reduce
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb v hv) (norm_nonneg s)
end Formalism.L2.SG.LocWSOf
