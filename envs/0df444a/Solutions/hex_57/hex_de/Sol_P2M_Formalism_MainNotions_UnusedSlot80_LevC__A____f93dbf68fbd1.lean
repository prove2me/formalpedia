-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_LevC__A____f93dbf68fbd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:00:47.468207+00:00
-- url     : https://prove2.me/submissions/5feecfc5-d52f-4ec1-bfdd-6a24e67e0859

import Definitions.hex_d3.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecOfP
import Definitions.hex_c7.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_InNOfPiLam
import Theorems.hex_54.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_zero
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_0e.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___A__460f1b0d830e
import Theorems.hex_be.hex_35.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____ne_6bd6d30a228e
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
import Theorems.hex_73.hex_34.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936
import Theorems.hex_73.hex_fa.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) :
    ∃ w ∈ W.AΔ, W.φA W.π₀ = w * W.π₀ * ps W 0 ^ (PD.p - 1) := by
  obtain ⟨-, w, hw⟩ := Formalism.MainNotions.UnusedSlot80.SatW.ring_clauses W hR
  have hq : (W.π₀ + ((PD.p : ℕ) : LetA O n)) = ps W 0 := by rw [ps_zero]; rfl
  rw [hq] at hw
  have hp0Δ : ps W 0 ∈ W.AΔ := ps_mem_AΔ W hR.1 0
  have hc : W.π₀ * ps W 0 ^ (PD.p - 1) ∈ W.AΔ := W.AΔ.mul_mem hR.1 (W.AΔ.pow_mem hp0Δ _)
  have hqP : Formalism.MainNotions.WachCoordinates.qP W = ps W 0 := by rw [ps_zero]; rfl
  have hc0 : ∀ i, (W.π₀ * ps W 0 ^ (PD.p - 1)) i ≠ 0 := by
    intro i
    rw [Pi.mul_apply, Pi.pow_apply, ← hqP]
    exact mul_ne_zero (Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_ne hR) (pow_ne_zero _ (Formalism.MainNotions.UnusedSlot80.ToolsR.q_component_ne_zero' hR hp0 i))
  refine ⟨(w : LetA O n), Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_AΔ hc hc0 ?_, by rw [hw]⟩
  rw [show W.π₀ * ps W 0 ^ (PD.p - 1) * (w : LetA O n) = W.φA W.π₀ by rw [hw]; ring]
  exact Formalism.MainNotions.UnusedSlot80.ToolsR.φ_AΔ hR.1
end Formalism.MainNotions.UnusedSlot80.LevC
