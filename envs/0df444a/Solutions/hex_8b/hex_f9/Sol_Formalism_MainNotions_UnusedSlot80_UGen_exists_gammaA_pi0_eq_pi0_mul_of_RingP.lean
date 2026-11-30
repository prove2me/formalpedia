-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UGen.exists_gammaA_pi0_eq_pi0_mul_of_RingP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:10.933229+00:00
-- url     : https://prove2.me/submissions/6f9e75af-b9f1-4894-8803-1fbe7e33c9ed

import Definitions.hex_84.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_InId0OfMem
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_ef.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipAevalUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_eat_qP
import Theorems.hex_ee.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_mem_100ebd311871
import Theorems.hex_be.hex_35.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____ne_6bd6d30a228e
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) : ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2.2.1
  rw [Formalism.MainNotions.UnusedSlot80.ToolsR.eat_qP] at hw
  have hwq : (w : LetA O n) * Formalism.MainNotions.WachCoordinates.qP W ∈ W.AΔ := by
    refine Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_AΔ hR.1 (fun i => Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_ne hR) ?_
    have e : W.π₀ * ((w : LetA O n) * Formalism.MainNotions.WachCoordinates.qP W) = W.γA W.gam W.π₀ - W.π₀ := by rw [hw]; ring
    rw [e]
    exact W.AΔ.sub_mem (Formalism.MainNotions.UnusedSlot80.KL.γA_mem W W.gam hR.1) hR.1
  exact ⟨1 + (w : LetA O n) * Formalism.MainNotions.WachCoordinates.qP W, W.AΔ.add_mem W.AΔ.one_mem hwq, by
    linear_combination hw⟩
end Formalism.MainNotions.UnusedSlot80.UGen
