-- Prove2me | solution 1 for GlobalTheory.IndNonzero.continuous_apply_of_isURepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:04.467382+00:00
-- url     : https://prove2.me/submissions/c99a4aeb-7edb-484c-861c-588353199c0d

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_64.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLeviStatement
import Definitions.hex_af.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousSectionLeviEquivariantStatement
import Definitions.hex_b9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOfIwasawaContinuousStatement
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedFunctionL2PositiveStatement
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivial
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndNonzero
namespace GlobalTheory.IndNonzero
theorem _root_.solution {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
    (hσ : IsURepOn S σ) {X : Type} [TopologicalSpace X] {mf : X → Matrix (Fin n) (Fin n) ℂ} {wf : X → V}
    (hm : Continuous mf) (hS : ∀ x, mf x ∈ S) (hw : Continuous wf) : Continuous fun x => σ (mf x) (wf x) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have h1 : ContinuousAt (fun x => σ (mf x) (wf x0)) x0 :=
    ((hσ.2.2 (wf x0)).comp_continuous hm hS).continuousAt
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
  have h2 : Filter.Tendsto (fun x => ‖wf x - wf x0‖) (nhds x0) (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hw.continuousAt
  refine squeeze_zero (g := fun x => ‖σ (mf x) (wf x0) - σ (mf x0) (wf x0)‖ + ‖wf x - wf x0‖)
    (fun _ => norm_nonneg _) (fun x => ?_) (by have := h1.add h2; rwa [add_zero] at this)
  calc ‖σ (mf x) (wf x) - σ (mf x0) (wf x0)‖
      = ‖σ (mf x) (wf x - wf x0) + (σ (mf x) (wf x0) - σ (mf x0) (wf x0))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖σ (mf x) (wf x - wf x0)‖ + ‖σ (mf x) (wf x0) - σ (mf x0) (wf x0)‖ := norm_add_le _ _
    _ = _ := by rw [hσ.2.1 _ (hS x)]; ring
end GlobalTheory.IndNonzero
