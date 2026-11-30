-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:19.721059+00:00
-- url     : https://prove2.me/submissions/5bbb1101-73bc-4e38-80e9-3deaa825b99e

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
import Theorems.hex_5f.hex_42.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution {F G : Submodule (𝓞 K) E.carrier} {m : ℕ}
    {g : Fin (m + 1) → Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFG : F < G)
    (hmax : ∀ H, F < H → E.relSlope F H ≤ E.relSlope F G)
    (hlarge : ∀ H, F < H → E.relSlope F H = E.relSlope F G → H ≤ G)
    (hg : IsCanonicalFrom E G g) :
    IsCanonicalFrom E F (Fin.cons F g : Fin (m + 2) → Submodule (𝓞 K) E.carrier) := by
  have hg0 : g 0 = G := hg.bot
  refine ⟨Fin.cons_zero _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact hg.top
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hg0]
      exact hFG
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hg.strictMono Fin.castSucc_lt_succ
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero]
      exact hF
    · rw [Fin.cons_succ]
      exact hg.saturated j
  · intro i H
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hg0]
      intro h1 _
      exact hmax H h1
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hg.semistable j H
  · rcases m with _ | k
    · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.strictAnti _
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, hg0]
      have hG1 : G < g (Fin.succ 0) := by
        rw [← hg0]
        exact hg.strictMono (Fin.succ_pos 0)
      have hrFG := rank_lt_of_saturated E hF hFG
      have hrG1 := rank_lt_of_saturated E (hg0 ▸ hg.saturated 0) hG1
      by_contra hcon
      rw [not_lt, le_relSlope_iff E hrG1] at hcon
      have h1 := (le_relSlope_iff E hrFG (E.relSlope F G)).mp le_rfl
      have h2 : E.relSlope F G ≤ E.relSlope F (g (Fin.succ 0)) := by
        rw [le_relSlope_iff E (hrFG.trans hrG1)]
        linarith
      have h3 := hlarge _ (hFG.trans hG1) (le_antisymm (hmax _ (hFG.trans hG1)) h2)
      exact hG1.not_ge h3
    · simp only [← Fin.succ_castSucc, Fin.cons_succ]
      have h := hg.anti (Fin.castSucc_lt_succ (i := j))
      simp only [← Fin.succ_castSucc] at h
      exact h
end GroundTheory.Heights₂.Heights.CanonicalFiltration
