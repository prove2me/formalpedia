-- Prove2me | solution 1 for PositivityTheory.ThKR.bd_of_conf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:11:40.942579+00:00
-- url     : https://prove2.me/submissions/b14c018f-9ce9-4796-87e4-31fbfd14fe3b

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_6f.hex_72.Thm_PositivityTheory_ThKR_j_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d6.hex_8f.Thm_PositivityTheory_RL_Up_bdd_of_weak
import Theorems.hex_2a.hex_4e.Thm_PositivityTheory_RL_Up_exists_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
namespace PositivityTheory.ThKR
theorem _root_.solution (U : ℝ → Sch l →L[ℂ] Sch l) (hc : ∀ t, Conf (U t))
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun t => T (U t f)) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ f, ‖schwartzToL2 l (U t f)‖ ≤ C * ‖schwartzToL2 l f‖ := by
  obtain ⟨f, hf⟩ := exists_ne (l := l)
  have hp : 0 < ‖schwartzToL2 l f‖ := norm_pos_iff.2 (j_ne hf)
  obtain ⟨M, hM⟩ := bdd_of_weak (fun t => schwartzToL2 l (U t f)) fun φ => hw (φ ∘L schwartzToL2 l) f
  refine ⟨M / ‖schwartzToL2 l f‖, fun t ht g => ?_⟩
  obtain ⟨n, hn⟩ := hc t
  have := hM t ht
  rw [hn] at this ⊢
  gcongr
  rwa [le_div_iff₀ hp]
end PositivityTheory.ThKR
