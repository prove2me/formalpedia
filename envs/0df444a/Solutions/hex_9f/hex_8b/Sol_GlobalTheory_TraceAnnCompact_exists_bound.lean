-- Prove2me | solution 1 for GlobalTheory.TraceAnnCompact.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:33.467177+00:00
-- url     : https://prove2.me/submissions/eafdfccc-af94-4bcc-8f09-d8d37c3a8927

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
open GlobalTheory GlobalTheory.TraceAnnCompact
namespace GlobalTheory.TraceAnnCompact
theorem _root_.solution {K : Type} [NormedField K] (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {V : Set K} (hV : V ∈ nhds (0 : K)) :
    ∃ C : ℝ, ∀ x : K, (∀ a ∈ V, ψ (a * x) = 1) → ‖x‖ ≤ C := by
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨‖y‖ / ε, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hε.le) hlt
  have hx1 : x ≠ 0 := norm_pos_iff.1 hx0
  have hmem : y / x ∈ V := by
    apply hb
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hx0]
    rw [div_lt_iff₀ hε] at hlt
    linarith [mul_comm ε ‖x‖]
  have h := hx _ hmem
  rw [div_mul_cancel₀ _ hx1] at h
  exact hy h
end GlobalTheory.TraceAnnCompact
