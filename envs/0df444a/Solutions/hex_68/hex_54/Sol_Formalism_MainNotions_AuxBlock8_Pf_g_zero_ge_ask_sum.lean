-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.g_zero_ge_ask_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:10.99775+00:00
-- url     : https://prove2.me/submissions/423bb69a-2200-41dd-891b-3e56b54dd644

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_b3.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_fill_ge_one
import Theorems.hex_f8.hex_b5.Thm_Formalism_MainNotions_AuxBlock8_Pf_capU_bounds
import Theorems.hex_48.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_a_bounds
import Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_e7.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_tsum_truncated_shift_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (hW : InWin L a b)
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D)
    (hEx : ∀ s ∈ topsOn X p t0, ∀ e, Excl D p s e → (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e)) :
    ∑ s ∈ topsOn X p t0, (askP X a b p j s - 3 * cG L * Real.logb p (2 * L.sc.a)) - dl X K p t0 ≤
      g0 X K a b p j t0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨_, _, hSc, _⟩ := basics P
  have hcG : 0 ≤ cG L := by unfold cG; linarith
  have hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ) := fun t ht => (hW t ht).2.2
  unfold g0
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨ha1, ha2, ha3, _, _⟩ := a_bounds P a b hW s (mem_TT_of_topsOn X p t0 s hs)
  have ha := sc_one_lt_a L.sc
  have hask : askP X a b p j s = ∑' e : ℕ, if Odd e ∧ ¬ Excl D p s e then
      max 0 ((a s : ℝ) / (p : ℝ) ^ e - fill X b j (partner D p s e)) else 0 := by
    unfold askP
    congr 1
    funext e
    by_cases ho : Odd e
    · by_cases hx : Excl D p s e
      · rw [if_pos ho, if_neg (fun h => h.2 hx), max_eq_left (by linarith [hEx s hs e hx])]
      · rw [if_pos ho, if_pos ⟨ho, hx⟩]
    · rw [if_neg ho, if_neg (fun h => ho h.1)]
  rw [hask]
  unfold al
  exact @tsum_truncated_shift_le (p : ℝ) (a s : ℝ) (cG L) (2 * L.sc.a) hp2 hcG ha3 (by linarith) (by linarith)
    (fun e => fill X b j (partner D p s e)) (fun e => capU X b p j s e)
    (fun e => fill_ge_one P X b hb j _) (fun e => (capU_bounds P X b hb p j hj s e).1)
    (fun e => (capU_bounds P X b hb p j hj s e).2) (fun e => Odd e ∧ ¬ Excl D p s e) _ (fun e h => h.1)
end Formalism.MainNotions.AuxBlock8.Pf
