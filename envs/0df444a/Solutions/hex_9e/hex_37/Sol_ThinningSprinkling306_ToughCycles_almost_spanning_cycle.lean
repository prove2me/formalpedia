-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.almost_spanning_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:48:12.86171+00:00
-- url     : https://prove2.me/submissions/f09da257-baf0-4a12-8234-740ba5b18f24

import Theorems.hex_a2.hex_78.Thm_ThinningSprinkling306_ToughCycles_reservoir_cycle
import Theorems.hex_70.hex_8f.Thm_ThinningSprinkling306_ToughCycles_Aux_forest_matchings
import Theorems.hex_a0.hex_68.Thm_ThinningSprinkling306_ToughCycles_Aux_reservoir_partition

open Filter
open ThinningSprinkling306.ToughCycles

lemma tough_mono {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {t s : ℝ}
    (h : ToughOn G W t) (hst : s ≤ t) : ToughOn G W s := by
  intro S hS h2
  have := h S hS h2
  have hc : (0 : ℝ) ≤ (components G (W \ S)).card := by positivity
  nlinarith

lemma cycle_long {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (h : CycleContaining G W) : LongCycle G (W.card : ℝ) := by
  obtain ⟨v, c, hc, hW⟩ := h
  refine ⟨v, c, hc, ?_⟩
  have hsub : W ⊆ c.support.tail.toFinset := by
    intro w hw
    have := hW w hw
    rw [List.mem_toFinset]
    rw [SimpleGraph.Walk.support_eq_cons] at this
    rcases List.mem_cons.1 this with h | h
    · subst h
      exact SimpleGraph.Walk.end_mem_tail_support (by
        intro h0; exact hc.ne_nil (by
          cases c with
          | nil => rfl
          | cons _ _ => simp at h0))
    · exact h
  have h1 := Finset.card_le_card hsub
  have h2 : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup]
    simp [SimpleGraph.Walk.length_support]
  exact_mod_cast h2 ▸ h1

theorem solution (n : ℕ → ℕ)
    (G : (j : ℕ) → SimpleGraph (Fin (n j))) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hG : ∀ᶠ j in atTop, Tough (G j) (t j))
    (ht : Tendsto (fun j => t j / (Real.log (n j : ℝ)) ^ 3) atTop atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      LongCycle (G j) ((1 - δ) * (n j : ℝ)) := by
  intro δ hδ
  set δ' : ℝ := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hpart := Aux.reservoir_partition n G t hn hG ht δ' hδ'0
  -- t j ≥ 1 eventually
  have hlog : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log (n j : ℝ) := by
    have : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact this.eventually_ge_atTop 1
  have ht1 : ∀ᶠ j in atTop, (1 : ℝ) ≤ t j := by
    filter_upwards [ht.eventually_ge_atTop 1, hlog] with j h1 h2
    have hp : (0 : ℝ) < Real.log (n j : ℝ) ^ 3 := by positivity
    have h3 : (1 : ℝ) ≤ Real.log (n j : ℝ) ^ 3 := one_le_pow₀ h2
    rw [le_div_iff₀ hp] at h1
    linarith
  have hn1 : ∀ᶠ j in atTop, 1 ≤ n j := hn.eventually_ge_atTop 1
  filter_upwards [hpart, hG, ht1, hn1] with j hP hGj ht1j hn1j
  obtain ⟨k, hk, hstop, V, hV, hV0, hres, hhall⟩ := hP
  obtain ⟨F, hF⟩ := Aux.forest_matchings (G j) V hV hhall
  have hV0ne : (V 0).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((V 0).card : ℝ) := by
      have : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn1j
      nlinarith
    exact_mod_cast this
  have hcyc := reservoir_cycle (G j) 1 one_pos le_rfl (tough_mono hGj ht1j) hk
    (by norm_num at hstop ⊢; linarith) V hV hV0ne F hres hF
  obtain ⟨v, c, hc, hlen⟩ := cycle_long hcyc
  refine ⟨v, c, hc, le_trans ?_ hlen⟩
  have : (0 : ℝ) ≤ (n j : ℝ) := by positivity
  nlinarith
