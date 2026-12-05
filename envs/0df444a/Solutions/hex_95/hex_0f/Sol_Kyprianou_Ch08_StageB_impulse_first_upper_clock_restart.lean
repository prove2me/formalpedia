-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulse_first_upper_clock_restart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:04.839321+00:00
-- url     : https://prove2.me/submissions/fcadc43c-4338-4f55-a9ad-76d597ab8c9e

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_91.hex_32.Thm_Kyprianou_Ch08_StageB_sup_impulse_eligible_grid_bounded
import Theorems.hex_48.hex_78.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_restart_exact
import Theorems.hex_17.hex_6a.Thm_Kyprianou_Ch08_StageB_strict_lower_clock_restart_after_safe_prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a d : ℝ) (ha : 0 < a) (hxa : x ≤ a) (hd : 0 < d) (T : ℝ≥0)
    (h0 : X 0 w = 0)
    (hT : tauPlus X (x+d) w = (T : WithTop ℝ≥0))
    (hT₂ : (T : WithTop ℝ≥0) < tauPlus X (x+(2:ℝ)*d) w)
    (hAt : X T w = x+d) (hpre : ∀ s ≤ T, X s w ≤ x+d)
    (hSurvive : (T : WithTop ℝ≥0) < tauMinus (shifted X (a-x)) 0 w)
    (hB : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    let Y := fun s (_ : Unit) => X (T+s) w - X T w
    (∀ s, supImpulseReserve X x a d (T+s) w = supImpulseReserve Y 0 a d s ()) ∧
    @Eq ℝ≥0∞ (supImpulseRuin X x a d w)
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from supImpulseRuin Y 0 a d ())) := by
  intro Y
  have hYB (s : ℝ≥0) : BddAbove {z : ℝ | ∃ t : ℝ≥0, t ≤ s ∧ z = Y t ()} := by
    obtain ⟨B,hB⟩ := hB (T+s)
    refine ⟨B-X T w, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub_right (hB ⟨T+t, add_le_add_right ht T, rfl⟩) _
  have hR (s : ℝ≥0) : supImpulseReserve X x a d (T+s) w = supImpulseReserve Y 0 a d s () := by
    have hYgrid := sup_impulse_eligible_grid_bounded Y () 0 d s (hYB (s+1))
    simp only [zero_add] at hYgrid
    have hh := sup_impulse_payments_restart_exact X w x d hd T s hT hAt hpre hYgrid
    unfold supImpulseReserve
    rw [hh]
    dsimp only [Y]
    rw [hAt]
    ring
  have hSafe (s : ℝ≥0) (hs : s ≤ T) : 0 ≤ supImpulseReserve X x a d s w := by
    rcases lt_or_eq_of_le hs with hst | rfl
    · have hReserve := sup_impulse_reserve_in_stage X w x a d hd s 0 (Or.inl rfl)
        (by simpa [hT] using (WithTop.coe_lt_coe.mpr hst))
      rw [hReserve]
      norm_num
      by_cases hs0 : s = 0
      · simp only [hs0,h0,add_zero]
        exact sub_nonneg.mpr hxa
      · by_contra! hbad
        have hneg : shifted X (a-x) s w < 0 := hbad
        have hlow : tauMinus (shifted X (a-x)) 0 w ≤ (s : WithTop ℝ≥0) :=
          sInf_le ⟨s,pos_iff_ne_zero.mpr hs0,rfl,hneg⟩
        exact hSurvive.not_ge (hlow.trans (WithTop.coe_le_coe.mpr hs))
    · have hReserve := sup_impulse_reserve_in_stage X w x a d hd s 1
        (by exact Or.inr (by simpa [hT] using (show (s : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) from le_rfl)))
        (by norm_num; exact hT₂)
      rw [hReserve,hAt]
      norm_num
      linarith
  exact ⟨hR, strict_lower_clock_restart_after_safe_prefix
    (fun s => supImpulseReserve X x a d s w) (fun s => supImpulseReserve Y 0 a d s ())
    T hSafe hR⟩
