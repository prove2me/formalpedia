-- Prove2me | solution 1 for HLambdaG.Main.Supplement.theorem_1_e_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:56.677677+00:00
-- url     : https://prove2.me/submissions/4bae4082-0e47-47b2-b1d8-da2cd22b3337

import Mathlib
import Definitions.hex_57.hex_24.Def_HLambdaG_Main_Setting

open scoped NNReal

open HLambdaG
open HLambdaG.Main

open Filter Topology

/-- Theorem 1(e), p. 639, corrected: under the conditions of the (corrected) part (a),
i.e. `s⁻¹T₁(s) → λ⁻¹` and (14), if `H(t)` or `G(s)` has a finite limit then
`lim sup H(t) ≤ lim inf λG(s)`. -/
theorem solution
    (C : CumulativeInput) (τ₁ : TimeChange) (lam : ℝ) (hlam : 0 < lam)
    (hT₁ : Tendsto (fun s : ℝ≥0 => (τ₁.T s : ℝ) / (s : ℝ)) atTop (𝓝 lam⁻¹))
    (h14 : Cond14 C τ₁)
    (hlim : (∃ h : ℝ, Tendsto (H C) atTop (𝓝 h)) ∨ (∃ g : ℝ, Tendsto (G C) atTop (𝓝 g))) :
    limsupE (H C) ≤ liminfE (fun s => lam * G C s) := by
      -- coercion tends to infinity
      have hcoe : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
      -- shifted ratio
      have hsub : ∀ c : ℝ≥0, Tendsto (fun s : ℝ≥0 => s - c) atTop atTop := by
        intro c
        rw [tendsto_atTop_atTop]
        intro b
        exact ⟨b + c, fun a ha => le_tsub_of_add_le_right ha⟩
      have hshift : ∀ c : ℝ≥0, Tendsto (fun s : ℝ≥0 => (τ₁.T (s - c) : ℝ) / (s : ℝ)) atTop (𝓝 lam⁻¹) := by
        intro c
        have h1 := hT₁.comp (hsub c)
        have h2 : Tendsto (fun s : ℝ≥0 => 1 - (c : ℝ) * (s : ℝ)⁻¹) atTop (𝓝 1) := by
          have := (tendsto_inv_atTop_zero.comp hcoe).const_mul (c : ℝ)
          simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
        have h3 := h1.mul h2
        rw [mul_one] at h3
        apply h3.congr'
        filter_upwards [eventually_gt_atTop (c + 1)] with s hs
        have hcs : c < s := lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hs
        have hpos : (0:ℝ) < ((s - c : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_pos]; exact tsub_pos_of_lt hcs
        have hs0 : (0:ℝ) < (s : ℝ) := by
          have : (0:ℝ≥0) < s := lt_of_le_of_lt (bot_le : (0:ℝ≥0) ≤ c) hcs
          exact_mod_cast this
        simp only [Function.comp]
        rw [NNReal.coe_sub hcs.le] at hpos ⊢
        field_simp
      have hll_le : ∀ s, leftLim τ₁ s ≤ τ₁.T s := fun s =>
        csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact τ₁.mono (le_of_lt hx))
      have hll_ge : ∀ s x, x < s → τ₁.T x ≤ leftLim τ₁ s := fun s x hx =>
        le_csSup ⟨τ₁.T s, by rintro _ ⟨y, hy, rfl⟩; exact τ₁.mono (le_of_lt hy)⟩ ⟨x, hx, rfl⟩
      have hFmono : ∀ a b : ℝ≥0, a ≤ b → FInfT C a ≤ FInfT C b := fun a b hab =>
        ciSup_mono (C.bdd_s b) (fun s => C.mono_t s hab)
      have key : ∀ s : ℝ≥0, (s:ℝ)⁻¹ * FInfT C (leftLim τ₁ s) +
          (s:ℝ)⁻¹ * (C.F s (leftLim τ₁ s) - FInfT C (leftLim τ₁ s)) ≤ G C s := by
        intro s
        have h1 : C.F s (leftLim τ₁ s) ≤ FsInf C s := le_ciSup (C.bdd_t s) _
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (NNReal.coe_nonneg s))
        unfold G
        linarith [show (s:ℝ)⁻¹ * FInfT C (leftLim τ₁ s) +
          (s:ℝ)⁻¹ * (C.F s (leftLim τ₁ s) - FInfT C (leftLim τ₁ s)) = (s:ℝ)⁻¹ * C.F s (leftLim τ₁ s) by ring]
      have hT0 : Tendsto (fun s : ℝ≥0 => (τ₁.T s : ℝ) / (s : ℝ)) atTop (𝓝 lam⁻¹) := hT₁
      have hu : Tendsto (fun s : ℝ≥0 => (leftLim τ₁ s : ℝ) / (s : ℝ)) atTop (𝓝 lam⁻¹) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hshift 1) hT0 ?_ ?_
        · filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with s hs
          apply div_le_div_of_nonneg_right _ (NNReal.coe_nonneg s)
          exact_mod_cast hll_ge s (s - 1) (tsub_lt_self (lt_of_lt_of_le zero_lt_one hs) zero_lt_one)
        · filter_upwards with s
          apply div_le_div_of_nonneg_right _ (NNReal.coe_nonneg s)
          exact_mod_cast hll_le s
      have hu_top : Tendsto (leftLim τ₁) atTop atTop := by
        refine tendsto_atTop_mono' _ ?_ (τ₁.tendsto.comp (hsub 1))
        filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with s hs
        exact hll_ge s (s - 1) (tsub_lt_self (lt_of_lt_of_le zero_lt_one hs) zero_lt_one)
      rcases hlim with ⟨h, hH⟩ | ⟨g, hG⟩
      · have hHu : Tendsto (fun s => H C (leftLim τ₁ s)) atTop (𝓝 h) := hH.comp hu_top
        have hf : Tendsto (fun s : ℝ≥0 => lam * (((leftLim τ₁ s : ℝ) / (s : ℝ)) * H C (leftLim τ₁ s) +
            (s:ℝ)⁻¹ * (C.F s (leftLim τ₁ s) - FInfT C (leftLim τ₁ s)))) atTop (𝓝 h) := by
          have := ((hu.mul hHu).add h14).const_mul lam
          convert this using 2
          field_simp
          ring
        have hev : ∀ᶠ s : ℝ≥0 in atTop, lam * (((leftLim τ₁ s : ℝ) / (s : ℝ)) * H C (leftLim τ₁ s) +
            (s:ℝ)⁻¹ * (C.F s (leftLim τ₁ s) - FInfT C (leftLim τ₁ s))) ≤ lam * G C s := by
          filter_upwards [hu_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with s hs1 hs2
          apply mul_le_mul_of_nonneg_left _ hlam.le
          have hu0 : (0:ℝ) < (leftLim τ₁ s : ℝ) := by exact_mod_cast hs1
          have hs0 : (0:ℝ) < (s : ℝ) := by exact_mod_cast hs2
          have : ((leftLim τ₁ s : ℝ) / (s : ℝ)) * H C (leftLim τ₁ s) = (s:ℝ)⁻¹ * FInfT C (leftLim τ₁ s) := by
            unfold H; field_simp
          rw [this]; exact key s
        unfold limsupE liminfE
        have e1 := ((continuous_coe_real_ereal.tendsto h).comp hH).limsup_eq
        have e2 := ((continuous_coe_real_ereal.tendsto h).comp hf).liminf_eq
        simp only [Function.comp_def] at e1 e2
        rw [e1, ← e2]
        exact liminf_le_liminf (by filter_upwards [hev] with s hs; exact EReal.coe_le_coe_iff.2 hs)
      · have hS : ∀ t : ℝ≥0, {s | t < τ₁.T s}.Nonempty := fun t =>
          (τ₁.tendsto.eventually (eventually_gt_atTop t)).exists
        have hσ_gt : ∀ t : ℝ≥0, t < leftLim τ₁ (inv τ₁ t + 1) := by
          intro t
          obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt (hS t) (show inv τ₁ t < inv τ₁ t + 1 from
            lt_add_of_pos_right _ zero_lt_one)
          exact lt_of_lt_of_le hy (hll_ge _ _ hylt)
        have hσ_T : ∀ t : ℝ≥0, t < τ₁.T (inv τ₁ t + 1) := fun t => lt_of_lt_of_le (hσ_gt t) (hll_le _)
        have hσ_lo : ∀ t : ℝ≥0, 3 ≤ inv τ₁ t + 1 → τ₁.T (inv τ₁ t + 1 - 2) ≤ t := by
          intro t h3
          by_contra hlt
          rw [not_le] at hlt
          have h1 : inv τ₁ t ≤ inv τ₁ t + 1 - 2 := csInf_le' hlt
          have h2 : inv τ₁ t + 1 - 2 < inv τ₁ t := by
            rw [tsub_lt_iff_right (le_trans (by norm_num) h3)]
            exact add_lt_add_right (by norm_num : (1:ℝ≥0) < 2) _
          exact absurd h1 (not_le.2 h2)
        have hσ_top : Tendsto (fun t => inv τ₁ t + 1) atTop atTop := by
          rw [tendsto_atTop]
          intro b
          filter_upwards [eventually_ge_atTop (τ₁.T b)] with t ht
          by_contra hlt
          rw [not_le] at hlt
          have := τ₁.mono hlt.le
          exact absurd (lt_of_lt_of_le (hσ_T t) this) (not_lt.2 ht)
        have hratio : Tendsto (fun t : ℝ≥0 => (t : ℝ) / ((inv τ₁ t + 1 : ℝ≥0) : ℝ)) atTop (𝓝 lam⁻¹) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hshift 2).comp hσ_top) (hT0.comp hσ_top) ?_ ?_
          · filter_upwards [hσ_top.eventually (eventually_ge_atTop 3)] with t ht
            simp only [Function.comp]
            apply div_le_div_of_nonneg_right _ (NNReal.coe_nonneg _)
            exact_mod_cast hσ_lo t ht
          · filter_upwards with t
            simp only [Function.comp]
            apply div_le_div_of_nonneg_right _ (NNReal.coe_nonneg _)
            exact_mod_cast (hσ_T t).le
        have hratio' : Tendsto (fun t : ℝ≥0 => ((inv τ₁ t + 1 : ℝ≥0) : ℝ) / (t : ℝ)) atTop (𝓝 lam) := by
          have := hratio.inv₀ (inv_ne_zero hlam.ne')
          simpa [inv_div] using this
        have hk : Tendsto (fun t : ℝ≥0 => ((inv τ₁ t + 1 : ℝ≥0) : ℝ) / (t : ℝ) *
            (G C (inv τ₁ t + 1) - ((inv τ₁ t + 1 : ℝ≥0) : ℝ)⁻¹ *
              (C.F (inv τ₁ t + 1) (leftLim τ₁ (inv τ₁ t + 1)) - FInfT C (leftLim τ₁ (inv τ₁ t + 1)))))
            atTop (𝓝 (lam * g)) := by
          have := hratio'.mul ((hG.comp hσ_top).sub (h14.comp hσ_top))
          simpa using this
        have hev : ∀ᶠ t : ℝ≥0 in atTop, H C t ≤ ((inv τ₁ t + 1 : ℝ≥0) : ℝ) / (t : ℝ) *
            (G C (inv τ₁ t + 1) - ((inv τ₁ t + 1 : ℝ≥0) : ℝ)⁻¹ *
              (C.F (inv τ₁ t + 1) (leftLim τ₁ (inv τ₁ t + 1)) - FInfT C (leftLim τ₁ (inv τ₁ t + 1)))) := by
          filter_upwards [eventually_gt_atTop 0] with t ht
          have ht0 : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
          have hσ0 : (0:ℝ) < ((inv τ₁ t + 1 : ℝ≥0) : ℝ) := by
            have : (0:ℝ≥0) < inv τ₁ t + 1 := lt_of_lt_of_le zero_lt_one le_add_self
            exact_mod_cast this
          have hk1 := key (inv τ₁ t + 1)
          have hm := hFmono t _ (hσ_gt t).le
          set σ : ℝ := ((inv τ₁ t + 1 : ℝ≥0) : ℝ) with hσdef
          set A := FInfT C (leftLim τ₁ (inv τ₁ t + 1))
          set B := C.F (inv τ₁ t + 1) (leftLim τ₁ (inv τ₁ t + 1))
          set Gs := G C (inv τ₁ t + 1)
          have e : σ⁻¹ * A + σ⁻¹ * (B - A) = σ⁻¹ * B := by ring
          unfold H
          have step1 : (t:ℝ)⁻¹ * FInfT C t ≤ (t:ℝ)⁻¹ * A :=
            mul_le_mul_of_nonneg_left hm (inv_nonneg.2 ht0.le)
          have step2 : (t:ℝ)⁻¹ * A = σ / t * (σ⁻¹ * A) := by field_simp
          have step3 : σ⁻¹ * A ≤ Gs - σ⁻¹ * (B - A) := by linarith
          have step4 := mul_le_mul_of_nonneg_left step3 (div_nonneg hσ0.le ht0.le)
          linarith
        unfold limsupE liminfE
        have e1 := ((continuous_coe_real_ereal.tendsto _).comp hk).limsup_eq
        have e2 := ((continuous_coe_real_ereal.tendsto _).comp (hG.const_mul lam)).liminf_eq
        simp only [Function.comp_def] at e1 e2
        rw [e2, ← e1]
        exact limsup_le_limsup (by filter_upwards [hev] with s hs; exact EReal.coe_le_coe_iff.2 hs)
