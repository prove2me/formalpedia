-- Prove2me | solution 1 for RecGaussColoring.Main.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:38.065948+00:00
-- url     : https://prove2.me/submissions/704d5e35-ad6f-4d0b-9458-c556300e535b

import Theorems.hex_a2.hex_bf.Thm_RecGaussColoring_Main_LD_step
import Definitions.hex_18.hex_a9.Def_RecGaussColoring_Main_Certificates

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD
open RecGaussColoring.Main Cohen2019.Robust

lemma c1_pos {c B : ℝ} (hc : 0 < c) : 0 < c1 c B := by unfold c1; positivity

lemma Kc_ge_one {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) : 1 ≤ Kc c B := by
  unfold Kc
  have h1 : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have h2 : 1 ≤ (3*(1+c)+1)*(B+1) := by nlinarith
  nlinarith

lemma tendsto_log_mul_div {K : ℝ} (hK : 0 < K) :
    Tendsto (fun x : ℝ => Real.log (K*x) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun x : ℝ => Real.log K * x⁻¹ + Real.log x / x) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log K)).add h1
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.log_mul hK.ne' hx.ne']; ring

lemma gap_bound {sD sW a b ω ω' M : ℝ} (hD0 : 0 ≤ sD) (hDM : sD ≤ M) (hW0 : 0 ≤ sW)
    (hWM : sW ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hω0 : 0 ≤ ω) (hω : ω ≤ 1/2) (hω' : ω ≤ ω') :
    0 ≤ (sD + a)*(sW + b)/(1 - ω) - sD*sW ∧
    (sD + a)*(sW + b)/(1 - ω) - sD*sW ≤ 2*(a*M + b*M + a*b + ω'*M^2) := by
  have h1 : 0 < 1 - ω := by linarith
  have e : (sD + a)*(sW + b)/(1 - ω) - sD*sW = (a*sW + b*sD + a*b + ω*(sD*sW))/(1-ω) := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']; ring
  rw [e]
  have hN0 : 0 ≤ a*sW + b*sD + a*b + ω*(sD*sW) := by positivity
  have hM0 : 0 ≤ M := le_trans hD0 hDM
  have hN : a*sW + b*sD + a*b + ω*(sD*sW) ≤ a*M + b*M + a*b + ω'*M^2 := by
    have h5 := mul_le_mul_of_nonneg_left hWM ha
    have h6 := mul_le_mul_of_nonneg_left hDM hb
    have h3 : sD*sW ≤ M^2 := by rw [sq]; exact mul_le_mul hDM hWM hW0 hM0
    have h4 : ω*(sD*sW) ≤ ω'*M^2 := mul_le_mul hω' h3 (by positivity) (le_trans hω0 hω')
    linarith
  refine ⟨div_nonneg hN0 h1.le, ?_⟩
  rw [div_le_iff₀ h1]
  have : 0 ≤ a*M + b*M + a*b + ω'*M^2 := le_trans hN0 hN
  nlinarith

lemma om_le {c B σ t : ℝ} (hc : 0 < c) (hB0 : 0 ≤ B) (ht1 : 1 ≤ t) (hσt : 1/t ≤ σ) :
    0 ≤ om c B σ (epsF c B t) ∧
    om c B σ (epsF c B t) ≤ 2 * (Real.log (Kc c B * t) / t) * (3*(1+c)) / c1 c B +
      Real.sqrt (6*(1+c)/c1 c B) * σ := by
  have ht : 0 < t := by linarith
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσt
  have hKc := Kc_ge_one (B := B) hc hB0
  have hlog : 0 ≤ Real.log (Kc c B * t) := Real.log_nonneg (by nlinarith)
  have hc1 := c1_pos (B := B) hc
  have heps : 0 ≤ epsF c B t := by unfold epsF; positivity
  unfold om
  refine ⟨by positivity, ?_⟩
  have h1 : epsF c B t * (3*(1+c)) / (c1 c B * σ) ≤ epsF c B t * (3*(1+c)) / (c1 c B * (1/t)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hσt hc1.le)
  have h2 : epsF c B t * (3*(1+c)) / (c1 c B * (1/t)) =
      2 * (Real.log (Kc c B * t) / t) * (3*(1+c)) / c1 c B := by
    unfold epsF; field_simp
  linarith

lemma tsqrt {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (f k)) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def] using this

lemma le_of_abs_div_le {e s ξ : ℝ} (hs : 0 < s) (h : |e / s| ≤ ξ) : e ≤ ξ * s :=
  calc e = e / s * s := by field_simp
    _ ≤ ξ * s := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h) hs.le

lemma lt_of_abs_div_lt {e s ξ : ℝ} (hs : 0 < s) (h : |e / s| < ξ) : e < ξ * s :=
  calc e = e / s * s := by field_simp
    _ < ξ * s := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self _) h) hs

lemma sig_ge {ξ t : ℝ} (hξt : 1/t ≤ ξ) (hξ0 : 0 ≤ ξ) (hs : Real.sqrt (Real.sqrt ξ) ≤ 1) :
    1/t ≤ Real.sqrt (Real.sqrt ξ) := by
  have hσ4 : (Real.sqrt (Real.sqrt ξ))^4 = ξ := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hξ0]
  have : (Real.sqrt (Real.sqrt ξ))^4 ≤ Real.sqrt (Real.sqrt ξ) := by
    have := pow_le_pow_of_le_one (Real.sqrt_nonneg _) hs (by norm_num : 1 ≤ 4); simpa using this
  linarith



end RecGaussColoring.Main.LD

open RecGaussColoring.Main RecGaussColoring.Main.LD Cohen2019.Robust

set_option maxHeartbeats 4000000 in
theorem solution (c : ℝ) (hc : 0 < c) (d : ℕ → ℕ)
    (t lam E U : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hb : ∃ B : ℝ, ∀ k, |lam k| ≤ B ∧ |E k| ≤ B ∧ |U k| ≤ B)
    (X : (k : ℕ) → Finset (Space (d k)))
    (Y : (k : ℕ) → Space (d k) → Finset (Space (d k)))
    (eX fX lX eY fY nY lY : ℕ → ℝ)
    (heX : SmallO eX t) (hfX : SmallOSq fX t) (hlX : SmallOSq lX t)
    (heY : SmallO eY t) (hfY : SmallOSq fY t)
    (hnY : Vanishes nY) (hlY : SmallOSq lY t)
    (hdata : ∀ᶠ k in atTop,
      0 ≤ E k ∧ 0 ≤ lam k ∧ lam k ≤ Real.sqrt (E k) ∧
      1/(1+c) ≤ (U k)^2 ∧
      IsCover (X k) (lam k*t k-eX k) (Real.exp (-fX k)) ∧
      (∀ x ∈ X k, ‖x‖ ≤ 1) ∧
      Real.log ((X k).card : ℝ) ≤ E k/2*(t k)^2+lX k ∧
      ∀ x ∈ X k,
        (∀ y ∈ Y k x, ⟪y,x⟫ = 0) ∧
        IsCover (Y k x) (Real.sqrt 3*t k-eY k) (Real.exp (-fY k)) ∧
        (∀ y ∈ Y k x, ‖y‖ ≤ U k+nY k) ∧
        Real.log ((Y k x).card : ℝ) ≤ 3*(1+c)/2*(t k)^2+lY k) :
  ∃ e₁ e₂ f : ℕ → ℝ, SmallO e₁ t ∧ SmallO e₂ t ∧ SmallOSq f t ∧
    ∀ᶠ k in atTop, Real.exp (-f k) ≤ gaussProb
      {g | ∃ x ∈ X k, ∃ y ∈ Y k x,
        lam k*t k-e₁ k ≤ ⟪g,x⟫ ∧
        (Real.sqrt 3-Real.sqrt ((E k-(lam k)^2)*((U k)^2-1/(1+c))))*t k-e₂ k ≤ ⟪g,y⟫} := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0).1
  simp only [SmallOSq, SmallO, Vanishes] at heX hfX hlX heY hfY hnY hlY ⊢
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℕ → ℝ, ξ = fun k => |eX k / t k| + |fX k / (t k)^2| +
      |lX k / (t k)^2| + |eY k / t k| + |fY k / (t k)^2| + |nY k| + |lY k / (t k)^2| +
      1 / t k := ⟨_, rfl⟩
  have hinv : Tendsto (fun k => 1 / t k) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp ht
    simpa [one_div, Function.comp_def] using this
  have hξ : Tendsto ξ atTop (𝓝 0) := by
    rw [hξdef]
    have := ((((((heX.abs.add hfX.abs).add hlX.abs).add heY.abs).add hfY.abs).add hnY.abs).add
      hlY.abs).add hinv
    simpa using this
  have hξk : ∀ k, ξ k = |eX k / t k| + |fX k / (t k)^2| +
      |lX k / (t k)^2| + |eY k / t k| + |fY k / (t k)^2| + |nY k| + |lY k / (t k)^2| +
      1 / t k := fun k => by rw [hξdef]
  have hσ : Tendsto (fun k => Real.sqrt (Real.sqrt (ξ k))) atTop (𝓝 0) := by
    exact tsqrt (tsqrt hξ)
  have hKc := Kc_ge_one (B := B) hc hB0
  have hL : Tendsto (fun k => Real.log (Kc c B * t k) / t k) atTop (𝓝 0) :=
    (tendsto_log_mul_div (lt_of_lt_of_le one_pos hKc)).comp ht
  have hωbar : Tendsto (fun k => 2 * (Real.log (Kc c B * t k) / t k) * (3*(1+c)) / c1 c B +
      Real.sqrt (6*(1+c)/c1 c B) * Real.sqrt (Real.sqrt (ξ k))) atTop (𝓝 0) := by
    have := (((hL.const_mul 2).mul_const (3*(1+c))).div_const (c1 c B)).add
      (hσ.const_mul (Real.sqrt (6*(1+c)/c1 c B)))
    simpa using this
  have hKt' : Tendsto (fun k => 1 / t k + 2 * (Real.log (Kc c B * t k) / t k)) atTop (𝓝 0) := by
    simpa using hinv.add (hL.const_mul 2)
  have hq : 0 < c1 c B / (3*(1+c)) := div_pos (c1_pos hc) (by positivity)
  -- auxiliary limits for the threshold loss
  set M := B + 1 with hM
  have ha : Tendsto (fun k => aa (Real.sqrt (Real.sqrt (ξ k))) (ξ k)) atTop (𝓝 0) := by
    unfold aa
    have h2 : Tendsto (fun k => 2 * ξ k) atTop (𝓝 0) := by simpa using hξ.const_mul 2
    simpa using (tsqrt hσ).add (tsqrt h2)
  have hbb : Tendsto (fun k => bb c (Real.sqrt (Real.sqrt (ξ k))) (ξ k)) atTop (𝓝 0) := by
    unfold bb
    have h2 : Tendsto (fun k => Real.sqrt (Real.sqrt (ξ k)) + (6+4*c) * ξ k) atTop (𝓝 0) := by
      simpa using hσ.add (hξ.const_mul (6+4*c))
    exact tsqrt h2
  have hG := ((((ha.mul_const M).add (hbb.mul_const M)).add (ha.mul hbb)).add
      (hωbar.mul_const (M^2))).const_mul 2
  simp only [zero_mul, add_zero, mul_zero] at hG
  have hξt : ∀ k, 1 / t k ≤ ξ k := fun k => by
    rw [hξk]
    linarith [abs_nonneg (eX k / t k), abs_nonneg (fX k / (t k)^2), abs_nonneg (lX k / (t k)^2),
      abs_nonneg (eY k / t k), abs_nonneg (fY k / (t k)^2), abs_nonneg (nY k),
      abs_nonneg (lY k / (t k)^2)]
  have ev1 := ht.eventually_ge_atTop 1
  have ev2 := ht.eventually_ge_atTop (8 * Real.log 2)
  have ev3 : ∀ᶠ k in atTop, ξ k ≤ 1/2 := hξ.eventually (ge_mem_nhds (by norm_num))
  have ev4 : ∀ᶠ k in atTop, (2*B+1) * (Real.sqrt (Real.sqrt (ξ k)))^3 ≤ 1 := by
    have : Tendsto (fun k => (2*B+1) * (Real.sqrt (Real.sqrt (ξ k)))^3) atTop (𝓝 0) := by
      simpa using (hσ.pow 3).const_mul (2*B+1)
    exact this.eventually (ge_mem_nhds (by norm_num))
  have ev5 : ∀ᶠ k in atTop, (Real.sqrt (Real.sqrt (ξ k)))^3 * (1+B) ≤ 1/8 := by
    have : Tendsto (fun k => (Real.sqrt (Real.sqrt (ξ k)))^3 * (1+B)) atTop (𝓝 0) := by
      simpa using (hσ.pow 3).mul_const (1+B)
    exact this.eventually (ge_mem_nhds (by norm_num))
  have ev6 : ∀ᶠ k in atTop, Real.sqrt (Real.sqrt (ξ k)) ≤ 1 :=
    hσ.eventually (ge_mem_nhds one_pos)
  have ev7 : ∀ᶠ k in atTop, 2 * (Real.log (Kc c B * t k) / t k) * (3*(1+c)) / c1 c B +
      Real.sqrt (6*(1+c)/c1 c B) * Real.sqrt (Real.sqrt (ξ k)) ≤ 1/2 :=
    hωbar.eventually (ge_mem_nhds (by norm_num))
  have ev8 : ∀ᶠ k in atTop, 1 / t k + 2 * (Real.log (Kc c B * t k) / t k) ≤
      c1 c B / (3*(1+c)) := hKt'.eventually (ge_mem_nhds hq)
  -- the per-index facts
  have evom : ∀ᶠ k in atTop,
      0 ≤ om c B (Real.sqrt (Real.sqrt (ξ k))) (epsF c B (t k)) ∧
      om c B (Real.sqrt (Real.sqrt (ξ k))) (epsF c B (t k)) ≤
        2 * (Real.log (Kc c B * t k) / t k) * (3*(1+c)) / c1 c B +
          Real.sqrt (6*(1+c)/c1 c B) * Real.sqrt (Real.sqrt (ξ k)) := by
    filter_upwards [ev1, ev6] with k h1 h6
    have htk : 0 < t k := by linarith
    have hξ0 : 0 ≤ ξ k := le_trans (by positivity) (hξt k)
    exact om_le hc hB0 h1 (sig_ge (hξt k) hξ0 h6)
  refine ⟨fun k => ξ k * t k,
    fun k => ξ k * t k + VV c B (Real.sqrt (Real.sqrt (ξ k))) (ξ k) (epsF c B (t k))
      (E k - (lam k)^2) ((U k)^2 - 1/(1+c)) * t k -
      Real.sqrt ((E k - (lam k)^2) * ((U k)^2 - 1/(1+c))) * t k,
    fun k => ξ k * (t k)^2 + Real.log 2, ?_, ?_, ?_, ?_⟩
  · refine hξ.congr' ?_
    filter_upwards [ev1] with k hk
    exact (mul_div_cancel_right₀ _ (by linarith)).symm
  · have hgap : Tendsto (fun k => VV c B (Real.sqrt (Real.sqrt (ξ k))) (ξ k) (epsF c B (t k))
        (E k - (lam k)^2) ((U k)^2 - 1/(1+c)) -
        Real.sqrt (E k - (lam k)^2) * Real.sqrt ((U k)^2 - 1/(1+c))) atTop (𝓝 0) := by
      have evg : ∀ᶠ k in atTop,
          0 ≤ VV c B (Real.sqrt (Real.sqrt (ξ k))) (ξ k) (epsF c B (t k))
            (E k - (lam k)^2) ((U k)^2 - 1/(1+c)) -
            Real.sqrt (E k - (lam k)^2) * Real.sqrt ((U k)^2 - 1/(1+c)) ∧
          VV c B (Real.sqrt (Real.sqrt (ξ k))) (ξ k) (epsF c B (t k))
            (E k - (lam k)^2) ((U k)^2 - 1/(1+c)) -
            Real.sqrt (E k - (lam k)^2) * Real.sqrt ((U k)^2 - 1/(1+c)) ≤
          2 * (aa (Real.sqrt (Real.sqrt (ξ k))) (ξ k) * M +
            bb c (Real.sqrt (Real.sqrt (ξ k))) (ξ k) * M +
            aa (Real.sqrt (Real.sqrt (ξ k))) (ξ k) * bb c (Real.sqrt (Real.sqrt (ξ k))) (ξ k) +
            (2 * (Real.log (Kc c B * t k) / t k) * (3*(1+c)) / c1 c B +
              Real.sqrt (6*(1+c)/c1 c B) * Real.sqrt (Real.sqrt (ξ k))) * M^2) := by
        filter_upwards [hdata, evom, ev7] with k hd hom h7
        obtain ⟨hE0, hlam0, hlamE, hU, -⟩ := hd
        obtain ⟨hlk, hEk, hUk⟩ := hB k
        have hlam2 : (lam k)^2 ≤ E k := by
          have := pow_le_pow_left₀ hlam0 hlamE 2; rwa [Real.sq_sqrt hE0] at this
        have hDM : Real.sqrt (E k - (lam k)^2) ≤ M := by
          calc Real.sqrt (E k - (lam k)^2) ≤ Real.sqrt (M^2) := by
                apply Real.sqrt_le_sqrt
                have := le_abs_self (E k)
                nlinarith
            _ = M := Real.sqrt_sq (by linarith)
        have hWM : Real.sqrt ((U k)^2 - 1/(1+c)) ≤ M := by
          calc Real.sqrt ((U k)^2 - 1/(1+c)) ≤ Real.sqrt (M^2) := by
                apply Real.sqrt_le_sqrt
                have h1 : (U k)^2 ≤ B^2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hUk 2
                have : (0:ℝ) < 1/(1+c) := by positivity
                nlinarith
            _ = M := Real.sqrt_sq (by linarith)
        have hab : 0 ≤ aa (Real.sqrt (Real.sqrt (ξ k))) (ξ k) := by unfold aa; positivity
        have hbb0 : 0 ≤ bb c (Real.sqrt (Real.sqrt (ξ k))) (ξ k) := by unfold bb; positivity
        exact gap_bound (Real.sqrt_nonneg _) hDM (Real.sqrt_nonneg _) hWM hab hbb0 hom.1
          (le_trans hom.2 h7) hom.2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
        (evg.mono fun k h => h.1) (evg.mono fun k h => h.2)
    have := hξ.add hgap
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [ev1, hdata] with k hk hd
    obtain ⟨hE0, hlam0, hlamE, -⟩ := hd
    have hlam2 : (lam k)^2 ≤ E k := by
      have := pow_le_pow_left₀ hlam0 hlamE 2; rwa [Real.sq_sqrt hE0] at this
    rw [Real.sqrt_mul (by linarith)]
    field_simp
    ring
  · have := hξ.add ((hinv.pow 2).const_mul (Real.log 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at this
    refine this.congr' ?_
    filter_upwards [ev1] with k hk
    have : t k ≠ 0 := by linarith
    field_simp
  · filter_upwards [hdata, ev1, ev2, ev3, ev4, ev5, ev6, evom, ev7, ev8] with k hd h1 h2 h3 h4 h5 h6
      hom h7 h8
    obtain ⟨hE0, hlam0, hlamE, hU, hXc, hXn, hXcard, hYall⟩ := hd
    have htk : 0 < t k := by linarith
    have ht2 : 0 < (t k)^2 := by positivity
    obtain ⟨hlk, hEk, hUk⟩ := hB k
    have hnn := fun z : ℝ => abs_nonneg z
    have hinvp : 0 < 1 / t k := by positivity
    have hK : 1 + 2 * Real.log (Kc c B * t k) ≤ c1 c B * t k / (3*(1+c)) := by
      have e : (1 + 2 * Real.log (Kc c B * t k)) / t k =
          1 / t k + 2 * (Real.log (Kc c B * t k) / t k) := by ring
      have h8' := h8; rw [← e, div_le_iff₀ htk] at h8'
      calc _ ≤ _ := h8'
        _ = _ := by ring
    have hxk := hξk k
    have b1 : |eX k / t k| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b2 : |fX k / (t k)^2| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b3 : |lX k / (t k)^2| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b4 : |eY k / t k| < ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b5 : |fY k / (t k)^2| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b6 : |nY k| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have b7 : |lY k / (t k)^2| ≤ ξ k := by linarith [hnn (eX k / t k), hnn (fX k / (t k)^2), hnn (lX k / (t k)^2), hnn (eY k / t k), hnn (fY k / (t k)^2), hnn (nY k), hnn (lY k / (t k)^2)]
    have h := step (X k) (Y k) c (t k) (ξ k) (lam k) (E k) (U k) B (eX k) (fX k) (lX k) (eY k)
      (fY k) (nY k) (lY k) hc h1 (hξt k) h3 (le_trans (le_abs_self _) hlk) hUk h4 h5 h6
      (le_trans hom.2 h7) hK h2 hE0 hlam0 hlamE hU hXc hXn hXcard hYall
      (le_of_abs_div_le htk b1) (le_of_abs_div_le ht2 b2) (le_of_abs_div_le ht2 b3)
      (lt_of_abs_div_lt htk b4) (le_of_abs_div_le ht2 b5) (le_trans (le_abs_self _) b6)
      (le_of_abs_div_le ht2 b7)
    refine h.trans_eq (congrArg _ (Set.ext fun g => ?_))
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, y, hy, h1, h2⟩; exact ⟨x, hx, y, hy, h1, by linarith⟩
    · rintro ⟨x, hx, y, hy, h1, h2⟩; exact ⟨x, hx, y, hy, h1, by linarith⟩
