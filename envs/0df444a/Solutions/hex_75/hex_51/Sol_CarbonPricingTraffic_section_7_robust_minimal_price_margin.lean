-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_minimal_price_margin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:19.247974+00:00
-- url     : https://prove2.me/submissions/6bc31d0f-c6ec-44df-9595-f2c4dd811529

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error
import Theorems.hex_a0.hex_04.Thm_CarbonPricingTraffic_section_7_robust_misspecified_model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B ε δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hmargin : (Fintype.card N.Path : ℝ) * ε ^ 2 * ∑ ip, g ip ^ 2 ≤ μ ^ 2 * δ ^ 2)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lhat : ℝ) (hlhat : 0 ≤ lhat) (xhat : N.Flow) (hxhat : xhat ∈ N.WE1 τhat g lhat)
    (hxhatB : N.G1 g xhat ≤ B) :
    κ * (m - lhat) ≤ δ := by
  set K := ∑ ip, g ip ^ 2 with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  set Gf : ℝ → ℝ := fun t => N.G1 g (xs t) with hGf
  have lip : ∀ s t, 0 ≤ s → 0 ≤ t → μ * |Gf t - Gf s| ≤ |t - s| * K := fun s t hs ht =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t ht)).1
  have anti : ∀ s t, 0 ≤ s → s ≤ t → Gf t ≤ Gf s := fun s t hs hst =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t (hs.trans hst))).2.1 hst
  have uniq : ∀ t, 0 ≤ t → ∀ y ∈ N.WE1 τ g t, N.G1 g y = Gf t := by
    intro t ht y hy
    have h := (section_7_robust_price_implementation_error N τ μ hμ hsm g t t (xs t) y
      (hxs t ht) hy).1
    rw [sub_self, abs_zero, zero_mul] at h
    have : |N.G1 g y - Gf t| ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  obtain ⟨⟨hm0, hmB⟩, hmleast⟩ := hm
  have hGm : Gf m ≤ B := hmB _ (hxs m hm0)
  have below : ∀ t, 0 ≤ t → t < m → B < Gf t := by
    intro t ht htm
    by_contra hc; push Not at hc
    have : m ≤ t := hmleast ⟨ht, fun y hy => (uniq t ht y hy).trans_le hc⟩
    linarith
  have atm : 0 < m → Gf m = B := by
    intro hmpos
    by_contra hne
    have hlt : Gf m < B := lt_of_le_of_ne hGm hne
    set r := μ * (B - Gf m) / (K + 1)
    have hr : 0 < r := by
      apply div_pos (mul_pos hμ (by linarith)) (by linarith)
    set t := max 0 (m - r)
    have ht0 : 0 ≤ t := le_max_left _ _
    have htm : t < m := max_lt hmpos (by linarith)
    have hmt : m - t ≤ r := by
      have : m - r ≤ t := le_max_right _ _
      linarith
    have h1 := below t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := neg_abs_le (Gf m - Gf t)
      nlinarith [abs_nonneg (Gf m - Gf t)]
    have h4 : (m - t) * K ≤ r * K := mul_le_mul_of_nonneg_right hmt hK
    have h5 : r * K < μ * (B - Gf m) := by
      have hpos : 0 < μ * (B - Gf m) := mul_pos hμ (by linarith)
      have : r * (K + 1) = μ * (B - Gf m) := by
        simp only [r]; field_simp
      nlinarith
    have : μ * (Gf t - Gf m) < μ * (B - Gf m) := by linarith
    have : Gf t < B := by
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    linarith
  rcases le_or_gt m lhat with hle | hlt
  · nlinarith
  have hmpos : 0 < m := lt_of_le_of_lt hlhat hlt
  have hGm' := atm hmpos
  -- the true equilibrium at the nominal price is close to the nominal one
  obtain ⟨-, hG⟩ := section_7_robust_misspecified_model N τ τhat μ hμ hsm g g lhat xhat
    (xs lhat) hxhat (hxs lhat hlhat)
  have he : ∑ ip, (τhat xhat ip - τ xhat ip + lhat * (g ip - g ip)) ^ 2 ≤
      (Fintype.card N.Path : ℝ) * ε ^ 2 := by
    have : ∀ ip ∈ Finset.univ, (τhat xhat ip - τ xhat ip + lhat * (g ip - g ip)) ^ 2 ≤ ε ^ 2 := by
      intro ip _
      rw [sub_self, mul_zero, add_zero]
      have h := hε xhat hxhat.1 ip
      calc (τhat xhat ip - τ xhat ip) ^ 2 = |τhat xhat ip - τ xhat ip| ^ 2 := (sq_abs _).symm
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    have := Finset.sum_le_sum this
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have h1 : μ ^ 2 * (N.G1 g xhat - Gf lhat) ^ 2 ≤ μ ^ 2 * δ ^ 2 :=
    hG.trans ((mul_le_mul_of_nonneg_right he hK).trans hmargin)
  have h2 : (N.G1 g xhat - Gf lhat) ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 := (abs_le.mp (abs_le_of_sq_le_sq h2 hδ)).1
  have h4 := hdec lhat m hlhat hlt.le le_rfl
  change κ * (m - lhat) ≤ Gf lhat - Gf m at h4
  linarith
