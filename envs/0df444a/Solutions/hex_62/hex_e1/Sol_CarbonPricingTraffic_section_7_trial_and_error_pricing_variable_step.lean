-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_variable_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:10:09.23001+00:00
-- url     : https://prove2.me/submissions/594b3309-ee4c-453a-aa1e-01771d22cd7b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαK : ∀ k, α k * ∑ ip, g ip ^ 2 ≤ μ) (hdiv : ¬ Summable α)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α k * (N.G1 g (xs (lam k)) - B))) :
    Monotone lam ∧ (∀ k, lam k ≤ m) ∧ Filter.Tendsto lam Filter.atTop (nhds m) := by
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
  -- invariant
  have inv : ∀ k, 0 ≤ lam k ∧ lam k ≤ m := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨le_refl 0, hm0⟩
    | succ k ih =>
      obtain ⟨hk0, hkm⟩ := ih
      rw [hstep k]
      refine ⟨le_max_left _ _, max_le hm0 ?_⟩
      have h2 := lip (lam k) m hk0 hm0
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - lam k)] at h2
      have h3 : μ * (Gf (lam k) - Gf m) ≤ (m - lam k) * K := by
        have := le_abs_self (Gf (lam k) - Gf m)
        rw [abs_sub_comm] at this
        nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
      have h4 : μ * (α k * (Gf (lam k) - B)) ≤ μ * (m - lam k) := by
        calc μ * (α k * (Gf (lam k) - B)) ≤ α k * (μ * (Gf (lam k) - Gf m)) := by
              have : 0 ≤ α k * μ * (B - Gf m) := by
                apply mul_nonneg (mul_nonneg (hα k).le hμ.le); linarith
              nlinarith
          _ ≤ α k * ((m - lam k) * K) := mul_le_mul_of_nonneg_left h3 (hα k).le
          _ = (m - lam k) * (α k * K) := by ring
          _ ≤ (m - lam k) * μ := mul_le_mul_of_nonneg_left (hαK k) (by linarith)
          _ = μ * (m - lam k) := by ring
      have := le_of_mul_le_mul_left h4 hμ
      show lam k + α k * (Gf (lam k) - B) ≤ m
      linarith
  have hmono : Monotone lam := by
    apply monotone_nat_of_le_succ
    intro k
    obtain ⟨hk0, hkm⟩ := inv k
    rw [hstep k]
    rcases lt_or_eq_of_le hkm with hlt | heq
    · have := below (lam k) hk0 hlt
      exact le_max_of_le_right (by nlinarith [hα k])
    · rcases lt_or_eq_of_le hm0 with hmpos | hmz
      · have := atm hmpos
        apply le_max_of_le_right
        show lam k ≤ lam k + α k * (Gf (lam k) - B)
        rw [heq, this, sub_self, mul_zero, add_zero]
      · rw [heq, ← hmz]; exact le_max_left _ _
  refine ⟨hmono, fun k => (inv k).2, ?_⟩
  have hbdd : BddAbove (Set.range lam) := ⟨m, by rintro _ ⟨k, rfl⟩; exact (inv k).2⟩
  have hT := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ k, lam k with hL
  have hLm : L ≤ m := ciSup_le fun k => (inv k).2
  have hL0 : 0 ≤ L := (inv 0).1.trans (le_ciSup hbdd 0)
  have hGL : Gf L ≤ B := by
    by_contra hc; push Not at hc
    set η := Gf L - B
    have hη : 0 < η := by simp only [η]; linarith
    have hgrow : ∀ n, lam n ≥ (∑ k ∈ Finset.range n, α k) * η := by
      intro n
      induction n with
      | zero => rw [h0]; simp
      | succ k ih =>
        have hkL : lam k ≤ L := le_ciSup hbdd k
        have hG := anti (lam k) L (inv k).1 hkL
        have : lam (k + 1) ≥ lam k + α k * η := by
          rw [hstep k]
          apply le_max_of_le_right
          have : α k * η ≤ α k * (Gf (lam k) - B) :=
            mul_le_mul_of_nonneg_left (by simp only [η]; linarith) (hα k).le
          linarith
        rw [Finset.sum_range_succ]
        nlinarith
    have hT2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hα k).le)).mp hdiv
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hT2 (m / η + 1)).exists
    have h1 := hgrow n
    have h2 : m < (∑ k ∈ Finset.range n, α k) * η := by
      have : m / η < ∑ k ∈ Finset.range n, α k := by linarith
      rwa [div_lt_iff₀ hη] at this
    linarith [(inv n).2]
  have hmL : m ≤ L := hmleast ⟨hL0, fun y hy => (uniq L hL0 y hy).trans_le hGL⟩
  rwa [le_antisymm hLm hmL] at hT
