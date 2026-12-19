-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_from_above_variable_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:52.644138+00:00
-- url     : https://prove2.me/submissions/1b24c6d7-c934-4880-b7c7-4c9054b22563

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
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (Λ : ℝ) (hΛ : Mx ≤ Λ) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α k * (N.G1 g (xs (lam k)) - B))) :
    Antitone lam ∧ (∀ k, Mx ≤ lam k) ∧ Filter.Tendsto lam Filter.atTop (nhds Mx) := by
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
  -- one-sided Lipschitz forms
  have lipU : ∀ s t, 0 ≤ s → s ≤ t → μ * (Gf s - Gf t) ≤ (t - s) * K := by
    intro s t hs hst
    have h := lip s t hs (hs.trans hst)
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at h
    have := le_abs_self (Gf s - Gf t)
    rw [abs_sub_comm] at this
    nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
  obtain ⟨hub, hleast⟩ := hMx
  have hMx0 : 0 ≤ Mx := hub (Or.inr rfl)
  have above : ∀ t, Mx < t → Gf t < B := by
    intro t ht
    by_contra hc; push Not at hc
    have : t ≤ Mx := hub (Or.inl ⟨by linarith, xs t, hxs t (by linarith), hc⟩)
    linarith
  have hGle : Gf Mx ≤ B := by
    by_contra hc; push Not at hc
    set r := μ * (Gf Mx - B) / (K + 1)
    have hr : 0 < r := div_pos (mul_pos hμ (by linarith)) (by linarith)
    have h1 := above (Mx + r) (by linarith)
    have h2 := lipU Mx (Mx + r) hMx0 (by linarith)
    have h5 : r * K < μ * (Gf Mx - B) := by
      have : r * (K + 1) = μ * (Gf Mx - B) := by simp only [r]; field_simp
      nlinarith [mul_pos hμ (by linarith : (0:ℝ) < Gf Mx - B)]
    have : μ * (Gf Mx - Gf (Mx + r)) < μ * (Gf Mx - B) := by
      have : Mx + r - Mx = r := by ring
      rw [this] at h2; linarith
    have := lt_of_mul_lt_mul_left this hμ.le
    linarith
  have hGge : 0 < Mx → B ≤ Gf Mx := by
    intro hpos
    by_contra hc; push Not at hc
    set r := min (μ * (B - Gf Mx) / (K + 1)) Mx
    have hr0 : 0 < μ * (B - Gf Mx) / (K + 1) := div_pos (mul_pos hμ (by linarith)) (by linarith)
    have hr : 0 < r := lt_min hr0 hpos
    -- some element of the set exceeds Mx - r
    obtain ⟨s, hs, hsr⟩ : ∃ s ∈ ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}),
        Mx - r < s := by
      by_contra hne; push Not at hne
      have := hleast (fun s hs => hne s hs)
      linarith
    have hrM : r ≤ Mx := min_le_right _ _
    have hs0 : 0 < s := by linarith
    rcases hs with ⟨_, y, hy, hyB⟩ | hs
    · have hsM : s ≤ Mx := hub (Or.inl ⟨hs0.le, y, hy, hyB⟩)
      rw [uniq s hs0.le y hy] at hyB
      have h2 := lipU s Mx hs0.le hsM
      have h3 : (Mx - s) * K ≤ r * K := mul_le_mul_of_nonneg_right (by linarith) hK
      have h4 : r * K ≤ μ * (B - Gf Mx) / (K + 1) * K :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hK
      have h5 : μ * (B - Gf Mx) / (K + 1) * K < μ * (B - Gf Mx) := by
        have hp : 0 < μ * (B - Gf Mx) := mul_pos hμ (by linarith)
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      have : μ * (Gf s - Gf Mx) < μ * (B - Gf Mx) := by linarith
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    · simp at hs; linarith
  -- invariant: Mx ≤ lam k
  have inv : ∀ k, Mx ≤ lam k := by
    intro k
    induction k with
    | zero => rw [h0]; exact hΛ
    | succ k ih =>
      rw [hstep k]
      rcases lt_or_eq_of_le hMx0 with hpos | hz
      · apply le_max_of_le_right
        have hGM := hGge hpos
        have h2 := lipU Mx (lam k) hMx0 ih
        have h4 : μ * (α k * (Gf (lam k) - B)) ≥ -(μ * (lam k - Mx)) := by
          have e1 : μ * (α k * (Gf (lam k) - B)) ≥ α k * (μ * (Gf (lam k) - Gf Mx)) := by
            have : 0 ≤ α k * μ * (Gf Mx - B) := mul_nonneg (mul_nonneg (hα k).le hμ.le) (by linarith)
            nlinarith
          have e2 : α k * (μ * (Gf (lam k) - Gf Mx)) ≥ -(α k * ((lam k - Mx) * K)) := by
            nlinarith [mul_le_mul_of_nonneg_left h2 (hα k).le]
          have e3 : α k * ((lam k - Mx) * K) ≤ μ * (lam k - Mx) := by
            calc α k * ((lam k - Mx) * K) = (lam k - Mx) * (α k * K) := by ring
              _ ≤ (lam k - Mx) * μ := mul_le_mul_of_nonneg_left (hαK k) (by linarith)
              _ = μ * (lam k - Mx) := by ring
          linarith
        have : -(lam k - Mx) ≤ α k * (Gf (lam k) - B) := by
          by_contra hc; push Not at hc
          have := mul_lt_mul_of_pos_left hc hμ
          linarith
        show Mx ≤ lam k + α k * (Gf (lam k) - B)
        linarith
      · rw [← hz]; exact le_max_left _ _
  have hGk : ∀ k, Gf (lam k) ≤ B := fun k => (anti Mx (lam k) hMx0 (inv k)).trans hGle
  have hmono : Antitone lam := by
    apply antitone_nat_of_succ_le
    intro k
    rw [hstep k]
    apply max_le (hMx0.trans (inv k))
    have := mul_nonpos_of_nonneg_of_nonpos (hα k).le (by linarith [hGk k] : Gf (lam k) - B ≤ 0)
    show lam k + α k * (Gf (lam k) - B) ≤ lam k
    linarith
  refine ⟨hmono, inv, ?_⟩
  have hbdd : BddBelow (Set.range lam) := ⟨Mx, by rintro _ ⟨k, rfl⟩; exact inv k⟩
  have hT := tendsto_atTop_ciInf hmono hbdd
  set L := ⨅ k, lam k with hL
  have hML : Mx ≤ L := le_ciInf inv
  have hLM : L ≤ Mx := by
    by_contra hc; push Not at hc
    set η := B - Gf L
    have hη : 0 < η := by simp only [η]; linarith [above L hc]
    have hkL : ∀ k, L ≤ lam k := fun k => ciInf_le hbdd k
    have hdec : ∀ k, lam (k + 1) ≤ lam k - α k * η := by
      intro k
      have hG := anti L (lam k) (hMx0.trans hML) (hkL k)
      have hu : lam k + α k * (Gf (lam k) - B) ≤ lam k - α k * η := by
        have : α k * (Gf (lam k) - B) ≤ α k * (-η) :=
          mul_le_mul_of_nonneg_left (by simp only [η]; linarith) (hα k).le
        linarith
      have hpos : 0 < lam (k + 1) := lt_of_lt_of_le (by linarith) (hkL (k + 1))
      have heq := hstep k
      rcases le_total (lam k + α k * (Gf (lam k) - B)) 0 with h | h
      · rw [max_eq_left h] at heq; linarith
      · rw [max_eq_right h] at heq; linarith
    have hlin : ∀ n : ℕ, lam n ≤ Λ - (∑ k ∈ Finset.range n, α k) * η := by
      intro n
      induction n with
      | zero => rw [h0]; simp
      | succ n ih => have := hdec n; rw [Finset.sum_range_succ]; linarith
    have hT2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hα k).le)).mp hdiv
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hT2 ((Λ - L) / η + 1)).exists
    have h2 : Λ - L < (∑ k ∈ Finset.range n, α k) * η := by
      have : (Λ - L) / η < ∑ k ∈ Finset.range n, α k := by linarith
      rwa [div_lt_iff₀ hη] at this
    have := hlin n
    have := hkL n
    linarith
  rwa [le_antisymm hLM hML] at hT
