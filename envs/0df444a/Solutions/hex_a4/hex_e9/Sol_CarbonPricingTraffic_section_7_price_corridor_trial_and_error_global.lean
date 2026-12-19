-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_trial_and_error_global
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:37:18.118509+00:00
-- url     : https://prove2.me/submissions/405f02cd-b35d-4513-9769-3f275386fcc0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (Λ : ℝ) (hΛ : lo ≤ Λ ∧ Λ ≤ hi) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) ∧
      min hi (max lo m) ≤ L ∧ L ≤ min hi (max lo Mx) ∧ lo ≤ L ∧ L ≤ hi ∧
      (lo < L → B ≤ N.G1 g (xs L)) ∧ (L < hi → N.G1 g (xs L) ≤ B) := by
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
  have hMx' : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx :=
    ⟨hub, hleast⟩
  have hmMx : m ≤ Mx := by
    rcases lt_or_eq_of_le hm0 with hpos | hz
    · exact hub (Or.inl ⟨hm0, xs m, hxs m hm0, (atm hpos).ge⟩)
    · rw [← hz]; exact hMx0
  -- one step never overshoots m and never decreases while below m
  have hv_le : ∀ t, 0 ≤ t → t ≤ m → t + α * (Gf t - B) ≤ m := by
    intro t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := le_abs_self (Gf t - Gf m)
      rw [abs_sub_comm] at this
      nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
    have h4 : μ * (α * (Gf t - B)) ≤ μ * (m - t) := by
      calc μ * (α * (Gf t - B)) ≤ α * (μ * (Gf t - Gf m)) := by
            have : 0 ≤ α * μ * (B - Gf m) := by
              apply mul_nonneg (mul_nonneg hα.le hμ.le); linarith
            nlinarith
        _ ≤ α * ((m - t) * K) := mul_le_mul_of_nonneg_left h3 hα.le
        _ = (m - t) * (α * K) := by ring
        _ ≤ (m - t) * μ := mul_le_mul_of_nonneg_left hαK (by linarith)
        _ = μ * (m - t) := by ring
    have := le_of_mul_le_mul_left h4 hμ
    linarith
  have hv_ge : 0 < m → ∀ t, 0 ≤ t → t ≤ m → t ≤ t + α * (Gf t - B) := by
    intro hmpos t ht0 htm
    rcases lt_or_eq_of_le htm with hlt | heq
    · have := below t ht0 hlt
      nlinarith
    · rw [heq, atm hmpos, sub_self, mul_zero, add_zero]
  -- below the threshold emissions are at least the budget
  have belowM : ∀ t, 0 ≤ t → t < Mx → B ≤ Gf t := by
    intro t ht htM
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}),
        t < s := by
      by_contra hne; push Not at hne
      have := hleast (fun s hs => hne s hs)
      linarith
    rcases hs with ⟨hs0, y, hy, hyB⟩ | hs
    · rw [uniq s hs0 y hy] at hyB
      exact hyB.trans (anti t s ht hts.le)
    · simp at hs; linarith
  -- one unclamped step from a price ≥ Mx stays ≥ Mx (when Mx > 0)
  have hstepM : 0 < Mx → ∀ t, Mx ≤ t → Mx ≤ t + α * (Gf t - B) := by
    intro hpos t ht
    have hGM := hGge hpos
    have h2 := lipU Mx t hMx0 ht
    have e1 : μ * (α * (Gf t - B)) ≥ α * (μ * (Gf t - Gf Mx)) := by
      have : 0 ≤ α * μ * (Gf Mx - B) := mul_nonneg (mul_nonneg hα.le hμ.le) (by linarith)
      nlinarith
    have e2 : α * (μ * (Gf t - Gf Mx)) ≥ -(α * ((t - Mx) * K)) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
    have e3 : α * ((t - Mx) * K) ≤ μ * (t - Mx) := by
      calc α * ((t - Mx) * K) = (t - Mx) * (α * K) := by ring
        _ ≤ (t - Mx) * μ := mul_le_mul_of_nonneg_left hαK (by linarith)
        _ = μ * (t - Mx) := by ring
    have : -(t - Mx) ≤ α * (Gf t - B) := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_left hc hμ
      linarith
    linarith
  have hclampmono : ∀ a b, a ≤ b → min hi (max lo a) ≤ min hi (max lo b) := fun a b hab =>
    min_le_min le_rfl (max_le_max le_rfl hab)
  have hclampid : ∀ a, lo ≤ a → a ≤ hi → min hi (max lo a) = a := fun a h1 h2 => by
    rw [max_eq_right h1, min_eq_right h2]
  have hbox : ∀ k, lo ≤ lam k ∧ lam k ≤ hi := by
    intro k
    cases k with
    | zero => rw [h0]; exact hΛ
    | succ k => rw [hstep k]; exact ⟨le_min hlohi (le_max_left _ _), min_le_left _ _⟩
  set lm := min hi (max lo m) with hlm
  set lM := min hi (max lo Mx) with hlM
  have hlmM : lm ≤ lM := hclampmono _ _ hmMx
  have hlolm : lo ≤ lm := le_min hlohi (le_max_left _ _)
  have hlMhi : lM ≤ hi := min_le_left _ _
  -- a constant sequence
  have hconstseq : ∀ c, (∀ k, lam k = c) → Filter.Tendsto lam Filter.atTop (nhds c) := by
    intro c hc
    have : lam = fun _ => c := funext hc
    rw [this]; exact tendsto_const_nhds
  rcases le_or_gt Λ lm with hΛm | hΛm
  · -- start at or below the clamped minimal price: increase to lm
    refine ⟨lm, ?_, le_rfl, hlmM, hlolm, hlmM.trans hlMhi, ?_, ?_⟩
    · rcases le_or_gt m lo with hmlo | hmlo
      · have hlmeq : lm = lo := by rw [hlm, max_eq_left hmlo, min_eq_right hlohi]
        apply hconstseq
        intro k
        induction k with
        | zero => rw [h0]; linarith [hΛ.1]
        | succ k ih =>
          rw [hstep k, ih, hlmeq]
          have hG : Gf lo ≤ B := (anti m lo hm0 hmlo).trans hGm
          have : lo + α * (N.G1 g (xs lo) - B) ≤ lo := by
            have := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith : Gf lo - B ≤ 0)
            change lo + α * (Gf lo - B) ≤ lo; linarith
          rw [max_eq_left this, min_eq_right hlohi]
      have hmpos : 0 < m := lt_of_le_of_lt hlo hmlo
      have hlcm : lm ≤ m := (min_le_right _ _).trans (max_le hmlo.le le_rfl)
      have inv : ∀ k, lo ≤ lam k ∧ lam k ≤ lm := by
        intro k
        induction k with
        | zero => rw [h0]; exact ⟨hΛ.1, hΛm⟩
        | succ k ih =>
          obtain ⟨h1, h2⟩ := ih
          rw [hstep k]
          refine ⟨le_min hlohi (le_max_left _ _), ?_⟩
          exact hclampmono _ _ (hv_le (lam k) (hlo.trans h1) (h2.trans hlcm))
      have hmono : Monotone lam := by
        apply monotone_nat_of_le_succ
        intro k
        obtain ⟨h1, h2⟩ := inv k
        rw [hstep k]
        have := hv_ge hmpos (lam k) (hlo.trans h1) (h2.trans hlcm)
        calc lam k = min hi (max lo (lam k)) := (hclampid _ h1 (h2.trans (min_le_left _ _))).symm
          _ ≤ _ := hclampmono _ _ this
      have hbdd : BddAbove (Set.range lam) := ⟨lm, by rintro _ ⟨k, rfl⟩; exact (inv k).2⟩
      have hT := tendsto_atTop_ciSup hmono hbdd
      set L := ⨆ k, lam k with hL
      have hLlc : L ≤ lm := ciSup_le fun k => (inv k).2
      have hloL : lo ≤ L := (inv 0).1.trans (le_ciSup hbdd 0)
      have hlcL : lm ≤ L := by
        by_contra hc; push Not at hc
        have hLm : L < m := lt_of_lt_of_le hc hlcm
        have hL0 : 0 ≤ L := hlo.trans hloL
        set η := Gf L - B
        have hη : 0 < η := by simp only [η]; linarith [below L hL0 hLm]
        have hgrow : ∀ k : ℕ, lam k ≥ lo + k * (α * η) := by
          intro k
          induction k with
          | zero => simp; exact (inv 0).1
          | succ k ih =>
            have hkL : lam k ≤ L := le_ciSup hbdd k
            have hk1L : lam (k + 1) ≤ L := le_ciSup hbdd (k + 1)
            have hG := anti (lam k) L (hlo.trans (inv k).1) hkL
            have hv : lam k + α * η ≤ lam k + α * (Gf (lam k) - B) := by
              have : α * η ≤ α * (Gf (lam k) - B) :=
                mul_le_mul_of_nonneg_left (by simp only [η]; linarith) hα.le
              linarith
            have h3 : min hi (lam k + α * η) ≤ lam (k + 1) := by
              rw [hstep k]
              exact min_le_min le_rfl (le_trans hv (le_max_right _ _))
            have hLhi : L < hi := lt_of_lt_of_le hc (min_le_left _ _)
            have h4 : lam k + α * η ≤ lam (k + 1) := by
              rcases le_total hi (lam k + α * η) with h | h
              · rw [min_eq_left h] at h3; linarith
              · rwa [min_eq_right h] at h3
            push_cast
            linarith
        obtain ⟨n, hn⟩ := exists_nat_gt ((L - lo) / (α * η))
        have hpos : 0 < α * η := mul_pos hα hη
        have h1 := hgrow n
        have h2 : L - lo < n * (α * η) := by rw [div_lt_iff₀ hpos] at hn; linarith
        linarith [le_ciSup hbdd n]
      rwa [le_antisymm hLlc hlcL] at hT
    · intro hlo_lm
      have hlm_m : lm ≤ m := by
        by_contra hc; push Not at hc
        have : lm ≤ max lo m := min_le_right _ _
        rcases le_total lo m with h | h
        · rw [max_eq_right h] at this; linarith
        · rw [max_eq_left h] at this; linarith
      have hlm0 : 0 ≤ lm := hlo.trans hlolm
      rcases lt_or_eq_of_le hlm_m with h | h
      · exact (below lm hlm0 h).le
      · rw [h]; exact (atm (lt_of_le_of_lt hlo (h ▸ hlo_lm))).ge
    · intro hlmhi
      have hlm_eq : lm = max lo m := by
        rcases le_total hi (max lo m) with h | h
        · rw [hlm, min_eq_left h] at hlmhi; exact absurd hlmhi (lt_irrefl _)
        · rw [hlm, min_eq_right h]
      have : m ≤ lm := hlm_eq ▸ le_max_right _ _
      exact (anti m lm hm0 this).trans hGm
  rcases le_or_gt lM Λ with hMΛ | hMΛ
  · -- start at or above the clamped threshold price: decrease to lM
    refine ⟨lM, ?_, hlmM, le_rfl, hlolm.trans hlmM, hlMhi, ?_, ?_⟩
    · rcases le_or_gt hi Mx with hhiM | hhiM
      · have hlceq : lM = hi := min_eq_left (hhiM.trans (le_max_right _ _))
        apply hconstseq
        intro k
        induction k with
        | zero => rw [h0]; linarith [hΛ.2]
        | succ k ih =>
          rw [hstep k, ih, hlceq]
          rcases lt_or_eq_of_le hMx0 with hpos | hz
          · have hG : B ≤ Gf hi := by
              rcases lt_or_eq_of_le hhiM with h | h
              · exact belowM hi (hlo.trans hlohi) h
              · rw [h]; exact hGge hpos
            have : hi ≤ hi + α * (N.G1 g (xs hi) - B) := by
              have := mul_nonneg hα.le (by linarith : 0 ≤ Gf hi - B)
              change hi ≤ hi + α * (Gf hi - B); linarith
            exact min_eq_left (this.trans (le_max_right _ _))
          · have hhi0 : hi = 0 := le_antisymm (hz ▸ hhiM) (hlo.trans hlohi)
            have hlo0 : lo = 0 := le_antisymm (hhi0 ▸ hlohi) hlo
            rw [hlo0, hhi0]
            exact min_eq_left (le_max_left _ _)
      have hlceq : lM = max lo Mx := min_eq_right (max_le hlohi hhiM.le)
      have hMlc : Mx ≤ lM := hlceq ▸ le_max_right _ _
      have hlolc : lo ≤ lM := hlceq ▸ le_max_left _ _
      have inv : ∀ k, lM ≤ lam k ∧ lam k ≤ hi := by
        intro k
        induction k with
        | zero => rw [h0]; exact ⟨hMΛ, hΛ.2⟩
        | succ k ih =>
          obtain ⟨h1, h2⟩ := ih
          rw [hstep k]
          refine ⟨le_min hlMhi ?_, min_le_left _ _⟩
          rw [hlceq]
          rcases lt_or_eq_of_le hMx0 with hpos | hz
          · exact max_le_max le_rfl (hstepM hpos _ (hMlc.trans h1))
          · rw [← hz, max_eq_left hlo]; exact le_max_left _ _
      have hGk : ∀ k, Gf (lam k) ≤ B := fun k =>
        (anti Mx (lam k) hMx0 (hMlc.trans (inv k).1)).trans hGle
      have hmono : Antitone lam := by
        apply antitone_nat_of_succ_le
        intro k
        rw [hstep k]
        refine (min_le_right _ _).trans (max_le (hlolc.trans (inv k).1) ?_)
        have := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith [hGk k] : Gf (lam k) - B ≤ 0)
        show lam k + α * (Gf (lam k) - B) ≤ lam k
        linarith
      have hbdd : BddBelow (Set.range lam) := ⟨lM, by rintro _ ⟨k, rfl⟩; exact (inv k).1⟩
      have hT := tendsto_atTop_ciInf hmono hbdd
      set L := ⨅ k, lam k with hL
      have hML : lM ≤ L := le_ciInf fun k => (inv k).1
      have hLM : L ≤ lM := by
        by_contra hc; push Not at hc
        have hLMx : Mx < L := lt_of_le_of_lt hMlc hc
        set η := B - Gf L
        have hη : 0 < η := by simp only [η]; linarith [above L hLMx]
        have hkL : ∀ k, L ≤ lam k := fun k => ciInf_le hbdd k
        have hdec : ∀ k, lam (k + 1) ≤ lam k - α * η := by
          intro k
          have hG := anti L (lam k) (hMx0.trans hLMx.le) (hkL k)
          have hu : lam k + α * (Gf (lam k) - B) ≤ lam k - α * η := by
            have : α * (Gf (lam k) - B) ≤ α * (-η) :=
              mul_le_mul_of_nonneg_left (by simp only [η]; linarith) hα.le
            linarith
          have heq := hstep k
          have hk1 := hkL (k + 1)
          have hmin := min_le_right hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))
          rw [← heq] at hmin
          rcases le_total (lam k + α * (Gf (lam k) - B)) lo with h | h
          · have : lam (k + 1) ≤ lo := hmin.trans (max_eq_left h).le
            linarith
          · have : lam (k + 1) ≤ lam k + α * (Gf (lam k) - B) := hmin.trans (max_eq_right h).le
            linarith
        have hlin : ∀ k : ℕ, lam k ≤ Λ - k * (α * η) := by
          intro k
          induction k with
          | zero => rw [h0]; simp
          | succ k ih => have := hdec k; push_cast; linarith
        have hpos : 0 < α * η := mul_pos hα hη
        obtain ⟨n, hn⟩ := exists_nat_gt ((Λ - L) / (α * η))
        have h2 : Λ - L < n * (α * η) := by rw [div_lt_iff₀ hpos] at hn; linarith
        have := hlin n
        have := hkL n
        linarith
      rwa [le_antisymm hLM hML] at hT
    · intro hlo_lM
      rcases le_or_gt hi Mx with hhiM | hhiM
      · have hlceq : lM = hi := min_eq_left (hhiM.trans (le_max_right _ _))
        rw [hlceq] at hlo_lM ⊢
        rcases lt_or_eq_of_le hhiM with h | h
        · exact belowM hi (hlo.trans hlohi) h
        · rw [h]; exact hGge (by linarith)
      · have hlceq : lM = max lo Mx := min_eq_right (max_le hlohi hhiM.le)
        have hMeq : lM = Mx := by
          rcases le_total lo Mx with h | h
          · rw [hlceq, max_eq_right h]
          · rw [hlceq, max_eq_left h] at hlo_lM; exact absurd hlo_lM (lt_irrefl _)
        rw [hMeq]; exact hGge (by linarith)
    · intro hlMhi
      have hlceq : lM = max lo Mx := by
        rcases le_total hi (max lo Mx) with h | h
        · rw [hlM, min_eq_left h] at hlMhi; exact absurd hlMhi (lt_irrefl _)
        · rw [hlM, min_eq_right h]
      have : Mx ≤ lM := hlceq ▸ le_max_right _ _
      exact (anti Mx lM hMx0 this).trans hGle
  -- start strictly between: the start is already an equilibrium price
  have hlmeq : lm = max lo m := by
    rcases le_total hi (max lo m) with h | h
    · rw [hlm, min_eq_left h] at hΛm; linarith [hΛ.2]
    · rw [hlm, min_eq_right h]
  have hmΛ : m < Λ := lt_of_le_of_lt (le_max_right _ _) (hlmeq ▸ hΛm)
  have hloΛ : lo < Λ := lt_of_le_of_lt (le_max_left _ _) (hlmeq ▸ hΛm)
  have hΛMx : Λ < Mx := by
    have : Λ < max lo Mx := lt_of_lt_of_le hMΛ (min_le_right _ _)
    rcases le_total lo Mx with h | h
    · rwa [max_eq_right h] at this
    · rw [max_eq_left h] at this; linarith
  have hΛ0 : 0 ≤ Λ := hlo.trans hΛ.1
  have hGΛ : Gf Λ = B := le_antisymm ((anti m Λ hm0 hmΛ.le).trans hGm) (belowM Λ hΛ0 hΛMx)
  have hconst : ∀ k, lam k = Λ := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hstep k, ih]
      have : Λ + α * (N.G1 g (xs Λ) - B) = Λ := by
        change Λ + α * (Gf Λ - B) = Λ; rw [hGΛ]; ring
      rw [this]; exact hclampid Λ hΛ.1 hΛ.2
  refine ⟨Λ, hconstseq Λ hconst, hΛm.le, hMΛ.le, hΛ.1, hΛ.2, fun _ => ?_, fun _ => ?_⟩
  · exact hGΛ.ge
  · exact hGΛ.le
