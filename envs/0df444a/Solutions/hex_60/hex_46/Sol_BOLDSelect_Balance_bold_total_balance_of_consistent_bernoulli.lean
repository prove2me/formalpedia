-- Prove2me | solution 1 for BOLDSelect.Balance.bold_total_balance_of_consistent_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:55:58.558173+00:00
-- url     : https://prove2.me/submissions/69e1aece-8461-4f69-a2ec-bd223ab3d01e

import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
import Theorems.hex_92.hex_11.Thm_BOLDSelect_Balance_bold_balance_crosses_one_of_consistent
import Theorems.hex_c6.hex_de.Thm_BOLDSelect_Balance_bold_same_order_of_consistent_bernoulli
import Theorems.hex_6f.hex_1d.Thm_BOLDSelect_Balance_balanceTerm_mono_counts_bernoulli
import Theorems.hex_ac.hex_b8.Thm_BOLDSelect_Balance_balanceTerm_uniform_continuity_bernoulli

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma lam_step (A B A' B' : ℕ) (hA : A ≤ A') (hA' : A' ≤ A + 1) (hB : B ≤ B') (hB' : B' ≤ B + 1)
    (hsum : A' + B' ≤ A + B + 1) (hpos : 0 < A + B) :
    |(B' : ℝ) / (A' + B') - B / (A + B)| ≤ 1 / (A + B) := by
  have hS : (0 : ℝ) < A + B := by exact_mod_cast hpos
  have hS' : (0 : ℝ) < A' + B' := by
    have : (A : ℝ) + B ≤ A' + B' := by
      have : A + B ≤ A' + B' := by omega
      exact_mod_cast this
    linarith
  have rA : (A : ℝ) ≤ A' := by exact_mod_cast hA
  have rA' : (A' : ℝ) ≤ A + 1 := by exact_mod_cast hA'
  have rB : (B : ℝ) ≤ B' := by exact_mod_cast hB
  have rB' : (B' : ℝ) ≤ B + 1 := by exact_mod_cast hB'
  have rsum : (A' : ℝ) + B' ≤ A + B + 1 := by exact_mod_cast hsum
  have a0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have key : |(B' : ℝ) * (A + B) - (A' + B') * B| ≤ A' + B' := by
    rw [abs_le]; constructor
    · nlinarith [mul_le_mul_of_nonneg_right rA' b0, mul_le_mul_of_nonneg_right rB a0]
    · nlinarith [mul_le_mul_of_nonneg_right rB' a0, mul_le_mul_of_nonneg_right rA b0]
  rw [div_sub_div _ _ hS'.ne' hS.ne', abs_div, abs_of_pos (mul_pos hS' hS),
    div_le_div_iff₀ (mul_pos hS' hS) hS]
  nlinarith

lemma sampleCount_succ' {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma sampleCount_const_of {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t s : ℕ) (hts : t ≤ s)
    (h : ∀ m, t ≤ m → m < s → xs m ≠ z) : sampleCount xs s z = sampleCount xs t z := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [sampleCount_succ', if_neg (h s hs (Nat.lt_succ_self s)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (h2.trans (Nat.lt_succ_self s)))

lemma sampleCount_mono'' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) atTop
      (𝓝 1) := by
  classical
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hord := bold_same_order_of_consistent_bernoulli hM Fam hFam μ hμ hμpos w hLLN
    θ0 xs hxs hcons
  have harg := argmaxSet_eventually_singleton θ μ hlim xstar hxstar
  have hcross := bold_balance_crosses_one_of_consistent hM Fam μ xstar hxstar w hLLN θ0 xs hxs hcons
  -- sample sizes of the same order, in real form
  have hK : ∀ x x', ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n x' := by
    intro x x'
    obtain ⟨B, hB1, hB2⟩ := exists_between (hord x x')
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hcons x').eventually_gt_atTop 0] with n hn hp
    have h0 : (N n x' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose K hK0 hKe using hK
  set B := 1 + ∑ y, (K y xstar + K xstar y) with hBdef
  have hKB : ∀ y, K y xstar ≤ B ∧ K xstar y ≤ B := by
    intro y
    have hs : K y xstar + K xstar y ≤ ∑ y, (K y xstar + K xstar y) :=
      Finset.single_le_sum (f := fun y => K y xstar + K xstar y)
        (fun z _ => add_nonneg (hK0 z xstar) (hK0 xstar z)) (Finset.mem_univ y)
    constructor <;> linarith [hK0 y xstar, hK0 xstar y]
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg (fun z (_ : z ∈ Finset.univ) => add_nonneg (hK0 z xstar) (hK0 xstar z))
    linarith
  set l0 := 1 / (1 + B)
  set l1 := B / (1 + B)
  have hl0 : 0 < l0 := by positivity
  have hl1 : l1 < 1 := by rw [div_lt_one (by positivity)]; linarith
  set lam : (Fin M → ℕ) → Fin M → ℝ := fun N' y => (N' y : ℝ) / (N' xstar + N' y) with hlamdef
  have hlamI : ∀ᶠ n in atTop, ∀ y, lam (N n) y ∈ Icc l0 l1 := by
    rw [eventually_all]; intro y
    filter_upwards [hKe y xstar, hKe xstar y, (hcons xstar).eventually_gt_atTop 0] with n h1 h2 h3
    have hA : (0 : ℝ) < N n xstar := by exact_mod_cast h3
    have hB0 : (0 : ℝ) ≤ N n y := Nat.cast_nonneg _
    have e1 : (N n y : ℝ) ≤ B * N n xstar :=
      h1.trans (mul_le_mul_of_nonneg_right (hKB y).1 hA.le)
    have e2 : (N n xstar : ℝ) ≤ B * N n y :=
      h2.trans (mul_le_mul_of_nonneg_right (hKB y).2 hB0)
    have hS' : (0 : ℝ) < N n xstar + N n y := by linarith
    constructor
    · show 1 / (1 + B) ≤ (N n y : ℝ) / (N n xstar + N n y)
      rw [div_le_div_iff₀ (by positivity) hS']; nlinarith
    · show (N n y : ℝ) / (N n xstar + N n y) ≤ B / (1 + B)
      rw [div_le_div_iff₀ hS' (by positivity)]; nlinarith
  -- uniform continuity data
  have hUC : ∀ y, ∃ r > 0, r ≤ min (μ y / 2) ((1 - μ xstar) / 2) ∧ (y ≠ xstar → ∀ ε > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ xstar ∈ Icc (μ xstar - r) (μ xstar + r) → θ y ∈ Icc (μ y - r) (μ y + r) →
      θ' xstar ∈ Icc (μ xstar - r) (μ xstar + r) → θ' y ∈ Icc (μ y - r) (μ y + r) →
      (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' xstar + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N xstar + N y) - (N' y : ℝ) / (N' xstar + N' y)| < η →
      |θ xstar - θ' xstar| < η → |θ y - θ' y| < η →
      rateE Fam xstar (root Fam N θ xstar y) (θ xstar) / rateE Fam y (root Fam N θ xstar y) (θ y) ≤
        rateE Fam xstar (root Fam N' θ' xstar y) (θ' xstar) /
          rateE Fam y (root Fam N' θ' xstar y) (θ' y) + ENNReal.ofReal ε) := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨min (μ y / 2) ((1 - μ xstar) / 2), lt_min (by linarith [(hμpos y).1])
        (by linarith [(hμpos xstar).2]), le_rfl, fun h => absurd hy h⟩
    obtain ⟨r, hr, h⟩ := balanceTerm_uniform_continuity_bernoulli Fam hFam xstar y (μ xstar) (μ y)
      (hμpos y).1 (hxstar y hy) (hμpos xstar).2 l0 l1 hl0 hl1
    have hsub : ∀ (c v : ℝ), v ∈ Icc (c - min r (min (μ y / 2) ((1 - μ xstar) / 2))) (c + min r (min (μ y / 2) ((1 - μ xstar) / 2))) →
        v ∈ Icc (c - r) (c + r) := by
      intro c v hv
      have := min_le_left r (min (μ y / 2) ((1 - μ xstar) / 2))
      exact ⟨by linarith [hv.1, this], by linarith [hv.2, this]⟩
    refine ⟨min r (min (μ y / 2) ((1 - μ xstar) / 2)), lt_min hr (lt_min (by linarith [(hμpos y).1])
      (by linarith [(hμpos xstar).2])), min_le_right _ _, fun _ ε hε => ?_⟩
    obtain ⟨η, hη, hh⟩ := h ε hε
    exact ⟨η, hη, fun N N' θ θ' h1 h2 h3 h4 => hh N N' θ θ' (hsub _ _ h1) (hsub _ _ h2)
      (hsub _ _ h3) (hsub _ _ h4)⟩
  choose r hr hU' using hUC
  have hrle : ∀ y, r y ≤ μ y / 2 := fun y => le_trans (hU' y).1 (min_le_left _ _)
  have hrle' : ∀ y, r y ≤ (1 - μ xstar) / 2 := fun y => le_trans (hU' y).1 (min_le_right _ _)
  have hU := fun y (hy : y ≠ xstar) => (hU' y).2 hy
  -- the good event
  have hgood : ∀ η : Fin M → ℝ, (∀ y, 0 < η y) → ∀ᶠ n in atTop,
      (∀ y, y ≠ xstar → θ n xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) ∧
        θ n y ∈ Icc (μ y - r y) (μ y + r y) ∧ |θ n xstar - μ xstar| < η y / 2 ∧
        |θ n y - μ y| < η y / 2 ∧ θ n y < θ n xstar ∧
        |lam (N (n + 1)) y - lam (N n) y| < η y) ∧
      (∀ y, lam (N n) y ∈ Icc l0 l1) ∧ argmaxSet (θ n) = {xstar} ∧ 0 < N n xstar := by
    intro η hη
    refine Eventually.and ?_ (hlamI.and (harg.and ((hcons xstar).eventually_gt_atTop 0)))
    rw [eventually_all]; intro y
    by_cases hy : y = xstar
    · exact Eventually.of_forall fun _ h => absurd hy h
    have e1 : ∀ᶠ n in atTop, θ n xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) :=
      hlim xstar (Icc_mem_nhds (by linarith [hr y]) (by linarith [hr y]))
    have e2 : ∀ᶠ n in atTop, θ n y ∈ Icc (μ y - r y) (μ y + r y) :=
      hlim y (Icc_mem_nhds (by linarith [hr y]) (by linarith [hr y]))
    have e3 : ∀ᶠ n in atTop, |θ n xstar - μ xstar| < η y / 2 := by
      filter_upwards [(Metric.tendsto_nhds.1 (hlim xstar)) (η y / 2) (by linarith [hη y])] with n hn
      rwa [Real.dist_eq] at hn
    have e4 : ∀ᶠ n in atTop, |θ n y - μ y| < η y / 2 := by
      filter_upwards [(Metric.tendsto_nhds.1 (hlim y)) (η y / 2) (by linarith [hη y])] with n hn
      rwa [Real.dist_eq] at hn
    have hmid1 : μ y < (μ y + μ xstar) / 2 := by linarith [hxstar y hy]
    have hmid2 : (μ y + μ xstar) / 2 < μ xstar := by linarith [hxstar y hy]
    have e5 : ∀ᶠ n in atTop, θ n y < θ n xstar := by
      filter_upwards [(hlim y).eventually (gt_mem_nhds hmid1),
        (hlim xstar).eventually (lt_mem_nhds hmid2)] with n h1 h2
      linarith
    have e6 : ∀ᶠ n in atTop, |lam (N (n + 1)) y - lam (N n) y| < η y := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / η y)
      filter_upwards [(hcons xstar).eventually_gt_atTop k] with n hn
      have hs1 := sampleCount_succ' xs n xstar
      have hs2 := sampleCount_succ' xs n y
      have hst := lam_step (N n xstar) (N n y) (N (n + 1) xstar) (N (n + 1) y)
        (by simp only [N]; rw [hs1]; omega) (by simp only [N]; rw [hs1]; split_ifs <;> omega)
        (by simp only [N]; rw [hs2]; omega) (by simp only [N]; rw [hs2]; split_ifs <;> omega)
        (by
          simp only [N]; rw [hs1, hs2]
          split_ifs with h1 h2 <;> first | omega | exact absurd (h1.symm.trans h2) (Ne.symm hy))
        (by simp only [N] at hn ⊢; omega)
      have hA : (k : ℝ) < N n xstar := by exact_mod_cast hn
      have hA0 : (0 : ℝ) < N n xstar := lt_of_le_of_lt (by positivity) hA
      have h1 : 1 / ((N n xstar : ℝ) + N n y) ≤ 1 / (N n xstar : ℝ) :=
        one_div_le_one_div_of_le hA0 (by linarith [(Nat.cast_nonneg (N n y) : (0 : ℝ) ≤ _)])
      have h2 : 1 / (N n xstar : ℝ) < η y := by
        rw [one_div_lt hA0 (hη y)]; linarith
      exact lt_of_le_of_lt hst (h1.trans_lt h2)
    filter_upwards [e1, e2, e3, e4, e5, e6] with n h1 h2 h3 h4 h5 h6 _
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- notation for the terms
  set Tm : Fin M → (Fin M → ℕ) → (Fin M → ℝ) → ℝ≥0∞ := fun y N' θ' =>
    rateE Fam xstar (root Fam N' θ' xstar y) (θ' xstar) / rateE Fam y (root Fam N' θ' xstar y) (θ' y)
    with hTmdef
  have hsum : ∀ N' θ', balanceSum Fam N' θ' xstar = ∑ y ∈ Finset.univ.erase xstar, Tm y N' θ' :=
    fun _ _ => rfl
  -- monotonicity in the counts, along the run
  have hmono : ∀ (t : ℕ) (N1 N2 : Fin M → ℕ) (y : Fin M), y ≠ xstar → 0 < θ t y →
      θ t y < θ t xstar → θ t xstar < 1 → N1 xstar ≤ N2 xstar → N2 y ≤ N1 y → 0 < N2 xstar →
      Tm y N2 (θ t) ≤ Tm y N1 (θ t) := by
    intro t N1 N2 y _ hpos hlt hlt1 h1 h2 h3
    exact balanceTerm_mono_counts_bernoulli Fam hFam N1 N2 (θ t) xstar y hpos hlt hlt1 h1 h2 h3
  -- the error budget
  have hbudget : ∀ δ > 0, ((Finset.univ.erase xstar).card : ℝ≥0∞) *
      (2 * ENNReal.ofReal (δ / (2 * M))) ≤ ENNReal.ofReal δ := by
    intro δ hδ
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : ((Finset.univ.erase xstar).card : ℝ) ≤ M := by
      have := Finset.card_le_univ (Finset.univ.erase xstar)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc ((Finset.univ.erase xstar).card : ℝ) * (2 * (δ / (2 * M))) ≤ M * (2 * (δ / (2 * M))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = δ := by field_simp
  have habs : ∀ (p q c : ℝ) (e : ℝ), |p - c| < e / 2 → |q - c| < e / 2 → |p - q| < e := by
    intro p q c e h1 h2
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  -- upper bound
  have hup : ∀ δ > 0, ∀ᶠ n in atTop, balanceSum Fam (N n) (θ n) xstar ≤ 1 + ENNReal.ofReal δ := by
    intro δ hδ
    set ε := δ / (2 * M)
    have hε : 0 < ε := by
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      positivity
    have hη : ∀ y, ∃ η > 0, y ≠ xstar → ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
        θ xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) → θ y ∈ Icc (μ y - r y) (μ y + r y) →
        θ' xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) → θ' y ∈ Icc (μ y - r y) (μ y + r y) →
        (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' xstar + N' y) ∈ Icc l0 l1 →
        |(N y : ℝ) / (N xstar + N y) - (N' y : ℝ) / (N' xstar + N' y)| < η →
        |θ xstar - θ' xstar| < η → |θ y - θ' y| < η → Tm y N θ ≤ Tm y N' θ' + ENNReal.ofReal ε := by
      intro y
      by_cases hy : y = xstar
      · exact ⟨1, one_pos, fun h => absurd hy h⟩
      obtain ⟨η, hη, h⟩ := hU y hy ε hε
      exact ⟨η, hη, fun _ => h⟩
    choose η hη0 hηU using hη
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hgood η hη0)
    obtain ⟨t0, ht0, -, ht0'⟩ := Filter.frequently_atTop.1 hcross.2 n0
    filter_upwards [eventually_ge_atTop t0] with s hs
    set P : ℕ → Prop := fun m => ¬ 1 < balanceSum Fam (N m) (θ m) xstar
    set t := Nat.findGreatest P s
    have htle : t ≤ s := Nat.findGreatest_le s
    have ht0t : t0 ≤ t := Nat.le_findGreatest hs ht0'
    have hPt : P t := Nat.findGreatest_spec hs ht0'
    have hΔt : balanceSum Fam (N t) (θ t) xstar ≤ 1 := not_lt.1 hPt
    rcases htle.lt_or_eq with hlt | heq
    swap
    · rw [← heq]; exact hΔt.trans le_self_add
    have hsamp : ∀ m, t + 1 ≤ m → m < s → xs m = xstar := by
      intro m h1 h2
      have hm : 1 < balanceSum Fam (N m) (θ m) xstar := by
        by_contra hc
        exact Nat.findGreatest_is_greatest (P := P) (by omega) h2.le hc
      exact ((hxs m).2 xstar (hn0 m (by omega)).2.2.1).1 hm
    have hcy : ∀ y, y ≠ xstar → N s y = N (t + 1) y := fun y hy =>
      sampleCount_const_of xs y (t + 1) s (by omega)
        (fun m h1 h2 => by rw [hsamp m h1 h2]; exact Ne.symm hy)
    have hcx : N (t + 1) xstar ≤ N s xstar := sampleCount_mono'' xs xstar (by omega)
    have Gs := hn0 s (by omega)
    have Gt := hn0 t (by omega)
    have Gt1 := hn0 (t + 1) (by omega)
    have hterm : ∀ y ∈ Finset.univ.erase xstar,
        Tm y (N s) (θ s) ≤ Tm y (N t) (θ t) + 2 * ENNReal.ofReal ε := by
      intro y hyY
      have hy := Finset.ne_of_mem_erase hyY
      obtain ⟨s1, s2, s3, s4, -, -⟩ := Gs.1 y hy
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Gt.1 y hy
      have e1 := hηU y hy (N s) (N s) (θ s) (θ t) s1 s2 t1 t2 (Gs.2.1 y) (Gs.2.1 y)
        (by rw [sub_self, abs_zero]; exact hη0 y) (habs _ _ _ _ s3 t3) (habs _ _ _ _ s4 t4)
      have tpos : 0 < θ t y := by linarith [t2.1, hrle y, (hμpos y).1]
      have tlt1 : θ t xstar < 1 := by linarith [t1.2, hrle' y, (hμpos xstar).2]
      have e2 := hmono t (N (t + 1)) (N s) y hy tpos t5 tlt1 hcx (hcy y hy).le Gs.2.2.2
      have e3 := hηU y hy (N (t + 1)) (N t) (θ t) (θ t) t1 t2 t1 t2 (Gt1.2.1 y) (Gt.2.1 y)
        t6 (by rw [sub_self, abs_zero]; exact hη0 y) (by rw [sub_self, abs_zero]; exact hη0 y)
      calc Tm y (N s) (θ s) ≤ Tm y (N s) (θ t) + ENNReal.ofReal ε := e1
        _ ≤ Tm y (N t) (θ t) + ENNReal.ofReal ε + ENNReal.ofReal ε := by
            gcongr; exact e2.trans e3
        _ = Tm y (N t) (θ t) + 2 * ENNReal.ofReal ε := by rw [add_assoc, two_mul]
    rw [hsum]
    calc ∑ y ∈ Finset.univ.erase xstar, Tm y (N s) (θ s)
        ≤ ∑ y ∈ Finset.univ.erase xstar, (Tm y (N t) (θ t) + 2 * ENNReal.ofReal ε) :=
          Finset.sum_le_sum hterm
      _ = balanceSum Fam (N t) (θ t) xstar +
          ((Finset.univ.erase xstar).card : ℝ≥0∞) * (2 * ENNReal.ofReal ε) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
      _ ≤ 1 + ENNReal.ofReal δ := add_le_add hΔt (hbudget δ hδ)
  -- lower bound
  have hlo : ∀ δ > 0, ∀ᶠ n in atTop, 1 ≤ balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal δ := by
    intro δ hδ
    set ε := δ / (2 * M)
    have hε : 0 < ε := by
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      positivity
    have hη : ∀ y, ∃ η > 0, y ≠ xstar → ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
        θ xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) → θ y ∈ Icc (μ y - r y) (μ y + r y) →
        θ' xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) → θ' y ∈ Icc (μ y - r y) (μ y + r y) →
        (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' xstar + N' y) ∈ Icc l0 l1 →
        |(N y : ℝ) / (N xstar + N y) - (N' y : ℝ) / (N' xstar + N' y)| < η →
        |θ xstar - θ' xstar| < η → |θ y - θ' y| < η → Tm y N θ ≤ Tm y N' θ' + ENNReal.ofReal ε := by
      intro y
      by_cases hy : y = xstar
      · exact ⟨1, one_pos, fun h => absurd hy h⟩
      obtain ⟨η, hη, h⟩ := hU y hy ε hε
      exact ⟨η, hη, fun _ => h⟩
    choose η hη0 hηU using hη
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hgood η hη0)
    obtain ⟨t0, ht0, -, ht0'⟩ := Filter.frequently_atTop.1 hcross.1 n0
    filter_upwards [eventually_ge_atTop t0] with s hs
    set P : ℕ → Prop := fun m => 1 < balanceSum Fam (N m) (θ m) xstar
    set t := Nat.findGreatest P s
    have htle : t ≤ s := Nat.findGreatest_le s
    have ht0t : t0 ≤ t := Nat.le_findGreatest hs ht0'
    have hPt : P t := Nat.findGreatest_spec hs ht0'
    have hΔt : 1 ≤ balanceSum Fam (N t) (θ t) xstar := le_of_lt hPt
    rcases htle.lt_or_eq with hlt | heq
    swap
    · rw [← heq]; exact hΔt.trans le_self_add
    have hsamp : ∀ m, t + 1 ≤ m → m < s → xs m ≠ xstar := by
      intro m h1 h2
      have hm : ¬ 1 < balanceSum Fam (N m) (θ m) xstar :=
        Nat.findGreatest_is_greatest (P := P) (by omega) h2.le
      exact (((hxs m).2 xstar (hn0 m (by omega)).2.2.1).2 hm).1
    have hcx : N s xstar = N (t + 1) xstar :=
      sampleCount_const_of xs xstar (t + 1) s (by omega) (fun m h1 h2 => hsamp m h1 h2)
    have hcy : ∀ y, N (t + 1) y ≤ N s y := fun y => sampleCount_mono'' xs y (by omega)
    have Gs := hn0 s (by omega)
    have Gt := hn0 t (by omega)
    have Gt1 := hn0 (t + 1) (by omega)
    have hterm : ∀ y ∈ Finset.univ.erase xstar,
        Tm y (N t) (θ t) ≤ Tm y (N s) (θ s) + 2 * ENNReal.ofReal ε := by
      intro y hyY
      have hy := Finset.ne_of_mem_erase hyY
      obtain ⟨s1, s2, s3, s4, -, -⟩ := Gs.1 y hy
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Gt.1 y hy
      have e1 := hηU y hy (N t) (N (t + 1)) (θ t) (θ t) t1 t2 t1 t2 (Gt.2.1 y) (Gt1.2.1 y)
        (by rw [abs_sub_comm]; exact t6) (by rw [sub_self, abs_zero]; exact hη0 y)
        (by rw [sub_self, abs_zero]; exact hη0 y)
      have tpos : 0 < θ t y := by linarith [t2.1, hrle y, (hμpos y).1]
      have tlt1 : θ t xstar < 1 := by linarith [t1.2, hrle' y, (hμpos xstar).2]
      have e2 := hmono t (N s) (N (t + 1)) y hy tpos t5 tlt1 hcx.le (hcy y) Gt1.2.2.2
      have e3 := hηU y hy (N s) (N s) (θ t) (θ s) t1 t2 s1 s2 (Gs.2.1 y) (Gs.2.1 y)
        (by rw [sub_self, abs_zero]; exact hη0 y) (habs _ _ _ _ t3 s3) (habs _ _ _ _ t4 s4)
      calc Tm y (N t) (θ t) ≤ Tm y (N (t + 1)) (θ t) + ENNReal.ofReal ε := e1
        _ ≤ Tm y (N s) (θ s) + ENNReal.ofReal ε + ENNReal.ofReal ε := by
            gcongr; exact e2.trans e3
        _ = Tm y (N s) (θ s) + 2 * ENNReal.ofReal ε := by rw [add_assoc, two_mul]
    calc (1 : ℝ≥0∞) ≤ balanceSum Fam (N t) (θ t) xstar := hΔt
      _ = ∑ y ∈ Finset.univ.erase xstar, Tm y (N t) (θ t) := hsum _ _
      _ ≤ ∑ y ∈ Finset.univ.erase xstar, (Tm y (N s) (θ s) + 2 * ENNReal.ofReal ε) :=
          Finset.sum_le_sum hterm
      _ = balanceSum Fam (N s) (θ s) xstar +
          ((Finset.univ.erase xstar).card : ℝ≥0∞) * (2 * ENNReal.ofReal ε) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
      _ ≤ balanceSum Fam (N s) (θ s) xstar + ENNReal.ofReal δ := by gcongr; exact hbudget δ hδ
  rw [ENNReal.tendsto_nhds ENNReal.one_ne_top]
  intro e he
  by_cases het : e = ⊤
  · exact Eventually.of_forall fun n => ⟨by simp [het], by simp [het]⟩
  have hδ : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  filter_upwards [hup _ hδ, hlo _ hδ] with n h1 h2
  rw [ENNReal.ofReal_toReal het] at h1 h2
  exact ⟨tsub_le_iff_right.2 h2, h1⟩


