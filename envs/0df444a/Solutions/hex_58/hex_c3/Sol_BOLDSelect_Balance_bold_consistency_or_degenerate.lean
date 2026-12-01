-- Prove2me | solution 1 for BOLDSelect.Balance.bold_consistency_or_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:17:51.430268+00:00
-- url     : https://prove2.me/submissions/72b12518-b305-4a40-ad5b-2813ecec8ca8

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_97.hex_69.Thm_BOLDSelect_Balance_sampleCount_dichotomy
import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_11.hex_4b.Thm_BOLDSelect_Balance_gammaRate_bounded_of_frozen
import Theorems.hex_8a.hex_f8.Thm_BOLDSelect_Balance_balance_terms_frozen
import Theorems.hex_98.hex_ba.Thm_BOLDSelect_Balance_argmaxSet_eventually_eq
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

private theorem argmaxSet_eq_of_forall' {M : ℕ} (θ : Fin M → ℝ) (A : Finset (Fin M)) (m : ℝ)
    (hA : A.Nonempty) (hin : ∀ x ∈ A, θ x = m) (hout : ∀ x ∉ A, θ x < m) :
    argmaxSet θ = A := by
  obtain ⟨a0, ha0⟩ := hA
  ext y
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hy
    have := h a0
    rw [hin a0 ha0] at this
    linarith [hout y hy]
  · intro hy z
    rw [hin y hy]
    by_cases hz : z ∈ A
    · rw [hin z hz]
    · exact (hout z hz).le

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs) :
    (∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) ∨
      ∃ s : Fin M, Tendsto (fun n => sampleCount xs n s) atTop atTop ∧
        (∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K) ∧
        ∃ z, z ≠ s ∧ ∀ᶠ n in atTop, sampleMean θ0 w xs n z = μ s := by
  classical
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hchoice : ∀ n, BOLDChoice Fam (N n) (θ n) (xs n) := hxs
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnot, hB⟩ := hcon
  set S := Finset.univ.filter (fun x => Tendsto (fun n => sampleCount xs n x) atTop atTop)
    with hSdef
  have memS : ∀ x, x ∈ S ↔ Tendsto (fun n => sampleCount xs n x) atTop atTop := by
    intro x; simp [S]
  have hfz : ∀ z, z ∉ S → ∃ K : ℕ, ∃ p : ℝ, ∀ᶠ n in atTop,
      sampleCount xs n z = K ∧ xs n ≠ z ∧ sampleMean θ0 w xs n z = p := by
    intro z hz
    obtain ⟨K, hK⟩ := (sampleCount_dichotomy θ0 w xs z).resolve_left (by rwa [memS] at hz)
    exact ⟨K, _, hK⟩
  choose! K p hKp using hfz
  have hKz : ∀ z, z ∉ S → ∀ᶠ n in atTop, N n z = K z := fun z hz =>
    (hKp z hz).mono fun n h => h.1
  have hpz : ∀ z, z ∉ S → ∀ᶠ n in atTop, θ n z = p z := fun z hz =>
    (hKp z hz).mono fun n h => h.2.2
  have hpΘ : ∀ z, z ∉ S → p z ∈ Θ z := by
    intro z hz
    obtain ⟨n, hn⟩ := (hpz z hz).exists
    rw [← hn]; exact hθΘ n z
  have hNS : ∀ x ∈ S, Tendsto (fun n => N n x) atTop atTop := fun x hx => (memS x).1 hx
  have hlimS : ∀ x ∈ S, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x hx =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) ((memS x).1 hx)
  have hev : ∀ᶠ n in atTop, ∀ z, z ∉ S → θ n z = p z := by
    rw [eventually_all]
    intro z
    by_cases hz : z ∈ S
    · exact Eventually.of_forall fun n h => absurd hz h
    · filter_upwards [hpz z hz] with n hn using fun _ => hn
  have hxsS : ∀ᶠ n in atTop, xs n ∈ S := by
    have : ∀ᶠ n in atTop, ∀ z, z ∉ S → xs n ≠ z := by
      rw [eventually_all]
      intro z
      by_cases hz : z ∈ S
      · exact Eventually.of_forall fun n h => absurd hz h
      · filter_upwards [hKp z hz] with n hn using fun _ => hn.2.1
    filter_upwards [this] with n hn
    by_contra h
    exact hn (xs n) h rfl
  have hSne : S.Nonempty := by
    obtain ⟨n, hn⟩ := hxsS.exists
    exact ⟨_, hn⟩
  have hsucc : ∀ n x, N (n + 1) x = N n x + if xs n = x then 1 else 0 := by
    intro n x
    simp only [N]
    unfold sampleCount
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have hfreq : ∀ x ∈ S, ∃ᶠ n in atTop, xs n = x := by
    intro x hx
    by_contra h
    rw [not_frequently] at h
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 h
    have hconst : ∀ n ≥ n0, N n x ≤ N n0 x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => rw [hsucc, if_neg (hn0 n hn)]; simpa using ih
    obtain ⟨n, hn⟩ := (eventually_atTop.1 ((hNS x hx).eventually_gt_atTop (N n0 x)))
    exact absurd (hconst (max n n0) (le_max_right _ _)) (not_le.2 (hn _ (le_max_left _ _)))
  obtain ⟨z00, hz00⟩ : ∃ z, z ∉ S := by
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    exact ⟨x, by rwa [memS]⟩
  set Z := Finset.univ.filter (fun x => x ∉ S)
  have hZne : Z.Nonempty := ⟨z00, by simp [Z, hz00]⟩
  obtain ⟨s, hsS, hsmax⟩ := S.exists_max_image μ hSne
  obtain ⟨z0, hz0Z, hz0max⟩ := Z.exists_max_image p hZne
  have hz0S : z0 ∉ S := by simpa [Z] using hz0Z
  have hpmax : ∀ z, z ∉ S → p z ≤ p z0 := fun z hz => hz0max z (by simp [Z, hz])
  have hz0s : z0 ≠ s := by intro h; rw [h] at hz0S; exact hz0S hsS
  set T := p z0 with hT
  set ℓ : Fin M → ℝ := fun x => if x ∈ S then μ x else p x
  have hℓ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (ℓ x)) := by
    intro x
    by_cases hx : x ∈ S
    · simp only [ℓ, if_pos hx]; exact hlimS x hx
    · simp only [ℓ, if_neg hx]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hpz x hx] with n hn using hn.symm)
  have hterm_le : ∀ n (b' x' : Fin M), x' ≠ b' →
      rateE Fam b' (root Fam (N n) (θ n) b' x') (θ n b') /
          rateE Fam x' (root Fam (N n) (θ n) b' x') (θ n x') ≤
        balanceSum Fam (N n) (θ n) b' := by
    intro n b' x' hx'
    unfold balanceSum
    exact Finset.single_le_sum
      (f := fun x => rateE Fam b' (root Fam (N n) (θ n) b' x) (θ n b') /
        rateE Fam x (root Fam (N n) (θ n) b' x) (θ n x))
      (fun _ _ => zero_le) (Finset.mem_erase.2 ⟨hx', Finset.mem_univ _⟩)
  -- frozen leaders beat any infinitely sampled alternative with a different limit
  have hlead : ∀ z1, z1 ∉ S → ∀ y ∈ S, p z1 ≠ μ y → ∀ᶠ n in atTop,
      1 < balanceSum Fam (N n) (θ n) z1 := by
    intro z1 hz1 y hy hne
    have h := ((balance_terms_frozen Fam hFam μ Θ a b hΘ hA1 hA2 hA3 N θ z1 y (hμH y) (p z1)
      (hpΘ z1 hz1) hne (K z1) (hKz z1 hz1) (hpz z1 hz1) (fun n => hθΘ n y) (hNS y hy)
      (hlimS y hy)).1).eventually (Ioi_mem_nhds ENNReal.one_lt_top)
    have hyz : y ≠ z1 := by intro h; rw [h] at hy; exact hz1 hy
    filter_upwards [h] with n hn using lt_of_lt_of_le hn (hterm_le n z1 y hyz)
  rcases lt_trichotomy (μ s) T with hlt | heq | hgt
  · ---------------- case (a): a frozen mean is above every limit in `S`
    set A := Finset.univ.filter (fun x => x ∉ S ∧ p x = T)
    have hAne : A.Nonempty := ⟨z0, by simp [A, hz0S, T]⟩
    have hargA := argmaxSet_eventually_eq θ ℓ hℓ A T hAne
      (fun x hx => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        filter_upwards [hpz x hx.1] with n hn; rw [hn, hx.2])
      (fun x hx => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
        by_cases hxS : x ∈ S
        · simp only [ℓ, if_pos hxS]; exact lt_of_le_of_lt (hsmax x hxS) hlt
        · simp only [ℓ, if_neg hxS]; exact lt_of_le_of_ne (hpmax x hxS) (hx hxS))
    by_cases hcard : A.card = 1
    · obtain ⟨z1, hz1⟩ := Finset.card_eq_one.1 hcard
      have hz1A : z1 ∈ A := by rw [hz1]; exact Finset.mem_singleton_self _
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz1A
      have hne : p z1 ≠ μ s := by rw [hz1A.2]; exact hlt.ne'
      obtain ⟨n, hn1, hn2, hn3⟩ :=
        (hargA.and (hxsS.and (hlead z1 hz1A.1 s hsS hne))).exists
      have := ((hchoice n).2 z1 (hn1.trans hz1)).1 hn3
      rw [this] at hn2
      exact hz1A.1 hn2
    · obtain ⟨n, hn1, hn2⟩ := (hargA.and hxsS).exists
      have := ((hchoice n).1 (by rw [hn1]; exact hcard)).1
      rw [hn1] at this
      simp only [A, Finset.mem_filter] at this
      exact this.2.1 hn2
  · ---------------- case (c): the top frozen mean equals the top limit
    by_cases honly : ∀ y ∈ S, y = s
    · apply hB
      refine ⟨s, hNS s hsS, fun x hx => ⟨K x, hKz x (fun h => hx (honly x h))⟩, z0, hz0s, ?_⟩
      filter_upwards [hpz z0 hz0S] with n hn
      simp only [θ] at hn
      rw [hn]; exact heq.symm
    · push Not at honly
      obtain ⟨s', hs'S, hs's⟩ := honly
      have hμlt : μ s' < μ s := lt_of_le_of_ne (hsmax s' hs'S) (fun h => hs's (hμ h))
      obtain ⟨C, hCtop, hC⟩ := gammaRate_bounded_of_frozen Fam hFam μ Θ a b hΘ N θ s z0 (hμH s)
        (p z0) (hpΘ z0 hz0S) (K z0) (hKz z0 hz0S) (hpz z0 hz0S) (fun n => hθΘ n s) (hlimS s hsS)
      have hΓ := (gammaRate_tendsto_top Fam a b hA1 N θ s s' (μ s) (μ s') hμlt.ne' (hμH s)
        (hμH s') (hNS s hsS) (hNS s' hs'S) (hlimS s hsS) (hlimS s' hs'S)).eventually
        (Ioi_mem_nhds (lt_top_iff_ne_top.2 hCtop))
      have hbal : ∀ᶠ n in atTop, ∀ z1, z1 ∉ S → p z1 = T → 1 < balanceSum Fam (N n) (θ n) z1 := by
        rw [eventually_all]
        intro z1
        by_cases hz1 : z1 ∉ S ∧ p z1 = T
        · filter_upwards [hlead z1 hz1.1 s' hs'S (by rw [hz1.2, ← heq]; exact hμlt.ne')]
            with n hn using fun _ _ => hn
        · exact Eventually.of_forall fun n h1 h2 => absurd ⟨h1, h2⟩ hz1
      have hbelow : ∀ᶠ n in atTop, ∀ y, y ∈ S → y ≠ s → θ n y < T := by
        rw [eventually_all]
        intro y
        by_cases hy : y ∈ S ∧ y ≠ s
        · have : μ y < T := heq ▸ lt_of_le_of_ne (hsmax y hy.1) (fun h => hy.2 (hμ h))
          filter_upwards [(hlimS y hy.1).eventually (gt_mem_nhds this)] with n hn
            using fun _ _ => hn
        · exact Eventually.of_forall fun n h1 h2 => absurd ⟨h1, h2⟩ hy
      obtain ⟨n, hxn, hevn, hΓn, hCn, hbaln, hbelown⟩ :=
        ((hfreq s' hs'S).and_eventually (hev.and (hΓ.and (hC.and (hbal.and hbelow))))).exists
      have hs'T : θ n s' < T := hbelown s' hs'S hs's
      rcases lt_trichotomy T (θ n s) with h1 | h2 | h3
      · -- `s` is the unique leader: (13) must prefer `s'` over the frozen `z0`
        have harg : argmaxSet (θ n) = {s} := by
          refine argmaxSet_eq_of_forall' (θ n) {s} (θ n s) (Finset.singleton_nonempty s)
            (fun x hx => by rw [Finset.mem_singleton.1 hx]) (fun x hx => ?_)
          have hxs : x ≠ s := by simpa using hx
          by_cases hxS : x ∈ S
          · exact (hbelown x hxS hxs).trans h1
          · rw [hevn x hxS]; exact lt_of_le_of_lt (hpmax x hxS) h1
        by_cases hb : 1 < balanceSum Fam (N n) (θ n) s
        · have := ((hchoice n).2 s harg).1 hb
          rw [hxn] at this; exact hs's this
        · have h2 := (((hchoice n).2 s harg).2 hb).2 z0 hz0s
          rw [hxn] at h2
          exact absurd (h2.trans hCn) (not_le.2 hΓn)
      · -- a tie between `s` and `z0`: the leader is sampled
        have hs_in : s ∈ argmaxSet (θ n) := by
          simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro y
          rw [← h2]
          by_cases hyS : y ∈ S
          · by_cases hys : y = s
            · rw [hys, ← h2]
            · exact (hbelown y hyS hys).le
          · rw [hevn y hyS]; exact hpmax y hyS
        have hz0_in : z0 ∈ argmaxSet (θ n) := by
          simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs_in ⊢
          intro y
          rw [hevn z0 hz0S, ← hT, h2]; exact hs_in y
        have hcard : (argmaxSet (θ n)).card ≠ 1 := by
          have := Finset.one_lt_card.2 ⟨s, hs_in, z0, hz0_in, hz0s.symm⟩
          omega
        have := ((hchoice n).1 hcard).1
        rw [hxn] at this
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        have := this s
        linarith
      · -- the frozen alternatives at `T` lead
        set A := Finset.univ.filter (fun x => x ∉ S ∧ p x = T)
        have harg : argmaxSet (θ n) = A := by
          refine argmaxSet_eq_of_forall' (θ n) A T ⟨z0, by simp [A, hz0S, T]⟩
            (fun x hx => ?_) (fun x hx => ?_)
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [hevn x hx.1, hx.2]
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
            by_cases hxS : x ∈ S
            · by_cases hxs : x = s
              · rw [hxs]; exact h3
              · exact hbelown x hxS hxs
            · rw [hevn x hxS]; exact lt_of_le_of_ne (hpmax x hxS) (hx hxS)
        by_cases hcard : A.card = 1
        · obtain ⟨z1, hz1⟩ := Finset.card_eq_one.1 hcard
          have hz1A : z1 ∈ A := by rw [hz1]; exact Finset.mem_singleton_self _
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz1A
          have := ((hchoice n).2 z1 (harg.trans hz1)).1 (hbaln z1 hz1A.1 hz1A.2)
          rw [hxn] at this
          rw [this] at hs'S
          exact hz1A.1 hs'S
        · have := ((hchoice n).1 (by rw [harg]; exact hcard)).1
          rw [harg, hxn] at this
          simp only [A, Finset.mem_filter] at this
          exact this.2.1 hs'S
  · ---------------- case (b): the best infinitely sampled alternative leads
    have hargs := argmaxSet_eventually_singleton θ ℓ hℓ s (fun y hy => by
      by_cases hyS : y ∈ S
      · simp only [ℓ, if_pos hyS, if_pos hsS]
        exact lt_of_le_of_ne (hsmax y hyS) (fun h => hy (hμ h))
      · simp only [ℓ, if_neg hyS, if_pos hsS]; exact lt_of_le_of_lt (hpmax y hyS) hgt)
    by_cases honly : ∀ y ∈ S, y = s
    · have hsum : Tendsto (fun n => balanceSum Fam (N n) (θ n) s) atTop (𝓝 0) := by
        unfold balanceSum
        rw [show (0 : ℝ≥0∞) = ∑ x ∈ Finset.univ.erase s, (0 : ℝ≥0∞) by simp]
        refine tendsto_finset_sum _ fun x hx => ?_
        have hxS : x ∉ S := fun h => (Finset.mem_erase.1 hx).1 (honly x h)
        exact (balance_terms_frozen Fam hFam μ Θ a b hΘ hA1 hA2 hA3 N θ x s (hμH s) (p x)
          (hpΘ x hxS) (ne_of_lt (lt_of_le_of_lt (hpmax x hxS) hgt)) (K x) (hKz x hxS)
          (hpz x hxS) (fun n => hθΘ n s) (hNS s hsS) (hlimS s hsS)).2
      have hsmall := hsum.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
      obtain ⟨n, hn1, hn2, hn3⟩ := (hargs.and (hxsS.and hsmall)).exists
      have hns := (((hchoice n).2 s hn1).2 (not_lt.2 hn3.le)).1
      exact hns (honly _ hn2)
    · push Not at honly
      obtain ⟨s', hs'S, hs's⟩ := honly
      have hμlt : μ s' < μ s := lt_of_le_of_ne (hsmax s' hs'S) (fun h => hs's (hμ h))
      obtain ⟨C, hCtop, hC⟩ := gammaRate_bounded_of_frozen Fam hFam μ Θ a b hΘ N θ s z0 (hμH s)
        (p z0) (hpΘ z0 hz0S) (K z0) (hKz z0 hz0S) (hpz z0 hz0S) (fun n => hθΘ n s) (hlimS s hsS)
      have hΓ := (gammaRate_tendsto_top Fam a b hA1 N θ s s' (μ s) (μ s') hμlt.ne' (hμH s)
        (hμH s') (hNS s hsS) (hNS s' hs'S) (hlimS s hsS) (hlimS s' hs'S)).eventually
        (Ioi_mem_nhds (lt_top_iff_ne_top.2 hCtop))
      obtain ⟨n, hxn, hn1, hΓn, hCn⟩ :=
        ((hfreq s' hs'S).and_eventually (hargs.and (hΓ.and hC))).exists
      by_cases hb : 1 < balanceSum Fam (N n) (θ n) s
      · have := ((hchoice n).2 s hn1).1 hb
        rw [hxn] at this; exact hs's this
      · have h2 := (((hchoice n).2 s hn1).2 hb).2 z0 hz0s
        rw [hxn] at h2
        exact absurd (h2.trans hCn) (not_le.2 hΓn)

