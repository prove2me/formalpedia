-- Prove2me | solution 1 for PlatformCournot.appendix_A3_single_market
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:05:58.642839+00:00
-- url     : https://prove2.me/submissions/d17b0c31-2005-4dfb-9c94-4e0894734ec4

import Mathlib
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_e9.hex_a9.Def_PlatformCournot_socialWelfare
import Definitions.hex_e7.hex_d0.Def_PlatformCournot_linearCost
import Definitions.hex_87.hex_06.Def_PlatformCournot_worstSlope
import Theorems.hex_a6.hex_f6.Thm_PlatformCournot_lemma_1

open PlatformCournot

private lemma integral_price_a3 {m : ℕ} (D : AffineDemand m) (j : Fin m) (d : ℝ) :
    ∫ z in (0 : ℝ)..d, D.price j z = D.α j * d - D.β j * d ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun z => D.α j * z - D.β j * z ^ 2 / 2) (D.price j x) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => D.α j * z) (D.α j * 1) x :=
      (hasDerivAt_id x).const_mul (D.α j)
    have h2 : HasDerivAt (fun z : ℝ => D.β j * z ^ 2 / 2) (D.β j * (2 * x ^ 1) / 2) x :=
      (((hasDerivAt_pow 2 x).const_mul (D.β j)).div_const 2)
    have hsub := h1.sub h2
    have heq : D.α j * 1 - D.β j * (2 * x ^ 1) / 2 = D.price j x := by
      unfold AffineDemand.price; ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun z => D.price j z) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold AffineDemand.price
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma assumption1_linearCost_a3 {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Assumption1 (fun i => linearCost (c i)) := by
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linearCost
    exact ((LinearMap.mulLeft ℝ (c i)).convexOn convex_univ).sup (convexOn_const 0 convex_univ)
  · intro x hx
    have heq : ∀ᶠ y in nhds x, linearCost (c i) y = c i * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold linearCost
      exact max_eq_left (mul_nonneg (hc i) (le_of_lt hy))
    exact ((differentiableAt_id.const_mul (c i)).congr_of_eventuallyEq heq).differentiableWithinAt
  · intro x hx
    unfold linearCost
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hc i) hx)
  · intro x
    unfold linearCost
    exact le_max_right _ _

private lemma single_market_supply_eq {n m : ℕ} (j : Fin m) (q : Fin n → Fin m → ℝ)
    (hq : q ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m)))) (i : Fin n) :
    supply q i = q i j := by
  unfold supply
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h0 : ∑ k ∈ Finset.univ.erase j, q i k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    apply (hq i k).2
    simp [Finset.ne_of_mem_erase hk]
  linarith

private lemma single_market_demand_ne {n m : ℕ} (j : Fin m) (q : Fin n → Fin m → ℝ)
    (hq : q ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m)))) {k : Fin m} (hk : k ≠ j) :
    demand q k = 0 := by
  unfold demand
  apply Finset.sum_eq_zero
  intro i _
  apply (hq i k).2
  simp [hk]

private lemma single_market_socialWelfare {n m : ℕ} (D : AffineDemand m) (j : Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : q ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m)))) :
    socialWelfare D (fun i => linearCost (c i)) q =
      D.α j * demand q j - D.β j * demand q j ^ 2 / 2 - ∑ i, c i * q i j := by
  unfold socialWelfare
  simp_rw [integral_price_a3]
  have hsum1 : ∑ k, (D.α k * demand q k - D.β k * demand q k ^ 2 / 2) =
      D.α j * demand q j - D.β j * demand q j ^ 2 / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h0 : ∑ k ∈ Finset.univ.erase j, (D.α k * demand q k - D.β k * demand q k ^ 2 / 2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [single_market_demand_ne j q hq (Finset.ne_of_mem_erase hk)]
      ring
    linarith
  have hsum2 : ∑ i, linearCost (c i) (supply q i) = ∑ i, c i * q i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [single_market_supply_eq j q hq i]
    unfold linearCost
    exact max_eq_left (mul_nonneg (hc i) (hq i j).1)
  rw [hsum1, hsum2]

private lemma single_market_payoff_update {n m : ℕ} (D : AffineDemand m) (j : Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : q ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m))))
    (i : Fin n) (y : ℝ) (hy : 0 ≤ y) :
    let x : Fin m → ℝ := fun k => if k = j then y else 0
    payoff D (fun l => linearCost (c l)) (Function.update q i x) i -
      payoff D (fun l => linearCost (c l)) q i =
      (y - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j - c i) -
        D.β j * (y - q i j) ^ 2 := by
  intro x
  have hx_feas : x ∈ feasibleSupply (Set.univ ×ˢ ({j} : Set (Fin m))) i := by
    intro k
    refine ⟨?_, ?_⟩
    · dsimp only [x]; split_ifs <;> [exact hy; exact le_refl 0]
    · intro hnot
      have hne : k ≠ j := by intro h; subst h; exact hnot ⟨Set.mem_univ _, Set.mem_singleton _⟩
      simp [x, hne]
  have hupd_feas : Function.update q i x ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m))) := by
    intro l
    by_cases hli : l = i
    · subst hli; simpa using hx_feas
    · simpa [Function.update_of_ne hli] using hq l
  unfold payoff
  dsimp only
  have hs1 : supply (Function.update q i x) i = y := by
    rw [single_market_supply_eq j _ hupd_feas i]
    simp [x]
  have hs2 : supply q i = q i j := single_market_supply_eq j q hq i
  rw [hs1, hs2]
  have hc1 : linearCost (c i) y = c i * y := max_eq_left (mul_nonneg (hc i) hy)
  have hc2 : linearCost (c i) (q i j) = c i * q i j := max_eq_left (mul_nonneg (hc i) (hq i j).1)
  rw [hc1, hc2]
  have hr1 : ∑ k, Function.update q i x i k * D.price k (demand (Function.update q i x) k) =
      y * D.price j (demand (Function.update q i x) j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h0 : ∑ k ∈ Finset.univ.erase j,
        Function.update q i x i k * D.price k (demand (Function.update q i x) k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [x, Finset.ne_of_mem_erase hk]
    rw [h0, add_zero]
    simp [x]
  have hr2 : ∑ k, q i k * D.price k (demand q k) = q i j * D.price j (demand q j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h0 : ∑ k ∈ Finset.univ.erase j, q i k * D.price k (demand q k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hqk0 : q i k = 0 := (hq i k).2 (by simp [Finset.ne_of_mem_erase hk])
      simp [hqk0]
    rw [h0, add_zero]
  have hd : demand (Function.update q i x) j = demand q j + (y - q i j) := by
    unfold demand
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun l => q l j) (Finset.mem_univ i)]
    have hrest : ∑ l ∈ Finset.univ.erase i, Function.update q i x l j =
        ∑ l ∈ Finset.univ.erase i, q l j := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hrest, Function.update_self]
    simp only [x, ↓reduceIte]
    ring
  rw [hr1, hr2, hd]
  unfold AffineDemand.price
  ring

private lemma single_market_nash_foc {n m : ℕ} (D : AffineDemand m) (j : Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) q) (i : Fin n) :
    D.β j * q i j = max (D.α j - D.β j * demand q j - c i) 0 := by
  have hb : 0 < D.β j := D.β_pos j
  set t := q i j
  set e := D.α j - D.β j * demand q j - c i
  have ht : 0 ≤ t := (hq.1 i j).1
  have hineq : ∀ y : ℝ, 0 ≤ y → (y - t) * (e - D.β j * t) - D.β j * (y - t) ^ 2 ≤ 0 := by
    intro y hy
    let x : Fin m → ℝ := fun k => if k = j then y else 0
    have hx : x ∈ feasibleSupply (Set.univ ×ˢ ({j} : Set (Fin m))) i := by
      intro k
      refine ⟨?_, ?_⟩
      · dsimp only [x]; split_ifs <;> [exact hy; exact le_refl 0]
      · intro hnot
        have hne : k ≠ j := by intro h; subst h; exact hnot ⟨Set.mem_univ _, Set.mem_singleton _⟩
        simp [x, hne]
    have hpay := hq.2 i x hx
    have hsub := single_market_payoff_update D j c hc q hq.1 i y hy
    have heq : D.α j - D.β j * demand q j - D.β j * q i j - c i = e - D.β j * t := by
      dsimp only [e, t]; ring
    rw [heq] at hsub
    linarith
  have hle : e ≤ D.β j * t := by
    by_contra hlt
    push Not at hlt
    let y : ℝ := t + (e - D.β j * t) / (2 * D.β j)
    have hy : 0 ≤ y := by
      dsimp only [y]
      have : 0 < (e - D.β j * t) / (2 * D.β j) := div_pos (by linarith) (by linarith)
      linarith
    have h1 := hineq y hy
    have h2 : (y - t) * (e - D.β j * t) - D.β j * (y - t) ^ 2 =
        (e - D.β j * t) ^ 2 / (4 * D.β j) := by
      dsimp only [y]
      field_simp
      ring
    rw [h2] at h1
    have hpos : 0 < (e - D.β j * t) ^ 2 / (4 * D.β j) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  by_cases he : 0 ≤ e
  · rw [max_eq_left he]
    by_contra hne
    have hlt : e < D.β j * t := lt_of_le_of_ne hle (Ne.symm hne)
    let y : ℝ := (t + e / D.β j) / 2
    have hy : 0 ≤ y := by
      dsimp only [y]
      have : 0 ≤ e / D.β j := div_nonneg he (le_of_lt hb)
      linarith
    have h1 := hineq y hy
    have h2 : (y - t) * (e - D.β j * t) - D.β j * (y - t) ^ 2 =
        (D.β j * t - e) ^ 2 / (4 * D.β j) := by
      dsimp only [y]
      field_simp
      ring
    rw [h2] at h1
    have hpos : 0 < (D.β j * t - e) ^ 2 / (4 * D.β j) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  · push Not at he
    rw [max_eq_right (le_of_lt he)]
    have ht0 : t = 0 := by
      by_contra hne
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      have h1 := hineq (t / 2) (by linarith)
      have h2 : (t / 2 - t) * (e - D.β j * t) - D.β j * (t / 2 - t) ^ 2 =
          (-t / 2) * e + D.β j * t ^ 2 / 4 := by ring
      rw [h2] at h1
      nlinarith
    rw [ht0, mul_zero]

private lemma single_market_nash_of_foc {n m : ℕ} (D : AffineDemand m) (j : Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : q ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m))))
    (hfoc : ∀ i, D.α j - D.β j * demand q j - D.β j * q i j - c i = 0) :
    IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) q := by
  refine ⟨hq, fun i x hx => ?_⟩
  have hx_eq : x = fun k => if k = j then x j else 0 := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, ↓reduceIte]
      exact (hx k).2 (by simp [hkj])
  rw [hx_eq]
  have hsub := single_market_payoff_update D j c hc q hq i (x j) (hx j).1
  rw [hfoc i, mul_zero, zero_sub] at hsub
  have hsq : 0 ≤ D.β j * (x j - q i j) ^ 2 := mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)
  linarith

private lemma single_market_socialWelfare_nonneg {n m : ℕ} (D : AffineDemand m) (j : Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) q) :
    0 ≤ socialWelfare D (fun i => linearCost (c i)) q := by
  rw [single_market_socialWelfare D j c hc q hq.1]
  have hci : ∀ i, c i * q i j = (D.α j - D.β j * demand q j - D.β j * q i j) * q i j := by
    intro i
    have hfoc := single_market_nash_foc D j c hc q hq i
    rcases eq_or_lt_of_le (hq.1 i j).1 with hzero | hpos
    · rw [← hzero]; ring
    · have hmax : 0 ≤ D.α j - D.β j * demand q j - c i := by
        by_contra hlt
        push Not at hlt
        rw [max_eq_right (le_of_lt hlt)] at hfoc
        nlinarith [D.β_pos j]
      rw [max_eq_left hmax] at hfoc
      nlinarith
  have hsum : ∑ i, c i * q i j =
      (D.α j - D.β j * demand q j) * demand q j - D.β j * ∑ i, q i j ^ 2 := by
    simp_rw [hci]
    have h1 : ∀ i, (D.α j - D.β j * demand q j - D.β j * q i j) * q i j =
        (D.α j - D.β j * demand q j) * q i j - D.β j * q i j ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hsum]
  have h1 : 0 ≤ D.β j * demand q j ^ 2 / 2 :=
    div_nonneg (mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)) (by norm_num)
  have h2 : 0 ≤ D.β j * ∑ i, q i j ^ 2 :=
    mul_nonneg (le_of_lt (D.β_pos j)) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  linarith

theorem solution {n m : ℕ} (D : AffineDemand m) (hn : 1 ≤ n) (j : Fin m) :
    (∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) →
      ∀ q, IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) q →
        ((n : ℝ) + 2) * (max (D.α j - ⨅ i, c i) 0) ^ 2 / ((3 * (n : ℝ) + 5) * D.β j) ≤
          socialWelfare D (fun i => linearCost (c i)) q) ∧
    (∀ c₁ : ℝ, 0 ≤ c₁ → c₁ < D.α j →
      (∃ q, IsNash D (fun i => linearCost (worstSlope n (D.α j) c₁ i)) (Set.univ ×ˢ {j}) q) ∧
      ∀ q, IsNash D (fun i => linearCost (worstSlope n (D.α j) c₁ i)) (Set.univ ×ˢ {j}) q →
        socialWelfare D (fun i => linearCost (worstSlope n (D.α j) c₁ i)) q =
          ((n : ℝ) + 2) * (D.α j - c₁) ^ 2 / ((3 * (n : ℝ) + 5) * D.β j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : 0 < D.β j := D.β_pos j
  constructor
  · intro c hc q hq
    set cmin := ⨅ i, c i
    by_cases hle : D.α j ≤ cmin
    · have hmax0 : max (D.α j - cmin) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      exact single_market_socialWelfare_nonneg D j c hc q hq
    · push Not at hle
      set A := D.α j - cmin
      have hA_pos : 0 < A := by linarith
      rw [max_eq_left (le_of_lt hA_pos)]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ = cmin := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
        refine ⟨i₀, le_antisymm ?_ (ciInf_le (Set.finite_range c).bddBelow i₀)⟩
        exact le_ciInf (fun i => hi₀ i (Finset.mem_univ i))
      have hcmin_le : ∀ i, cmin ≤ c i := fun i => ciInf_le (Set.finite_range c).bddBelow i
      have hci_eq : ∀ i, c i * q i j = (D.α j - D.β j * demand q j - D.β j * q i j) * q i j := by
        intro i
        have hfoc := single_market_nash_foc D j c hc q hq i
        rcases eq_or_lt_of_le (hq.1 i j).1 with hzero | hpos
        · rw [← hzero]; ring
        · have hmax : 0 ≤ D.α j - D.β j * demand q j - c i := by
            by_contra hlt
            push Not at hlt
            rw [max_eq_right (le_of_lt hlt)] at hfoc
            nlinarith
          rw [max_eq_left hmax] at hfoc
          nlinarith
      have hx0_eq : D.β j * q i₀ j = A - D.β j * demand q j := by
        have hfoc0 := single_market_nash_foc D j c hc q hq i₀
        rw [hi₀] at hfoc0
        have hpos : 0 ≤ D.α j - D.β j * demand q j - cmin := by
          by_contra hlt
          push Not at hlt
          have hall0 : ∀ i, q i j = 0 := by
            intro i
            have hfoci := single_market_nash_foc D j c hc q hq i
            have hle_i : D.α j - D.β j * demand q j - c i ≤ 0 := by linarith [hcmin_le i]
            rw [max_eq_right hle_i] at hfoci
            nlinarith
          have hd0 : demand q j = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
          rw [hd0, mul_zero, sub_zero] at hlt
          linarith
        rw [max_eq_left hpos] at hfoc0
        dsimp only [A]
        linarith
      set d := demand q j
      set S := ∑ i ∈ Finset.univ.erase i₀, q i j
      have hd_split : d = q i₀ j + S := by
        dsimp only [d, S]
        unfold demand
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hSW_eq : socialWelfare D (fun i => linearCost (c i)) q =
          A * q i₀ j - D.β j * d ^ 2 / 2 + D.β j * d * S +
            D.β j * ∑ i ∈ Finset.univ.erase i₀, q i j ^ 2 := by
        rw [single_market_socialWelfare D j c hc q hq.1]
        rw [← Finset.add_sum_erase Finset.univ (fun i => c i * q i j) (Finset.mem_univ i₀), hi₀]
        have hsum_other :
            ∑ i ∈ Finset.univ.erase i₀, c i * q i j =
              (D.α j - D.β j * d) * S - D.β j * ∑ i ∈ Finset.univ.erase i₀, q i j ^ 2 := by
          have h1 : ∀ i ∈ Finset.univ.erase i₀,
              c i * q i j = (D.α j - D.β j * d) * q i j - D.β j * q i j ^ 2 := by
            intro i _
            rw [hci_eq i]
            dsimp only [d]
            ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_other]
        have hdeq : demand q j = d := rfl
        rw [hdeq, hd_split]
        dsimp only [A]
        ring
      rcases eq_or_lt_of_le hn with hn1 | hn2
      · -- Case n = 1
        subst hn1
        have herase : Finset.univ.erase i₀ = ∅ := by
          ext i
          simp [Subsingleton.elim i i₀]
        have hS0 : S = 0 := by dsimp only [S]; rw [herase]; rfl
        have hsq0 : ∑ i ∈ Finset.univ.erase i₀, q i j ^ 2 = 0 := by rw [herase]; rfl
        rw [hSW_eq, hS0, hsq0]
        have hq0 : q i₀ j = d := by linarith
        have hd_val : d = A / (2 * D.β j) := by
          rw [hq0] at hx0_eq
          have : 2 * D.β j * d = A := by linarith
          field_simp
          linarith
        rw [hq0, hd_val]
        have hbne : D.β j ≠ 0 := ne_of_gt hb
        push_cast
        have heq : A * (A / (2 * D.β j)) - D.β j * (A / (2 * D.β j)) ^ 2 / 2 +
            D.β j * (A / (2 * D.β j)) * 0 + D.β j * 0 =
            (1 + 2) * A ^ 2 / ((3 * 1 + 5) * D.β j) := by
          field_simp
          ring
        linarith
      · -- Case n >= 2
        have hcard : (Finset.univ.erase i₀).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℕ) ≤ n := hn2
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hcs : S ^ 2 ≤ ((n : ℝ) - 1) * ∑ i ∈ Finset.univ.erase i₀, q i j ^ 2 := by
          have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i₀) (f := fun i => q i j)
          rw [hcard] at h
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hn
          rwa [hcast] at h
        have hsq_ge : S ^ 2 / ((n : ℝ) - 1) ≤ ∑ i ∈ Finset.univ.erase i₀, q i j ^ 2 :=
          (div_le_iff₀ hn1_pos).mpr (by linarith)
        have hSW_ge : A * q i₀ j - D.β j * d ^ 2 / 2 + D.β j * d * S +
            D.β j * (S ^ 2 / ((n : ℝ) - 1)) ≤ socialWelfare D (fun i => linearCost (c i)) q := by
          rw [hSW_eq]
          nlinarith
        have hq0_val : q i₀ j = (A - D.β j * d) / D.β j := by
          rw [eq_div_iff (ne_of_gt hb)]
          linarith
        have hS_val : S = (2 * D.β j * d - A) / D.β j := by
          rw [eq_div_iff (ne_of_gt hb)]
          have : D.β j * d = D.β j * q i₀ j + D.β j * S := by rw [hd_split]; ring
          linarith
        have h3n5 : (0 : ℝ) < 3 * (n : ℝ) + 5 := by positivity
        have hdiff_eq :
            (A * q i₀ j - D.β j * d ^ 2 / 2 + D.β j * d * S + D.β j * (S ^ 2 / ((n : ℝ) - 1))) -
              ((n : ℝ) + 2) * A ^ 2 / ((3 * (n : ℝ) + 5) * D.β j) =
            ((3 * (n : ℝ) + 5) * D.β j * d - 2 * ((n : ℝ) + 1) * A) ^ 2 /
              (2 * ((n : ℝ) - 1) * (3 * (n : ℝ) + 5) * D.β j) := by
          rw [hq0_val, hS_val]
          have hbne : D.β j ≠ 0 := ne_of_gt hb
          have hn1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
          have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
          field_simp
          ring
        have hsq_nonneg :
            0 ≤ ((3 * (n : ℝ) + 5) * D.β j * d - 2 * ((n : ℝ) + 1) * A) ^ 2 /
              (2 * ((n : ℝ) - 1) * (3 * (n : ℝ) + 5) * D.β j) :=
          div_nonneg (sq_nonneg _) (by positivity)
        linarith
  · -- Part (ii): attainment by worstSlope
    intro c₁ hc₁ hlt
    let c : Fin n → ℝ := worstSlope n (D.α j) c₁
    have h3n5 : (0 : ℝ) < 3 * (n : ℝ) + 5 := by positivity
    have hc_nonneg : ∀ i, 0 ≤ c i := by
      intro i
      unfold c worstSlope
      split_ifs
      · exact hc₁
      · have h1 : (2 * (n : ℝ) + 3) / (3 * (n : ℝ) + 5) ≤ 1 := by
          rw [div_le_one h3n5]; linarith
        nlinarith
    let A := D.α j - c₁
    have hA_pos : 0 < A := by linarith
    let qstar : Fin n → Fin m → ℝ := fun i k =>
      if k = j then
        if (i : ℕ) = 0 then ((n : ℝ) + 3) * A / ((3 * (n : ℝ) + 5) * D.β j)
        else A / ((3 * (n : ℝ) + 5) * D.β j)
      else 0
    have hqstar_feas : qstar ∈ feasibleProfiles (Set.univ ×ˢ ({j} : Set (Fin m))) := by
      intro i k
      refine ⟨?_, ?_⟩
      · dsimp only [qstar]
        split_ifs
        · exact div_nonneg (mul_nonneg (by positivity) (le_of_lt hA_pos)) (by positivity)
        · exact div_nonneg (le_of_lt hA_pos) (by positivity)
        · exact le_refl 0
      · intro hnot
        have hne : k ≠ j := by intro h; subst h; exact hnot ⟨Set.mem_univ _, Set.mem_singleton _⟩
        simp [qstar, hne]
    let i₀ : Fin n := ⟨0, hn⟩
    have hd_qstar : demand qstar j = 2 * ((n : ℝ) + 1) * A / ((3 * (n : ℝ) + 5) * D.β j) := by
      unfold demand
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : qstar i₀ j = ((n : ℝ) + 3) * A / ((3 * (n : ℝ) + 5) * D.β j) := by
        simp [qstar, i₀]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, qstar i j =
          ((n : ℝ) - 1) * (A / ((3 * (n : ℝ) + 5) * D.β j)) := by
        have hcongr : ∀ i ∈ Finset.univ.erase i₀, qstar i j = A / ((3 * (n : ℝ) + 5) * D.β j) := by
          intro i hi
          have hne : (i : ℕ) ≠ 0 := by
            intro h
            apply Finset.ne_of_mem_erase hi
            exact Fin.ext h
          simp [qstar, hne]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
        simp
      rw [h0, hrest]
      have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
      have hbne : D.β j ≠ 0 := ne_of_gt hb
      field_simp
      ring
    have hfoc_qstar : ∀ i, D.α j - D.β j * demand qstar j - D.β j * qstar i j - c i = 0 := by
      intro i
      rw [hd_qstar]
      unfold c worstSlope
      dsimp only [qstar, A]
      have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
      have hbne : D.β j ≠ 0 := ne_of_gt hb
      by_cases hi0 : (i : ℕ) = 0
      · simp only [↓reduceIte, hi0]
        field_simp
        ring
      · simp only [↓reduceIte, hi0]
        field_simp
        ring
    have hqstar_nash : IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) qstar :=
      single_market_nash_of_foc D j c hc_nonneg qstar hqstar_feas hfoc_qstar
    refine ⟨⟨qstar, hqstar_nash⟩, fun q hq => ?_⟩
    have hqq : q = qstar := by
      have hassump := assumption1_linearCost_a3 c hc_nonneg
      obtain ⟨⟨q₀, _, huniq⟩, _⟩ := lemma_1 D (fun i => linearCost (c i)) hassump (Set.univ ×ˢ {j})
      rw [huniq q hq, huniq qstar hqstar_nash]
    subst hqq
    rw [single_market_socialWelfare D j c hc_nonneg qstar hqstar_feas, hd_qstar]
    have hcost : ∑ i, c i * qstar i j =
        c₁ * (((n : ℝ) + 3) * A / ((3 * (n : ℝ) + 5) * D.β j)) +
          ((n : ℝ) - 1) * ((D.α j - (2 * (n : ℝ) + 3) / (3 * (n : ℝ) + 5) * A) *
            (A / ((3 * (n : ℝ) + 5) * D.β j))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : c i₀ * qstar i₀ j = c₁ * (((n : ℝ) + 3) * A / ((3 * (n : ℝ) + 5) * D.β j)) := by
        simp [c, worstSlope, qstar, i₀]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, c i * qstar i j =
          ((n : ℝ) - 1) * ((D.α j - (2 * (n : ℝ) + 3) / (3 * (n : ℝ) + 5) * A) *
            (A / ((3 * (n : ℝ) + 5) * D.β j))) := by
        have hcongr : ∀ i ∈ Finset.univ.erase i₀,
            c i * qstar i j = (D.α j - (2 * (n : ℝ) + 3) / (3 * (n : ℝ) + 5) * A) *
              (A / ((3 * (n : ℝ) + 5) * D.β j)) := by
          intro i hi
          have hne : (i : ℕ) ≠ 0 := by
            intro h
            apply Finset.ne_of_mem_erase hi
            exact Fin.ext h
          simp [c, worstSlope, qstar, hne, A]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
        simp
      rw [h0, hrest]
    rw [hcost]
    dsimp only [A]
    have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
    have hbne : D.β j ≠ 0 := ne_of_gt hb
    field_simp
    ring
