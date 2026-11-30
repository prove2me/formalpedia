-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_4_baseline
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:27:02.110783+00:00
-- url     : https://prove2.me/submissions/4d898118-1374-492c-a2af-8042171a7701

import Definitions.hex_e4.hex_fa.Def_IdentityTesting39_ExactRadius_StatisticalModel

open scoped BigOperators
open IdentityTesting39.ExactRadius

namespace EQ48

lemma sum_prod_eq_one {ι : Type} [Fintype ι] (p : ι → ℝ) (hps : ∑ i, p i = 1) (m : ℕ) :
    ∑ x : Fin m → ι, ∏ j, p (x j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) i => p i)]
  simp [hps]

lemma tele {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    ∀ m : ℕ, ∑ x : Fin m → ι, |∏ j, p (x j) - ∏ j, q (x j)| ≤ m * ∑ i, |p i - q i| := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ι)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have key : ∀ a : ι, ∀ y : Fin m → ι,
        |p a * ∏ j, p (y j) - q a * ∏ j, q (y j)| ≤
          |p a - q a| * ∏ j, p (y j) + q a * |∏ j, p (y j) - ∏ j, q (y j)| := by
      intro a y
      have h1 : 0 ≤ ∏ j, p (y j) := Finset.prod_nonneg (fun j _ => hp _)
      calc |p a * ∏ j, p (y j) - q a * ∏ j, q (y j)|
          = |(p a - q a) * ∏ j, p (y j) + q a * (∏ j, p (y j) - ∏ j, q (y j))| := by ring_nf
        _ ≤ |(p a - q a) * ∏ j, p (y j)| + |q a * (∏ j, p (y j) - ∏ j, q (y j))| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (hq a)]
    calc ∑ a, ∑ y : Fin m → ι, |p a * ∏ j, p (y j) - q a * ∏ j, q (y j)|
        ≤ ∑ a, ∑ y : Fin m → ι, (|p a - q a| * ∏ j, p (y j) + q a * |∏ j, p (y j) - ∏ j, q (y j)|) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun y _ => key a y))
      _ = ∑ a, (|p a - q a| * (∑ y : Fin m → ι, ∏ j, p (y j)) +
            q a * ∑ y : Fin m → ι, |∏ j, p (y j) - ∏ j, q (y j)|) := by
          congr 1; ext a; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ a, |p a - q a| + ∑ a, q a * ∑ y : Fin m → ι, |∏ j, p (y j) - ∏ j, q (y j)| := by
          rw [sum_prod_eq_one p hps, Finset.sum_add_distrib]; simp
      _ = ∑ a, |p a - q a| + ∑ y : Fin m → ι, |∏ j, p (y j) - ∏ j, q (y j)| := by
          rw [← Finset.sum_mul, hqs, one_mul]
      _ ≤ ∑ a, |p a - q a| + m * ∑ i, |p i - q i| := by linarith [ih]
      _ = ((m+1 : ℕ) : ℝ) * ∑ i, |p i - q i| := by push_cast; ring

end EQ48

namespace EQ48

lemma sampleExp_one_sub {ι : Type} [Fintype ι] (p : ι → ℝ) (hps : ∑ i, p i = 1) (m : ℕ)
    (f : (Fin m → ι) → ℝ) :
    sampleExpectation p m (fun x => 1 - f x) = 1 - sampleExpectation p m f := by
  unfold sampleExpectation
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prod_eq_one p hps]

lemma diff_le {ι : Type} [Fintype ι] (p q : ι → ℝ) (m : ℕ) (f : (Fin m → ι) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    sampleExpectation p m f - sampleExpectation q m f ≤
      ∑ x : Fin m → ι, |∏ j, p (x j) - ∏ j, q (x j)| := by
  unfold sampleExpectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul]
  have h1 := hf x
  calc (∏ j, p (x j) - ∏ j, q (x j)) * f x ≤ |(∏ j, p (x j) - ∏ j, q (x j)) * f x| := le_abs_self _
    _ = |∏ j, p (x j) - ∏ j, q (x j)| * f x := by rw [abs_mul, abs_of_nonneg h1.1]
    _ ≤ |∏ j, p (x j) - ∏ j, q (x j)| * 1 := mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
    _ = _ := mul_one _

end EQ48

open EQ48

theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ),
      ProbabilityVector q → StrictRadius q ε →
      (∀ m ∈ admissibleSizes q ε, c/ε ≤ (m : ℝ)) ∧
      ((∃ i₀, q i₀ = 1) → (admissibleSizes q ε).Nonempty ∧
        (sampleComplexity q ε : ℝ) ≤ C/ε) := by
  refine ⟨1/12, 3, by norm_num, by norm_num, ?_⟩
  intro ι _ q ε hq hε
  obtain ⟨hε0, p₀, hp₀, hD⟩ := hε
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hq1 : ∑ i, q i = 1 := hq.2
  have hp00 : ∀ i, 0 ≤ p₀ i := hp₀.1
  have hp01 : ∑ i, p₀ i = 1 := hp₀.2
  set D := FoundationsRL.GeneralDM.totalVariationDiscrete p₀ q with hDdef
  have hDpos : 0 < D := lt_trans hε0 hD
  have hTVle1 : D ≤ 1 := by
    rw [hDdef]; unfold FoundationsRL.GeneralDM.totalVariationDiscrete
    have : ∑ i, |p₀ i - q i| ≤ ∑ i, (p₀ i + q i) :=
      Finset.sum_le_sum (fun i _ => by
        rw [abs_le]; constructor <;> linarith [hp00 i, hq0 i])
    rw [Finset.sum_add_distrib, hp01, hq1] at this
    linarith
  constructor
  · intro m hm
    obtain ⟨f, hf01, hnull, halt⟩ := hm
    set t := min 1 (2*ε/D) with ht
    have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    set p : ι → ℝ := fun i => q i + t * (p₀ i - q i) with hpdef
    have hp0 : ∀ i, 0 ≤ p i := fun i => by
      simp only [hpdef]; nlinarith [hp00 i, hq0 i]
    have hp1 : ∑ i, p i = 1 := by
      simp only [hpdef, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp01, hq1]
      ring
    have hpP : ProbabilityVector p := ⟨hp0, hp1⟩
    have hsum : ∑ i, |p i - q i| = t * (2 * D) := by
      rw [hDdef]; unfold FoundationsRL.GeneralDM.totalVariationDiscrete
      simp only [hpdef, add_sub_cancel_left, abs_mul, abs_of_nonneg ht0, ← Finset.mul_sum]
      ring
    have hTVp : FoundationsRL.GeneralDM.totalVariationDiscrete p q = t * D := by
      unfold FoundationsRL.GeneralDM.totalVariationDiscrete; rw [hsum]; ring
    have htD : ε < t * D ∧ t * D ≤ 2 * ε := by
      rcases le_total 1 (2*ε/D) with h | h
      · have : t = 1 := min_eq_left h
        rw [this, one_mul]
        refine ⟨hD, ?_⟩
        rw [le_div_iff₀ hDpos] at h; linarith
      · have : t = 2*ε/D := min_eq_right h
        rw [this, div_mul_cancel₀ _ hDpos.ne']
        constructor <;> linarith
    have h1 := halt p hpP (by rw [hTVp]; exact htD.1)
    rw [sampleExp_one_sub p hp1] at h1
    have h2 := diff_le p q m f hf01
    have h3 := tele p q hp0 hq0 hp1 hq1 m
    rw [hsum] at h3
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have key : (1:ℝ)/3 ≤ m * (4 * ε) := by
      have : (m:ℝ) * (t * (2 * D)) ≤ m * (4 * ε) := by
        apply mul_le_mul_of_nonneg_left _ hm0; nlinarith [htD.2]
      linarith
    rw [div_le_iff₀ hε0]
    linarith
  · rintro ⟨i₀, hi₀⟩
    classical
    have hqz : ∀ i, i ≠ i₀ → q i = 0 := by
      have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)
      rw [hq1, hi₀] at h
      have h' : ∑ i ∈ Finset.univ.erase i₀, q i = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq0 i)] at h'
      intro i hi
      exact h' i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hε1 : ε < 1 := lt_of_lt_of_le hD hTVle1
    set m : ℕ := ⌈2/ε⌉₊ with hm
    let f : (Fin m → ι) → ℝ := fun x => if ∀ j, x j = i₀ then 0 else 1
    have hadm : m ∈ admissibleSizes q ε := by
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x; simp only [f]; split_ifs <;> norm_num
      · unfold sampleExpectation
        have : ∀ x : Fin m → ι, (∏ j, q (x j)) * f x = 0 := by
          intro x
          simp only [f]
          split_ifs with h
          · simp
          · push Not at h
            obtain ⟨j, hj⟩ := h
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (hqz _ hj)]; simp
        simp [this]
      · intro p hp hTV
        have hp0 : ∀ i, 0 ≤ p i := hp.1
        have hp1 : ∑ i, p i = 1 := hp.2
        have hpi : p i₀ ≤ 1 := by
          rw [← hp1]; exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ i₀)
        have hTVv : FoundationsRL.GeneralDM.totalVariationDiscrete p q = 1 - p i₀ := by
          unfold FoundationsRL.GeneralDM.totalVariationDiscrete
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have : ∑ i ∈ Finset.univ.erase i₀, |p i - q i| = ∑ i ∈ Finset.univ.erase i₀, p i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hqz i (Finset.ne_of_mem_erase hi), sub_zero, abs_of_nonneg (hp0 i)]
          rw [this, hi₀, abs_of_nonpos (by linarith)]
          have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
          rw [hp1] at h
          linarith
        rw [hTVv] at hTV
        unfold sampleExpectation
        have hval : ∑ x : Fin m → ι, (∏ j, p (x j)) * (1 - f x) = p i₀ ^ m := by
          rw [Finset.sum_eq_single (fun _ => i₀)]
          · simp [f]
          · intro x _ hx
            have : ¬ ∀ j, x j = i₀ := fun h => hx (funext h)
            simp [f, this]
          · simp
        rw [hval]
        have hpow : p i₀ ^ m ≤ (1 - ε) ^ m :=
          pow_le_pow_left₀ (hp0 i₀) (by linarith) m
        have hexp : (1 - ε) ^ m ≤ Real.exp (-ε) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ε)]) m
        rw [← Real.exp_nat_mul] at hexp
        have hm2 : 2 ≤ (m:ℝ) * ε := by
          have : 2/ε ≤ (m:ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hε0] at this; linarith
        have he2 : Real.exp (m * -ε) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        have he3 : Real.exp (-2) < 1/3 := by
          have h1 := Real.exp_one_gt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [Real.exp_neg, this]
          rw [inv_lt_comm₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
    refine ⟨⟨m, hadm⟩, ?_⟩
    have hle : sampleComplexity q ε ≤ m := Nat.sInf_le hadm
    have hmle : (m:ℝ) ≤ 2/ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : (sampleComplexity q ε : ℝ) ≤ m := by exact_mod_cast hle
    have h1e : 1 ≤ 1/ε := by rw [le_div_iff₀ hε0]; linarith
    calc (sampleComplexity q ε : ℝ) ≤ 2/ε + 1 := le_trans this hmle
      _ ≤ 2/ε + 1/ε := by linarith
      _ = 3/ε := by ring
