-- Prove2me | solution 1 for SparseReznick.Psatz.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:35:02.318314+00:00
-- url     : https://prove2.me/submissions/f5b4bf7d-5ef2-4828-a2c2-a0680f77387d

import Mathlib
open MvPolynomial

lemma eval_neg_homog {n j : ℕ} {φ : MvPolynomial (Fin n) ℝ} (hφ : φ.IsHomogeneous j)
    (x : Fin n → ℝ) : eval (-x) φ = (-1) ^ j * eval x φ := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := hφ (mem_support_iff.mp hd)
  have hneg : ∀ (a : ℝ) (m : ℕ), (-a) ^ m = (-1) ^ m * a ^ m := fun a m => by
    rw [← neg_one_mul, mul_pow]
  simp only [Pi.neg_apply]
  rw [Finset.prod_congr rfl fun i _ => hneg (x i) (d i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ d.support, d i = j := by simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [this]; ring

lemma sum_range_two_mul (g : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), g j = ∑ i ∈ Finset.range M, (g (2 * i) + g (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma isHomogeneous_sumSq (n : ℕ) :
    (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2

lemma exists_hom {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∃ D, ∀ k ≥ D, ∃ q : MvPolynomial (Fin n) ℝ, q.IsHomogeneous (2 * k) ∧
      ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 → eval x q = (eval x p + eval (-x) p) / 2 := by
  set M := p.totalDegree + 1
  have hp : ∀ y, eval y p = ∑ j ∈ Finset.range (2 * M), eval y (homogeneousComponent j p) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [homogeneousComponent_eq_zero _ _ (by simp at hj; omega), map_zero]
  refine ⟨M, fun k hk => ⟨∑ i ∈ Finset.range M, homogeneousComponent (2 * i) p *
    (∑ i, X i ^ 2) ^ (k - i), ?_, fun x hx => ?_⟩⟩
  · refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    have := (homogeneousComponent_isHomogeneous (2 * i) p).mul
      ((isHomogeneous_sumSq n).pow (k - i))
    rw [Finset.mem_range] at hi
    convert this using 1; omega
  · have hN : eval x (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) = 1 := by
      simpa only [map_sum, map_pow, eval_X] using hx
    simp only [map_sum, map_mul, map_pow, hN, one_pow, mul_one]
    rw [hp x, hp (-x), ← Finset.sum_add_distrib, sum_range_two_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_neg_homog (homogeneousComponent_isHomogeneous _ p),
      eval_neg_homog (homogeneousComponent_isHomogeneous _ p)]
    simp [pow_succ, pow_mul]

theorem solution {n : ℕ} (hn : 0 < n) (h : (Fin n → ℝ) → ℝ)
    (heven : ∀ x, h (-x) = h x)
    (hcont : ContinuousOn h {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1}) :
    ∃ q : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ k, (q k).IsHomogeneous (2 * k) ∧ (q k).totalDegree = 2 * k) ∧
      TendstoUniformlyOn (fun k x => MvPolynomial.eval x (q k)) h Filter.atTop
        {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} := by
  classical
  set S := {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} with hS
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa [hS] using hx
  have : CompactSpace S := by
    rw [← isCompact_iff_compactSpace]
    refine (isCompact_univ_pi fun _ : Fin n =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x hx i _ => ?_
    have : x i ^ 2 ≤ 1 := hx ▸ Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    constructor <;> nlinarith
  let F : Fin n → C(S, ℝ) := fun i =>
    ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let A := (aeval F : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(S, ℝ)).range
  have hF : ∀ (p : MvPolynomial (Fin n) ℝ) x, aeval F p x = eval x.1 p := fun p x => by
    induction p using MvPolynomial.induction_on <;> simp_all [F]
  have sep : A.SeparatesPoints := fun x y hxy => by
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := by
      by_contra! H; exact hxy (Subtype.ext (funext H))
    exact ⟨_, ⟨F i, ⟨X i, by simp⟩, rfl⟩, hi⟩
  let f : C(S, ℝ) := ⟨S.domRestrict h, hcont.domRestrict⟩
  -- homogeneous degree-`2k` approximants within `ε`, for all large `k`
  have claim : ∀ ε > 0, ∃ K, ∀ k ≥ K, ∃ q : MvPolynomial (Fin n) ℝ,
      q.IsHomogeneous (2 * k) ∧ q.totalDegree = 2 * k ∧ ∀ x ∈ S, |eval x q - h x| < ε := by
    intro ε hε
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A sep f (ε / 2)
        (by positivity)
    obtain ⟨p, hp⟩ := g.2
    obtain ⟨D, hD⟩ := exists_hom p
    refine ⟨D, fun k hk => ?_⟩
    obtain ⟨q, hq, hqe⟩ := hD k hk
    have herr : ∀ x ∈ S, |eval x q - h x| < ε / 2 := fun x hx => by
      have e1 := (ContinuousMap.norm_coe_le_norm (g.1 - f) ⟨x, hx⟩).trans_lt hg
      have e2 := (ContinuousMap.norm_coe_le_norm (g.1 - f) ⟨-x, hneg x hx⟩).trans_lt hg
      have : (g.1 : C(S, ℝ)) = aeval F p := hp.symm
      simp only [ContinuousMap.sub_apply, this, hF, f, Real.norm_eq_abs] at e1 e2
      simp only [ContinuousMap.coe_mk, Set.domRestrict_apply, heven] at e1 e2
      rw [hqe x hx, abs_lt] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    by_cases h0 : q = 0
    · subst h0
      have hhom : (C (ε / 2) * (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ k).IsHomogeneous
          (2 * k) := by
        simpa using (isHomogeneous_C _ _).mul ((isHomogeneous_sumSq n).pow k)
      refine ⟨_, hhom, hhom.totalDegree fun h1 => ?_, fun x hx => ?_⟩
      · have := congrArg (eval fun _ : Fin n => (1 : ℝ)) h1
        simp [hn.ne', hε.ne'] at this
      · have h3 : |h x| < ε / 2 := by simpa using herr x hx
        have hx' : ∑ i, x i ^ 2 = 1 := hx
        have e : eval x (C (ε / 2) * (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ k) =
            ε / 2 := by simp only [map_mul, map_pow, map_sum, eval_C, eval_X, hx', one_pow, mul_one]
        rw [e, abs_lt]
        have := abs_lt.mp h3
        constructor <;> linarith
    · exact ⟨q, hq, hq.totalDegree h0, fun x hx => (herr x hx).trans (by linarith)⟩
  choose K hK using fun m : ℕ => claim (1 / (m + 1)) (by positivity)
  let m : ℕ → ℕ := fun k => Nat.findGreatest (fun j => K j ≤ k) k
  have hq : ∀ k, ∃ q : MvPolynomial (Fin n) ℝ, q.IsHomogeneous (2 * k) ∧ q.totalDegree = 2 * k ∧
      (K (m k) ≤ k → ∀ x ∈ S, |eval x q - h x| < 1 / ((m k : ℝ) + 1)) := fun k => by
    by_cases H : K (m k) ≤ k
    · obtain ⟨q, h1, h2, h3⟩ := hK (m k) k H; exact ⟨q, h1, h2, fun _ => h3⟩
    · exact ⟨X ⟨0, hn⟩ ^ (2 * k), by simpa using (isHomogeneous_X ℝ _).pow (2 * k), by simp,
        fun H' => absurd H' H⟩
  choose q hq1 hq2 hq3 using hq
  refine ⟨q, fun k => ⟨hq1 k, hq2 k⟩, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hε
  filter_upwards [Filter.eventually_ge_atTop (max (K m0) m0)] with k hk x hx
  have hk1 : K m0 ≤ k := (le_max_left _ _).trans hk
  have hk2 : m0 ≤ k := (le_max_right _ _).trans hk
  have hmk : m0 ≤ m k := Nat.le_findGreatest hk2 hk1
  have hKm : K (m k) ≤ k := Nat.findGreatest_spec (P := fun j => K j ≤ k) hk2 hk1
  rw [dist_comm, Real.dist_eq]
  exact (hq3 k hKm x hx).trans_le
    ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hm0.le)
