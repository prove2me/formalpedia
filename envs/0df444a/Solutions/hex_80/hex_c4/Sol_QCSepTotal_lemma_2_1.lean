-- Prove2me | solution 1 for QCSepTotal.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:09.357585+00:00
-- url     : https://prove2.me/submissions/ac9c3dc3-6cfe-41bc-9f1a-492dabe59ed6

import Definitions.hex_39.hex_71.Def_QCSepTotal_tv

set_option autoImplicit false
set_option maxHeartbeats 400000
open QCSepTotal
open scoped BigOperators

private lemma tsum_bool_pair {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [T2Space β] (f : Bool → β) :
    (∑' b, f b) = f false + f true := by
  rw [tsum_fintype]
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hb]
  simp

private lemma prodLaw_apply {α β : Type*} (P : PMF α) (Q : PMF β) (a : α) (b : β) :
    prodLaw P Q (a, b) = P a * Q b := by
  classical
  simp only [prodLaw, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq, ite_and]
  calc
    (∑' a', P a' * ∑' b', if a = a' then if b = b' then Q b' else 0 else 0) =
        ∑' a', if a = a' then P a' * Q b else 0 := by
      apply tsum_congr
      intro a'
      by_cases h : a = a' <;> simp [h]
    _ = P a * Q b := by simp

private lemma marginal_bool {α : Type*} (J : PMF (α × Bool)) (a : α) :
    J.map Prod.fst a = J (a, false) + J (a, true) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']
  calc
    (∑' a', ∑' b, if a = a' then J (a', b) else 0) =
        ∑' a', if a = a' then J (a', false) + J (a', true) else 0 := by
      apply tsum_congr
      intro a'
      by_cases h : a = a' <;> simp [h, add_comm]
    _ = J (a, false) + J (a, true) := by simp

open Classical in
private lemma prob_tsum {Ω : Type*} (P : PMF Ω) (s : Set Ω) :
    prob P s = ∑' ω, if ω ∈ s then (P ω).toReal else 0 := by
  classical
  unfold prob
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro ω
    by_cases h : ω ∈ s <;> simp [h]
  · intro ω
    by_cases h : ω ∈ s <;> simp [h, P.apply_ne_top]

private lemma pmf_real_sum {Ω : Type*} (P : PMF Ω) :
    (∑' ω, (P ω).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe]
  simp

private lemma bool_deviation (x y : ℝ) :
    |x - (x + y) / 2| + |y - (x + y) / 2| = x + y - 2 * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith : x - (x + y) / 2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ y - (x + y) / 2)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ x - (x + y) / 2),
      abs_of_nonpos (by linarith : y - (x + y) / 2 ≤ 0)]
    ring

theorem solution {Ω α : Type*} (P : PMF Ω) (B : Ω → Bool) (Z : Ω → α)
    (δ : ℝ) (hδ : 0 < δ)
    (h : δ < tv (P.map fun ω => (Z ω, B ω))
      (prodLaw (P.map Z) (PMF.uniformOfFintype Bool))) :
    ∃ φ : α → Bool, prob P {ω | φ (Z ω) ≠ B ω} < 1 / 2 - δ := by
  classical
  let J : PMF (α × Bool) := P.map fun ω => (Z ω, B ω)
  let Q : PMF (α × Bool) := prodLaw (J.map Prod.fst) (PMF.uniformOfFintype Bool)
  let p₀ : α → ℝ := fun a => (J (a, false)).toReal
  let p₁ : α → ℝ := fun a => (J (a, true)).toReal
  let e : α → ℝ := fun a => min (p₀ a) (p₁ a)
  let φ : α → Bool := fun a => if p₀ a ≤ p₁ a then true else false
  have hj : Summable (fun u => (J u).toReal) :=
    ENNReal.summable_toReal J.tsum_coe_ne_top
  have h₀ : Summable p₀ :=
    hj.comp_injective (fun _ _ heq => congrArg Prod.fst heq)
  have h₁ : Summable p₁ :=
    hj.comp_injective (fun _ _ heq => congrArg Prod.fst heq)
  have he : Summable e := by
    apply Summable.of_nonneg_of_le (f := p₀)
    · intro a
      exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro a
      exact min_le_left _ _
    · exact h₀
  have hsum : (∑' a, (p₀ a + p₁ a)) = 1 := by
    calc
      (∑' a, (p₀ a + p₁ a)) = ∑' u, (J u).toReal := by
        rw [hj.tsum_prod]
        apply tsum_congr
        intro a
        exact (tsum_bool_pair (fun b => (J (a, b)).toReal)).symm
      _ = 1 := pmf_real_sum J
  have hq (a : α) (b : Bool) : (Q (a, b)).toReal = (p₀ a + p₁ a) / 2 := by
    dsimp [Q, p₀, p₁]
    rw [prodLaw_apply, ENNReal.toReal_mul, marginal_bool,
      ENNReal.toReal_add (J.apply_ne_top _) (J.apply_ne_top _)]
    norm_num [PMF.uniformOfFintype_apply, div_eq_mul_inv]
  have hd : Summable (fun u => |(J u).toReal - (Q u).toReal|) :=
    summable_abs_iff.mpr
      (hj.sub (ENNReal.summable_toReal Q.tsum_coe_ne_top))
  have htv : tv J Q = (1 - 2 * (∑' a, e a)) / 2 := by
    unfold tv
    rw [hd.tsum_prod]
    have hterm (a : α) :
        (∑' b, |(J (a, b)).toReal - (Q (a, b)).toReal|) =
          p₀ a + p₁ a - 2 * e a := by
      rw [tsum_bool_pair, hq a false, hq a true]
      exact bool_deviation (p₀ a) (p₁ a)
    simp_rw [hterm]
    rw [(h₀.add h₁).tsum_sub (he.mul_left 2), tsum_mul_left, hsum]
  let errorTerm : α × Bool → ℝ := fun u => if φ u.1 ≠ u.2 then (J u).toReal else 0
  have hsError : Summable errorTerm := by
    apply Summable.of_nonneg_of_le (f := fun u => (J u).toReal)
    · intro u
      exact ite_nonneg ENNReal.toReal_nonneg le_rfl
    · intro u
      change (if φ u.1 ≠ u.2 then (J u).toReal else 0) ≤ (J u).toReal
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    · exact hj
  have herrorTerm (a : α) : (∑' b, errorTerm (a, b)) = e a := by
    rw [tsum_bool_pair]
    by_cases ha : p₀ a ≤ p₁ a
    · simp [errorTerm, φ, ha, e, p₀]
    · simp [errorTerm, φ, ha, e, min_eq_right (le_of_not_ge ha), p₁]
  have herr : prob J {u | φ u.1 ≠ u.2} = ∑' a, e a := by
    rw [prob_tsum]
    trans ∑' u, errorTerm u
    · apply tsum_congr
      intro u
      by_cases hu : φ u.1 ≠ u.2 <;> simp [errorTerm, hu]
    · rw [hsError.tsum_prod]
      exact tsum_congr herrorTerm
  have hm : J.map Prod.fst = P.map Z := by
    dsimp [J]
    rw [PMF.map_comp]
    rfl
  have hprob : prob J {u | φ u.1 ≠ u.2} = prob P {ω | φ (Z ω) ≠ B ω} := by
    dsimp [J]
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hlarge : δ < tv J Q := by
    simpa only [Q, hm, J] using h
  refine ⟨φ, ?_⟩
  rw [← hprob, herr]
  rw [htv] at hlarge
  linarith
