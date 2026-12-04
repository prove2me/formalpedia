-- Prove2me | solution 1 for OnlineListLabeling.proposition3_unitInverseMargin
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T21:53:06.835009+00:00
-- url     : https://prove2.me/submissions/ed68d73f-ce87-450b-b6a3-4a39c3be76ef

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

open OnlineListLabeling

private theorem unitWalkInterior (δ : ℝ) (choose : Choices)
    (hδ : δ ≤ 1 / 2) (hc : BoundedChoices δ choose) :
    ∀ i (path : Fin i → Bool), |zenoWalk 0 1 choose i path| < 1 := by
  intro i
  induction i with
  | zero =>
      intro path
      norm_num [zenoWalk]
  | succ i ih =>
      intro path
      let past : Fin i → Bool := fun j => path j.castSucc
      let z := zenoWalk 0 1 choose i past
      let jump := (1 - |z|) * choose i past
      have hz : |z| < 1 := ih past
      have hroom : 0 < 1 - |z| := sub_pos.mpr hz
      have hq := hc i past
      have hj : 0 ≤ jump := mul_nonneg hroom.le hq.1
      have hjlt : jump < 1 - |z| := by
        calc
          jump < (1 - |z|) * 1 :=
            mul_lt_mul_of_pos_left (by linarith [hq.2]) hroom
          _ = 1 - |z| := mul_one _
      rw [zenoWalk]
      simp only [margin, sub_zero]
      change |if path (Fin.last i) then z + jump else z - jump| < 1
      have hsum : |z| + |jump| < 1 := by rw [abs_of_nonneg hj]; linarith
      split_ifs
      · exact (abs_add_le z jump).trans_lt hsum
      · rw [sub_eq_add_neg]
        exact (abs_add_le z (-jump)).trans_lt (by simpa only [abs_neg] using hsum)

private theorem meanOverExtensions {i : ℕ} (f : (Fin (i + 1) → Bool) → ℝ) :
    mean f = mean (fun p : Fin i → Bool =>
      (f (extendPath p true) + f (extendPath p false)) / 2) := by
  let e : Bool × (Fin i → Bool) ≃ (Fin (i + 1) → Bool) :=
    Fin.snocEquiv (fun _ => Bool)
  have hsum : (∑ p, f p) = ∑ bp : Bool × (Fin i → Bool), f (e bp) :=
    (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have hcard : Fintype.card (Fin (i + 1) → Bool) = 2 * Fintype.card (Fin i → Bool) := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
  unfold mean
  rw [hsum, hcard, Fintype.sum_prod_type,
    show (Finset.univ : Finset Bool) = {true, false} by decide,
    Finset.sum_pair (by decide)]
  change ((∑ p, f (extendPath p true)) + ∑ p, f (extendPath p false)) /
      ((2 * Fintype.card (Fin i → Bool) : ℕ) : ℝ) = _
  push_cast
  rw [← Finset.sum_div, Finset.sum_add_distrib, div_div]

private theorem reciprocalFactor (δ x : ℝ) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hx : |x| ≤ δ) :
    ((1 - x)⁻¹ + (1 + x)⁻¹) / 2 ≤ Real.exp (2 * δ ^ 2) := by
  have hminus : 0 < 1 - x := by linarith [(abs_le.mp hx).2]
  have hplus : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by
    calc
      δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hδ hhalf 2
      _ = 1 / 4 := by norm_num
  have hprod : 0 < 1 - x ^ 2 := by linarith
  calc
    ((1 - x)⁻¹ + (1 + x)⁻¹) / 2 = (1 - x ^ 2)⁻¹ := by
      field_simp [hminus.ne', hplus.ne', hprod.ne']
      ring
    _ ≤ 2 * x ^ 2 + 1 := by
      rw [← one_div]
      apply (div_le_iff₀ hprod).2
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x ^ 2 by linarith)]
    _ ≤ 2 * δ ^ 2 + 1 := by linarith
    _ ≤ Real.exp (2 * δ ^ 2) := Real.add_one_le_exp _

private theorem endpointStep (δ : ℝ) (choose : Choices)
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hc : BoundedChoices δ choose)
    (s : ℝ) (hs : |s| = 1) {i : ℕ} (past : Fin i → Bool) :
    let z := zenoWalk 0 1 choose i past
    let next := fun b => zenoWalk 0 1 choose (i + 1) (extendPath past b)
    ((1 - s * next true)⁻¹ + (1 - s * next false)⁻¹) / 2 ≤
      Real.exp (2 * δ ^ 2) * (1 - s * z)⁻¹ := by
  dsimp only
  let z := zenoWalk 0 1 choose i past
  let jump := (1 - |z|) * choose i past
  let a := 1 - s * z
  let x := s * jump / a
  have hz : |z| < 1 := unitWalkInterior δ choose hhalf hc i past
  have hsle : s * z ≤ |z| := by
    calc
      s * z ≤ |s * z| := le_abs_self _
      _ = |z| := by rw [abs_mul, hs, one_mul]
  have ha : 0 < a := sub_pos.mpr (hsle.trans_lt hz)
  have hj : 0 ≤ jump := mul_nonneg (sub_nonneg.mpr hz.le) (hc i past).1
  have hx : |x| ≤ δ := by
    dsimp only [x]
    rw [abs_div, abs_mul, hs, one_mul, abs_of_nonneg hj, abs_of_pos ha]
    apply (div_le_iff₀ ha).2
    calc
      jump ≤ (1 - |z|) * δ :=
        mul_le_mul_of_nonneg_left (hc i past).2 (sub_nonneg.mpr hz.le)
      _ ≤ a * δ := mul_le_mul_of_nonneg_right (sub_le_sub_left hsle 1) hδ
      _ = δ * a := mul_comm _ _
  have hjump : a * x = s * jump := by
    dsimp only [x]
    field_simp
  have htrue : 1 - s * zenoWalk 0 1 choose (i + 1) (extendPath past true) = a * (1 - x) := by
    have hnext : zenoWalk 0 1 choose (i + 1) (extendPath past true) = z + jump := by
      simp [zenoWalk, extendPath, margin, z, jump]
    rw [hnext, mul_sub, mul_one, hjump]
    dsimp only [a]
    ring
  have hfalse : 1 - s * zenoWalk 0 1 choose (i + 1) (extendPath past false) = a * (1 + x) := by
    have hnext : zenoWalk 0 1 choose (i + 1) (extendPath past false) = z - jump := by
      simp [zenoWalk, extendPath, margin, z, jump]
    rw [hnext, mul_add, mul_one, hjump]
    dsimp only [a]
    ring
  rw [htrue, hfalse, mul_inv, mul_inv, ← mul_add, mul_div_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (reciprocalFactor δ x hδ hhalf hx) (inv_nonneg.mpr ha.le)

private theorem endpointMean (δ : ℝ) (choose : Choices)
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hc : BoundedChoices δ choose)
    (s : ℝ) (hs : |s| = 1) (i : ℕ) :
    mean (fun p => (1 - s * zenoWalk 0 1 choose i p)⁻¹) ≤
      Real.exp (2 * (i : ℝ) * δ ^ 2) := by
  induction i with
  | zero => simp [mean, zenoWalk]
  | succ i ih =>
      rw [meanOverExtensions]
      calc
        _ ≤ mean (fun p => Real.exp (2 * δ ^ 2) * (1 - s * zenoWalk 0 1 choose i p)⁻¹) := by
          unfold mean
          exact div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun past _ => endpointStep δ choose hδ hhalf hc s hs past)
            (by positivity)
        _ = Real.exp (2 * δ ^ 2) * mean (fun p => (1 - s * zenoWalk 0 1 choose i p)⁻¹) := by
          simp only [mean, ← Finset.mul_sum, mul_div_assoc]
        _ ≤ Real.exp (2 * δ ^ 2) * Real.exp (2 * (i : ℝ) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (2 * (↑(i + 1) : ℝ) * δ ^ 2) := by
          rw [← Real.exp_add, Nat.cast_succ]
          congr 1
          ring

theorem solution :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (ℓ : ℕ), 0 < δ → δ ≤ 1 / 2 → (ℓ : ℝ) * δ ^ 2 ≤ K →
        ∀ choose : Choices, BoundedChoices δ choose → inverseMarginMean 0 1 choose ℓ ≤ C := by
  intro K hK
  refine ⟨2 * Real.exp (2 * K), by positivity, ?_⟩
  intro δ ℓ hδ hhalf hℓ choose hc
  let right := fun p : Fin ℓ → Bool => (1 - (1 : ℝ) * zenoWalk 0 1 choose ℓ p)⁻¹
  let left := fun p : Fin ℓ → Bool => (1 - (-1 : ℝ) * zenoWalk 0 1 choose ℓ p)⁻¹
  have hr : mean right ≤ Real.exp (2 * (ℓ : ℝ) * δ ^ 2) :=
    endpointMean δ choose hδ.le hhalf hc 1 (by norm_num) ℓ
  have hl : mean left ≤ Real.exp (2 * (ℓ : ℝ) * δ ^ 2) :=
    endpointMean δ choose hδ.le hhalf hc (-1) (by norm_num) ℓ
  have hpoint (p : Fin ℓ → Bool) :
      (margin 0 1 (zenoWalk 0 1 choose ℓ p))⁻¹ ≤ right p + left p := by
    let z := zenoWalk 0 1 choose ℓ p
    have hz := abs_lt.mp (unitWalkInterior δ choose hhalf hc ℓ p)
    simp only [margin, sub_zero, right, left, one_mul, neg_mul, sub_neg_eq_add]
    change (1 - |z|)⁻¹ ≤ (1 - z)⁻¹ + (1 + z)⁻¹
    by_cases hsign : 0 ≤ z
    · rw [abs_of_nonneg hsign]
      exact le_add_of_nonneg_right (inv_nonneg.mpr (by linarith [hz.1]))
    · rw [abs_of_neg (lt_of_not_ge hsign), sub_neg_eq_add]
      exact le_add_of_nonneg_left (inv_nonneg.mpr (by linarith [hz.2]))
  calc
    inverseMarginMean 0 1 choose ℓ ≤ mean (fun p => right p + left p) := by
      unfold inverseMarginMean mean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hpoint p) (by positivity)
    _ = mean right + mean left := by simp only [mean, Finset.sum_add_distrib, add_div]
    _ ≤ 2 * Real.exp (2 * (ℓ : ℝ) * δ ^ 2) := by linarith
    _ ≤ 2 * Real.exp (2 * K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
