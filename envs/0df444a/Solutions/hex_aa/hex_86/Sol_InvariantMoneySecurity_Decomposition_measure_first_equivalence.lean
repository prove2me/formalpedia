-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.measure_first_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:14:17.271791+00:00
-- url     : https://prove2.me/submissions/97e5d85a-c4be-42fd-8550-f9cb082bb4f8

import Theorems.hex_83.hex_db.Thm_InvariantMoneySecurity_Decomposition_acceptance_vs_accepted_weight
import Theorems.hex_69.hex_34.Thm_InvariantMoneySecurity_Decomposition_Infra_circuit_run_density
import Theorems.hex_8b.hex_68.Thm_InvariantMoneySecurity_Decomposition_Infra_joint_acceptance_facts
import Theorems.hex_3b.hex_d5.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_double
import Theorems.hex_5f.hex_97.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_marginal
set_option autoImplicit false
open scoped ComplexOrder

namespace InvariantMoneySecurity.Decomposition.MF65
open InvariantMoneySecurity.Decomposition

/-! ### Register and density lemmas -/

theorem appendBits_eq_iff {a b : ℕ} (X : Bits (a + b)) (u : Bits a) (v : Bits b) :
    X = appendBits u v ↔
      (fun j => X (Fin.castAdd b j)) = u ∧ (fun j => X (Fin.natAdd a j)) = v := by
  constructor
  · rintro rfl
    exact ⟨funext fun j => by simp [appendBits], funext fun j => by simp [appendBits]⟩
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [appendBits, ← h1]
    · simp [appendBits, ← h2]

theorem cqi_basis {a b : ℕ} (p : Bits a) (x : Bits b) :
    classicalQuantumInput p (ketbra (basisVector x)) = ketbra (basisVector (appendBits p x)) := by
  funext X Y
  simp only [classicalQuantumInput, ketbra, basisVector, appendBits_eq_iff]
  by_cases hX : (fun j => X (Fin.castAdd b j)) = p <;>
    by_cases hY : (fun j => Y (Fin.castAdd b j)) = p <;> simp [hX, hY]

theorem ketbra_basis_density {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (ketbra (basisVector a)).PosSemidef ∧ (ketbra (basisVector a)).trace = 1 := by
  constructor
  · have h := Matrix.posSemidef_vecMulVec_self_star (basisVector a)
    convert h using 1
    funext x y
    simp [ketbra, Matrix.vecMulVec_apply, Pi.star_apply]
  · simp [Matrix.trace, ketbra, basisVector]

/-! ### Averages over the measured mint -/

theorem card_object_pos {n : ℕ} (D : FiniteScheme n) : (0 : ℝ) < (D.ground.card : ℝ) := by
  exact_mod_cast D.ground_nonempty.card_pos

theorem card_object {n : ℕ} (D : FiniteScheme n) :
    (Finset.univ : Finset D.Object).card = D.ground.card := by
  simp [FiniteScheme.Object]

theorem mintAverage_mono {n : ℕ} (D : FiniteScheme n) (f g : Bits D.serialBits → D.Object → ℝ)
    (h : ∀ x : D.Object, f (D.invariant x) x ≤ g (D.invariant x) x) :
    D.mintAverage f ≤ D.mintAverage g := by
  unfold FiniteScheme.mintAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.2 (card_object_pos D).le)

theorem mintAverage_affine {n : ℕ} (D : FiniteScheme n) (f : Bits D.serialBits → D.Object → ℝ)
    (c : ℝ) :
    D.mintAverage (fun p x => f p x + (1 - f p x) * c) =
      D.mintAverage f + (1 - D.mintAverage f) * c := by
  unfold FiniteScheme.mintAverage
  have hN := (card_object_pos D).ne'
  have hsum : ∑ x : D.Object, (f (D.invariant x) x + (1 - f (D.invariant x) x) * c) =
      (∑ x : D.Object, f (D.invariant x) x) * (1 - c) + (D.ground.card : ℝ) * c := by
    have : ∀ x : D.Object, f (D.invariant x) x + (1 - f (D.invariant x) x) * c =
        f (D.invariant x) x * (1 - c) + c := fun x => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, card_object,
      nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring

theorem mintAverage_sq_le {n : ℕ} (D : FiniteScheme n) (f : Bits D.serialBits → D.Object → ℝ) :
    (D.mintAverage f) ^ 2 ≤ D.mintAverage (fun p x => f p x ^ 2) := by
  unfold FiniteScheme.mintAverage
  have hN := card_object_pos D
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset D.Object))
    (f := fun x => f (D.invariant x) x)
  rw [card_object] at hcs
  rw [mul_pow, inv_pow]
  calc ((D.ground.card : ℝ) ^ 2)⁻¹ * (∑ x : D.Object, f (D.invariant x) x) ^ 2
      ≤ ((D.ground.card : ℝ) ^ 2)⁻¹ * ((D.ground.card : ℝ) * ∑ x : D.Object, f (D.invariant x) x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (D.ground.card : ℝ)⁻¹ * ∑ x : D.Object, f (D.invariant x) x ^ 2 := by
        field_simp

/-! ### Negligibility lemmas -/

theorem posPoly_mul {q q' : Polynomial ℝ} (hq : PositivePolynomial q) (hq' : PositivePolynomial q') :
    PositivePolynomial (q * q') := fun n => by
  rw [Polynomial.eval_mul]; exact mul_pos (hq n) (hq' n)

theorem posPoly_const_mul {q : Polynomial ℝ} (hq : PositivePolynomial q) (c : ℝ) (hc : 0 < c) :
    PositivePolynomial (Polynomial.C c * q) := fun n => by
  rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_pos hc (hq n)

theorem not_negligible_iff (μ : ℕ → ℝ) :
    ¬ Negligible μ ↔ ∃ q : Polynomial ℝ, PositivePolynomial q ∧
      ∀ N : ℕ, ∃ n ≥ N, 1 / q.eval (n : ℝ) ≤ μ n := by
  unfold Negligible
  constructor
  · intro h
    by_contra h'
    apply h
    intro q hq
    by_contra h''
    apply h'
    refine ⟨q, hq, fun N => ?_⟩
    by_contra h3
    apply h''
    exact ⟨N, fun n hn => by
      by_contra h4
      exact h3 ⟨n, hn, not_lt.1 h4⟩⟩
  · rintro ⟨q, hq, h⟩ h'
    obtain ⟨N, hN⟩ := h' q hq
    obtain ⟨n, hn, hle⟩ := h N
    exact absurd (hN n hn) (not_lt.2 hle)

theorem poly_mul_exp_tendsto (q : Polynomial ℝ) :
    Filter.Tendsto (fun x : ℝ => q.eval x * Real.exp (-x)) Filter.atTop (nhds 0) := by
  have h : ∀ x : ℝ, q.eval x * Real.exp (-x) =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (x ^ k * Real.exp (-x)) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  have : (0 : ℝ) = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * 0 := by simp
  rw [this]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul _

/-- `e^{-n}` is negligible (in the strong form needed below). -/
theorem exp_neg_eventually_lt (q : Polynomial ℝ) (hq : PositivePolynomial q) :
    ∃ N : ℕ, ∀ n ≥ N, Real.exp (-(n : ℝ)) < 1 / q.eval (n : ℝ) := by
  have ht := (poly_mul_exp_tendsto q).comp tendsto_natCast_atTop_atTop
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Function.comp] at h1
  rw [lt_div_iff₀ (hq n)]
  linarith [mul_comm (q.eval (n : ℝ)) (Real.exp (-(n : ℝ)))]

/-! ### The gap is at most one -/

theorem gap_le_one {n : ℕ} (D : FiniteScheme n) : D.gap ≤ 1 := by
  unfold FiniteScheme.gap
  by_cases hb : BddAbove (insert (0 : ℝ) D.nonfixedEigenvalues)
  · have : (0 : ℝ) ≤ sSup (insert 0 D.nonfixedEigenvalues) :=
      le_csSup hb (Set.mem_insert _ _)
    linarith
  · rw [Real.sSup_def, dif_neg (by tauto)]
    norm_num

/-- Under rapid mixing the finite-round error `(1 - Δ)^{2r}` is eventually below `e^{-n}`
and lies in `[0,1]`. -/
theorem mixing_error (D : Scheme) (hRM : D.RapidMixing) :
    ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (1 - (D.data n).gap) ^ (2 * D.rounds n) ∧
      (1 - (D.data n).gap) ^ (2 * D.rounds n) ≤ 1 ∧
      (1 - (D.data n).gap) ^ (2 * D.rounds n) ≤ Real.exp (-(n : ℝ)) := by
  obtain ⟨N, hN⟩ := hRM
  refine ⟨N + 1, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have hr : (1 : ℝ) ≤ D.rounds n := by exact_mod_cast D.rounds_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hgap_pos : 0 < (D.data n).gap := by
    by_contra h
    push Not at h
    nlinarith
  have hgap1 := gap_le_one (D.data n)
  set g := (D.data n).gap
  set r := D.rounds n
  have hb0 : 0 ≤ 1 - g := by linarith
  have hb1 : 1 - g ≤ 1 := by linarith
  refine ⟨pow_nonneg hb0 _, pow_le_one₀ hb0 hb1, ?_⟩
  have hexp : 1 - g ≤ Real.exp (-g) := by
    have := Real.add_one_le_exp (-g); linarith
  calc (1 - g) ^ (2 * r) ≤ Real.exp (-g) ^ (2 * r) := pow_le_pow_left₀ hb0 hexp _
    _ = Real.exp (-(g * (2 * r : ℕ))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (-(n : ℝ)) := by
        apply Real.exp_le_exp.2
        push_cast
        nlinarith

/-! ### The two key inequalities -/

theorem density_run {i o : ℕ → ℕ} (B : QPT i o) (n : ℕ) (a : Bits (i n)) :
    (B.run n (ketbra (basisVector a))).PosSemidef ∧ (B.run n (ketbra (basisVector a))).trace = 1 :=
  Infra.circuit_run_density (B.circuit n) _ (ketbra_basis_density a).1 (ketbra_basis_density a).2

/-- Running a preparer twice: `win^M ≥ adv²` whenever `adv ≥ 0`. -/
theorem double_bound (D : Scheme) (B : D.Preparer) (A : D.Forger)
    (hA : ∀ n (a : Bits ((D.data n).serialBits + n)),
      A.run n (ketbra (basisVector a)) =
        kronSplit (B.run n (ketbra (basisVector a))) (B.run n (ketbra (basisVector a))))
    (n : ℕ) (hpos : 0 ≤ D.preparationAdvantage B n) :
    D.preparationAdvantage B n ^ 2 ≤ D.winMeasured A n := by
  set σ : Bits (D.data n).serialBits → (D.data n).Object → Matrix (Bits n) (Bits n) ℂ :=
    fun p x => B.run n (ketbra (basisVector (appendBits p x.val))) with hσ
  have hwin : D.winMeasured A n = (D.data n).mintAverage
      (fun p x => ((D.data n).acceptance p (D.rounds n) (σ p x)) ^ 2) := by
    unfold Scheme.winMeasured
    congr 1; funext p x
    rw [cqi_basis, hA, sq]
    have hd := density_run B n (appendBits p x.val)
    exact ((Infra.joint_acceptance_facts (D.data n) p (D.rounds n)).2 _ _ hd.1.1 hd.1.1)
  have hacc : D.preparationAdvantage B n ≤ (D.data n).mintAverage
      (fun p x => (D.data n).acceptance p (D.rounds n) (σ p x)) := by
    unfold Scheme.preparationAdvantage
    apply mintAverage_mono
    intro x
    have hd := density_run B n (appendBits ((D.data n).invariant x) x.val)
    exact (acceptance_vs_accepted_weight (D.data n) _ (D.rounds n) (D.rounds_pos n) _
      hd.1 hd.2).1
  rw [hwin]
  calc D.preparationAdvantage B n ^ 2
      ≤ ((D.data n).mintAverage
          (fun p x => (D.data n).acceptance p (D.rounds n) (σ p x))) ^ 2 :=
        pow_le_pow_left₀ hpos hacc 2
    _ ≤ _ := mintAverage_sq_le _ _

/-- Keeping one register of a measure-first forger: `win^M ≤ adv + (1 - adv)(1-Δ)^{2r}`. -/
theorem marginal_bound (D : Scheme) (A : D.Forger) (B : D.Preparer)
    (hB : ∀ n (ρ : Matrix (Bits ((D.data n).serialBits + n)) (Bits ((D.data n).serialBits + n)) ℂ),
      B.run n ρ = firstMarginal (A.run n ρ)) (n : ℕ) :
    D.winMeasured A n ≤ D.preparationAdvantage B n +
      (1 - D.preparationAdvantage B n) * (1 - (D.data n).gap) ^ (2 * D.rounds n) := by
  unfold Scheme.preparationAdvantage
  rw [← mintAverage_affine]
  unfold Scheme.winMeasured
  apply mintAverage_mono
  intro x
  set p := (D.data n).invariant x
  rw [cqi_basis]
  have hdA := density_run A n (appendBits p x.val)
  have hdB := density_run B n (appendBits p x.val)
  have h1 := ((Infra.joint_acceptance_facts (D.data n) p (D.rounds n)).1 _ hdA.1).2
  rw [← hB] at h1
  have h2 := (acceptance_vs_accepted_weight (D.data n) p (D.rounds n) (D.rounds_pos n) _
      hdB.1 hdB.2).2
  exact h1.trans h2

end InvariantMoneySecurity.Decomposition.MF65

open InvariantMoneySecurity.Decomposition InvariantMoneySecurity.Decomposition.MF65 in
theorem solution (D : Scheme) :
    (¬ D.Preparation → D.MeasureFirstFailure) ∧
    (D.RapidMixing → (D.MeasureFirstFailure ↔ ¬ D.Preparation)) := by
  -- unconditional direction: run a successful preparer twice
  have hdir1 : ¬ D.Preparation → D.MeasureFirstFailure := by
    intro hP
    unfold Scheme.Preparation at hP
    push Not at hP
    obtain ⟨B, hB⟩ := hP
    obtain ⟨q, hq, hio⟩ := (not_negligible_iff _).1 hB
    obtain ⟨A, hA⟩ := Infra.qpt_double B
    refine ⟨A, (not_negligible_iff _).2 ⟨q * q, posPoly_mul hq hq, fun N => ?_⟩⟩
    obtain ⟨n, hn, hle⟩ := hio N
    have hqn := hq n
    have hpos : 0 ≤ D.preparationAdvantage B n := le_trans (by positivity) hle
    refine ⟨n, hn, ?_⟩
    have h2 := double_bound D B A hA n hpos
    rw [Polynomial.eval_mul]
    calc 1 / (q.eval (n : ℝ) * q.eval (n : ℝ)) = (1 / q.eval (n : ℝ)) ^ 2 := by ring
      _ ≤ D.preparationAdvantage B n ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ ≤ _ := h2
  refine ⟨hdir1, fun hRM => ⟨fun hMF hP => ?_, hdir1⟩⟩
  -- rapid mixing direction: a winning measure-first forger breaks preparation
  obtain ⟨A, hA⟩ := hMF
  obtain ⟨B, hB⟩ := Infra.qpt_marginal (o := fun n => n) A
  apply hA
  intro q hq
  have h2q := posPoly_const_mul hq 2 (by norm_num)
  obtain ⟨N1, hN1⟩ := hP B _ h2q
  obtain ⟨N2, hN2⟩ := exp_neg_eventually_lt _ h2q
  obtain ⟨N3, hN3⟩ := mixing_error D hRM
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hqn := hq n
  have e1 := hN1 n (le_of_max_le_left hn)
  have e2 := hN2 n (le_of_max_le_left (le_of_max_le_right hn))
  obtain ⟨c0, c1, c2⟩ := hN3 n (le_of_max_le_right (le_of_max_le_right hn))
  have hm := marginal_bound D A B hB n
  set a := D.preparationAdvantage B n
  set c := (1 - (D.data n).gap) ^ (2 * D.rounds n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at e1 e2
  have hhalf : 1 / (2 * q.eval (n : ℝ)) = (1 / q.eval (n : ℝ)) / 2 := by
    field_simp
  rw [hhalf] at e1 e2
  have hac : a * (1 - c) < (1 / q.eval (n : ℝ)) / 2 := by
    rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · have : 0 < (1 / q.eval (n : ℝ)) / 2 := by positivity
      nlinarith
  have : D.winMeasured A n ≤ a * (1 - c) + c := by nlinarith
  linarith
