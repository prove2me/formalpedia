-- Prove2me | solution 1 for QKD.GLLP.phaseBitGapFailure_le_coin_deviations
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:13:12.926328+00:00
-- url     : https://prove2.me/submissions/1156ea61-3ec3-453e-9ed5-860b10139419

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms Finset

open scoped ComplexOrder

noncomputable section

/-- A sum over pairs of bit strings of a product over sites factors site by site. -/
theorem sum_pair_prod {n : ℕ} (f : Fin n → Bool → Bool → ℂ) :
    ∑ uv : Qubits n × Qubits n, ∏ i : Fin n, f i (uv.1 i) (uv.2 i)
      = ∏ i : Fin n, ∑ ab : Bool × Bool, f i ab.1 ab.2 := by
  classical
  have hequiv := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool))
    (fun w : Fin n → Bool × Bool => ∏ i : Fin n, f i (w i).1 (w i).2)
    (fun uv : Qubits n × Qubits n => ∏ i : Fin n, f i (uv.1 i) (uv.2 i))
    (fun w => by simp [Equiv.arrowProdEquivProdArrow])
  rw [← hequiv, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Bool × Bool)))
      (fun (i : Fin n) (ab : Bool × Bool) => f i ab.1 ab.2)]

/-- One-site Bell amplitude: the `(x,y)`,`(b,p)` factor of `bellChange`. -/
def bell1 (x y b p : Bool) : ℂ :=
  if y = Bool.xor x b then (if x && p then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ)) else 0

/-- One-site factor of the coin-controlled Hadamard. -/
def ch1 (c x u : Bool) : ℂ := if c then hadamard x u else (if x = u then 1 else 0)

theorem bell1_conj (x y b p : Bool) : (starRingEnd ℂ) (bell1 x y b p) = bell1 x y b p := by
  unfold bell1
  split <;> [skip; simp]
  split <;> simp

/-- The heart of the Bell-basis action: at one site, the controlled Hadamard exchanges the
bit-error and phase-error labels when the coin is set, at the cost of a sign. -/
theorem persite (b p c u v : Bool) :
    ∑ xy : Bool × Bool, bell1 xy.1 xy.2 b p * ch1 c xy.1 u * ch1 c xy.2 v
      = (if c && b && p then -1 else 1)
        * bell1 u v (if c then p else b) (if c then b else p) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    simp
  cases c <;> cases b <;> cases p <;> cases u <;> cases v <;>
    simp [bell1, ch1, hadamard, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    field_simp <;>
    first
      | linear_combination (-2 : ℂ) * h2
      | linear_combination (2 : ℂ) * h2
      | linear_combination h2
      | linear_combination (-1 : ℂ) * h2
      | ring

open scoped Matrix Kronecker

namespace QAlgorithms.Papers.Independent.Intake100.P99

/-- Exchange the bit-error and phase-error labels at exactly the sites whose coin is set. -/
def bellSwap {n : ℕ} (c : Qubits n) (bp : PairBits n) : PairBits n :=
  (fun i => if c i then bp.2 i else bp.1 i, fun i => if c i then bp.1 i else bp.2 i)

/-- The sign picked up by the Bell label under `bellSwap`. -/
def coinSwapSign {n : ℕ} (z : PairCoinBits n) : ℂ :=
  ∏ i : Fin n, (if z.2 i && z.1.1 i && z.1.2 i then (-1 : ℂ) else 1)

theorem bellChange_apply {n : ℕ} (uv bp : PairBits n) :
    bellChange n uv bp = ∏ i : Fin n, bell1 (uv.1 i) (uv.2 i) (bp.1 i) (bp.2 i) := by
  simp [bellChange, bell1]

theorem ctrlH_apply {n : ℕ} (x y : PairCoinBits n) :
    controlledBilateralHadamard n x y
      = if x.2 = y.2 then
          ∏ i : Fin n, ch1 (x.2 i) (x.1.1 i) (y.1.1 i) * ch1 (x.2 i) (x.1.2 i) (y.1.2 i)
        else 0 := by
  simp [controlledBilateralHadamard, ch1]

/-- **The Bell-basis action of the coin-controlled bilateral Hadamard.** -/
theorem bell_ctrlH_entry {n : ℕ} (z w : PairCoinBits n) :
    (((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        * controlledBilateralHadamard n) z w
      = coinSwapSign z
        * ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ (bellSwap z.2 z.1, z.2) w := by
  classical
  rw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ m1 : PairBits n,
      ∑ m2 : Qubits n,
        ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ z (m1, m2)
          * controlledBilateralHadamard n (m1, m2) w
        = (starRingEnd ℂ) (bellChange n m1 z.1) * controlledBilateralHadamard n (m1, z.2) w := by
    intro m1
    rw [Finset.sum_eq_single z.2]
    · simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply]
    · intro m2 _ hne
      rw [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply_ne hne]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  by_cases hc : z.2 = w.2
  · have hrhs : ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        (bellSwap z.2 z.1, z.2) w = (starRingEnd ℂ) (bellChange n w.1 (bellSwap z.2 z.1)) := by
      rw [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply,
        if_pos hc.symm, mul_one]
      rfl
    rw [hrhs]
    simp only [ctrlH_apply, if_pos hc, bellChange_apply, map_prod, bell1_conj]
    have hmerge : ∀ m1 : PairBits n,
        (∏ i : Fin n, bell1 (m1.1 i) (m1.2 i) (z.1.1 i) (z.1.2 i))
          * ∏ i : Fin n, ch1 (z.2 i) (m1.1 i) (w.1.1 i) * ch1 (z.2 i) (m1.2 i) (w.1.2 i)
        = ∏ i : Fin n, (bell1 (m1.1 i) (m1.2 i) (z.1.1 i) (z.1.2 i)
            * ch1 (z.2 i) (m1.1 i) (w.1.1 i) * ch1 (z.2 i) (m1.2 i) (w.1.2 i)) := by
      intro m1; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
    simp only [hmerge]
    rw [sum_pair_prod (fun i x y => bell1 x y (z.1.1 i) (z.1.2 i)
      * ch1 (z.2 i) x (w.1.1 i) * ch1 (z.2 i) y (w.1.2 i))]
    simp only [persite]
    rw [Finset.prod_mul_distrib]
    rfl
  · simp only [ctrlH_apply, if_neg hc, mul_zero, Finset.sum_const_zero]
    rw [Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply_ne (fun h => hc h.symm)]
    simp


theorem coinSwapSign_conj {n : ℕ} (z : PairCoinBits n) :
    (starRingEnd ℂ) (coinSwapSign z) = coinSwapSign z := by
  simp only [coinSwapSign, map_prod]
  exact Finset.prod_congr rfl fun i _ => by split <;> simp

theorem coinSwapSign_star {n : ℕ} (z : PairCoinBits n) :
    star (coinSwapSign z) = coinSwapSign z := coinSwapSign_conj z

theorem coinSwapSign_mul_self {n : ℕ} (z : PairCoinBits n) :
    coinSwapSign z * coinSwapSign z = 1 := by
  simp only [coinSwapSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split <;> norm_num

/-- `bellSwap` is an involution. -/
theorem bellSwap_involutive {n : ℕ} (c : Qubits n) (bp : PairBits n) :
    bellSwap c (bellSwap c bp) = bp := by
  unfold bellSwap
  ext i <;> [skip; skip] <;> by_cases h : c i <;> simp [h]

/-- **Probability transfer.** The outcome probabilities of a Bell measurement made after the
coin-controlled bilateral Hadamards are those of a Bell measurement made before it, read at the
label whose bit- and phase-error strings have been exchanged at the set coins. -/
theorem densityProb_bell_ctrlH {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (z : PairCoinBits n) :
    densityProb (((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        * controlledBilateralHadamard n * rho * (controlledBilateralHadamard n)ᴴ
        * ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))) z
      = densityProb (((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ * rho
          * ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))) (bellSwap z.2 z.1, z.2) := by
  classical
  set B := ((bellChange n) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) with hB
  set H := controlledBilateralHadamard n with hH
  set z' : PairCoinBits n := (bellSwap z.2 z.1, z.2) with hz'
  have hassoc : Bᴴ * H * rho * Hᴴ * B = (Bᴴ * H) * rho * (Bᴴ * H)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc]
  have hentry : ∀ w, (Bᴴ * H) z w = coinSwapSign z * Bᴴ z' w := fun w =>
    bell_ctrlH_entry z w
  unfold densityProb
  rw [hassoc, Matrix.mul_apply]
  have hstep : ∀ w' : PairCoinBits n,
      ((Bᴴ * H) * rho) z w' * ((Bᴴ * H)ᴴ) w' z
        = (coinSwapSign z * star (coinSwapSign z))
          * ((Bᴴ * rho) z' w' * B w' z') := by
    intro w'
    have e1 : ((Bᴴ * H) * rho) z w' = coinSwapSign z * ((Bᴴ * rho) z' w') := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hentry w]; ring
    have e2 : ((Bᴴ * H)ᴴ) w' z = star (coinSwapSign z) * B w' z' := by
      rw [Matrix.conjTranspose_apply, hentry w', star_mul', Matrix.conjTranspose_apply, star_star]
    rw [e1, e2]; ring
  simp only [hstep, coinSwapSign_star]
  rw [← Finset.mul_sum, coinSwapSign_mul_self, one_mul, ← Matrix.mul_apply]

/-- **GLLP's decomposition of the phase--bit gap, eqs. (13)--(17), in counting form.**
Exchanging the error labels at the set coins changes the gap between the phase-error and
bit-error counts by exactly the difference of the two coin-weight deviations: the gap equals
`|p xor c| - |b xor c|`.  This is the CNOT change of basis of eq. (16), as an identity about
Hamming weights. -/
theorem weight_gap_bellSwap {n : ℕ} (c : Qubits n) (bp : PairBits n) :
    ((hammingWeight (bellSwap c bp).2 : ℤ) - (hammingWeight (bellSwap c bp).1 : ℤ))
      = ((hammingWeight (fun i => Bool.xor (bp.2 i) (c i)) : ℤ)
          - (hammingWeight (fun i => Bool.xor (bp.1 i) (c i)) : ℤ)) := by
  classical
  have key : ∀ x : Qubits n,
      (hammingWeight (fun i => if c i then x i else false) : ℤ)
        + (hammingWeight (fun i => if c i then false else x i) : ℤ)
        = (hammingWeight x : ℤ) := by
    intro x
    unfold hammingWeight
    have h1 : (Finset.univ.filter fun i => (if c i then x i else false) = true)
        = Finset.univ.filter fun i => c i = true ∧ x i = true := by
      ext i; by_cases h : c i <;> simp [h]
    have h2 : (Finset.univ.filter fun i => (if c i then false else x i) = true)
        = Finset.univ.filter fun i => ¬ (c i = true) ∧ x i = true := by
      ext i; by_cases h : c i <;> simp [h]
    rw [h1, h2]
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin n => x i = true) (fun i => c i = true)
    have e1 : (Finset.univ.filter fun i : Fin n => c i = true ∧ x i = true)
        = (Finset.univ.filter fun i : Fin n => x i = true).filter (fun i => c i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; all_goals tauto
    have e2 : (Finset.univ.filter fun i : Fin n => ¬ (c i = true) ∧ x i = true)
        = (Finset.univ.filter fun i : Fin n => x i = true).filter (fun i => ¬ (c i = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; all_goals tauto
    rw [e1, e2]
    exact_mod_cast this
  have hxor : ∀ x : Qubits n,
      (hammingWeight (fun i => Bool.xor (x i) (c i)) : ℤ)
        = (hammingWeight (fun i => if c i then !x i else false) : ℤ)
          + (hammingWeight (fun i => if c i then false else x i) : ℤ) := by
    intro x
    rw [← key (fun i => Bool.xor (x i) (c i))]
    congr 2 <;> [skip; skip] <;> unfold hammingWeight <;> congr 1 <;> ext i <;>
      by_cases h : c i <;> simp [h, Bool.xor_comm]
  have hneg : ∀ x : Qubits n,
      (hammingWeight (fun i => if c i then !x i else false) : ℤ)
        = (hammingWeight (fun i => if c i then true else false) : ℤ)
          - (hammingWeight (fun i => if c i then x i else false) : ℤ) := by
    intro x
    have hsplit := key (fun i => if c i then true else false)
    unfold hammingWeight
    have h1 : (Finset.univ.filter fun i => (if c i then !x i else false) = true)
        = Finset.univ.filter fun i => c i = true ∧ ¬ (x i = true) := by
      ext i; by_cases h : c i <;> simp [h]
    have h2 : (Finset.univ.filter fun i => (if c i then x i else false) = true)
        = Finset.univ.filter fun i => c i = true ∧ x i = true := by
      ext i; by_cases h : c i <;> simp [h]
    have h3 : (Finset.univ.filter fun i => (if c i then true else false) = true)
        = Finset.univ.filter fun i : Fin n => c i = true := by
      ext i; by_cases h : c i <;> simp [h]
    rw [h1, h2, h3]
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin n => c i = true) (fun i => x i = true)
    have e1 : (Finset.univ.filter fun i : Fin n => c i = true ∧ x i = true)
        = (Finset.univ.filter fun i : Fin n => c i = true).filter (fun i => x i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; all_goals tauto
    have e2 : (Finset.univ.filter fun i : Fin n => c i = true ∧ ¬ (x i = true))
        = (Finset.univ.filter fun i : Fin n => c i = true).filter (fun i => ¬ (x i = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; all_goals tauto
    rw [e1, e2]
    omega
  have hb : (hammingWeight (bellSwap c bp).1 : ℤ)
      = (hammingWeight (fun i => if c i then bp.2 i else false) : ℤ)
        + (hammingWeight (fun i => if c i then false else bp.1 i) : ℤ) := by
    rw [← key (bellSwap c bp).1]
    congr 2 <;> unfold hammingWeight <;> congr 1 <;> ext i <;>
      by_cases h : c i <;> simp [bellSwap, h]
  have hp : (hammingWeight (bellSwap c bp).2 : ℤ)
      = (hammingWeight (fun i => if c i then bp.1 i else false) : ℤ)
        + (hammingWeight (fun i => if c i then false else bp.2 i) : ℤ) := by
    rw [← key (bellSwap c bp).2]
    congr 2 <;> unfold hammingWeight <;> congr 1 <;> ext i <;>
      by_cases h : c i <;> simp [bellSwap, h]
  rw [hb, hp, hxor bp.1, hxor bp.2, hneg bp.1, hneg bp.2]
  ring


attribute [local instance] Classical.propDecidable

/-- The same transfer, spelled with `Matrix.kronecker`. -/
theorem densityProb_bell_ctrlH' {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (z : PairCoinBits n) :
    densityProb ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        * controlledBilateralHadamard n * rho * (controlledBilateralHadamard n)ᴴ
        * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ)) z
      = densityProb ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
          * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (bellSwap z.2 z.1, z.2) :=
  densityProb_bell_ctrlH rho z

/-- The relabelling as a permutation of the measurement outcomes. -/
def bellSwapPerm {n : ℕ} : Equiv.Perm (PairCoinBits n) :=
  Function.Involutive.toPerm (fun z => (bellSwap z.2 z.1, z.2)) (fun z => by
    have := bellSwap_involutive z.2 z.1
    simp only [this])

@[simp] theorem bellSwapPerm_apply {n : ℕ} (z : PairCoinBits n) :
    bellSwapPerm z = (bellSwap z.2 z.1, z.2) := rfl

theorem bellSwapPerm_involutive {n : ℕ} (z : PairCoinBits n) :
    bellSwapPerm (bellSwapPerm z) = z := by
  have := bellSwap_involutive z.2 z.1
  simp only [bellSwapPerm_apply, this]

/-- **GLLP Lemma 2 reduces to two applications of Lemma 1.** -/
theorem phaseBitGapFailure_le_coin_deviations {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (hrho : IsDensityMatrix rho)
    (delta epsilon : ℝ) :
    phaseBitGapFailure rho delta epsilon
      ≤ densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)|)
        + densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)|) := by
  classical
  set sigma := (Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
      * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ) with hsig
  have hsigpsd : sigma.PosSemidef := by
    rw [hsig]
    exact hrho.1.conjTranspose_mul_mul_same _
  have hnonneg : ∀ z, 0 ≤ densityProb sigma z := by
    intro z
    have h : (0 : ℂ) ≤ sigma z z := hsigpsd.diag_nonneg
    simpa [densityProb] using (Complex.le_def.mp h).1
  set G : PairCoinBits n → ℝ := fun w =>
    if 2 * (entropyGap delta + epsilon)
        ≤ |(hammingWeight w.1.2 : ℝ) / (n : ℝ) - (hammingWeight w.1.1 : ℝ) / (n : ℝ)|
      then densityProb sigma (bellSwap w.2 w.1, w.2) else 0 with hG
  have hdef : phaseBitGapFailure rho delta epsilon = ∑ w : PairCoinBits n, G w := by
    rw [hG, hsig]
    unfold phaseBitGapFailure densityEvent
    exact Finset.sum_congr rfl fun w _ => by
      rw [densityProb_bell_ctrlH' rho w]
  have hreindex : ∑ w : PairCoinBits n, G w
      = ∑ z : PairCoinBits n,
        (if 2 * (entropyGap delta + epsilon)
            ≤ |(hammingWeight (bellSwap z.2 z.1).2 : ℝ) / (n : ℝ)
                - (hammingWeight (bellSwap z.2 z.1).1 : ℝ) / (n : ℝ)|
          then densityProb sigma z else 0) := by
    rw [← Equiv.sum_comp bellSwapPerm G]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hG]
    simp only [bellSwapPerm_apply]
    rw [bellSwap_involutive]
    rfl
  rw [hdef, hreindex]
  unfold densityEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hP : 2 * (entropyGap delta + epsilon)
      ≤ |(hammingWeight (bellSwap z.2 z.1).2 : ℝ) / (n : ℝ)
          - (hammingWeight (bellSwap z.2 z.1).1 : ℝ) / (n : ℝ)|
  · rw [if_pos hP]
    set A1 : ℝ := |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)| with hA1
    set A2 : ℝ := |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)| with hA2
    have hz := hnonneg z
    have hor : (n : ℝ) * (entropyGap delta + epsilon) ≤ A1
        ∨ (n : ℝ) * (entropyGap delta + epsilon) ≤ A2 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · left; subst hn; simp [hA1]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hgap : ((hammingWeight (bellSwap z.2 z.1).2 : ℝ)
            - (hammingWeight (bellSwap z.2 z.1).1 : ℝ))
          = ((hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)
              - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)) := by
        exact_mod_cast weight_gap_bellSwap z.2 z.1
      have hnum : |(hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)
            - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)| ≤ A1 + A2 := by
        rw [hA1, hA2]
        have : ((hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)
              - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ))
            = ((n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ))
              - ((n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)) := by
          ring
        rw [this]
        exact abs_sub _ _
      have hsplit : |(hammingWeight (bellSwap z.2 z.1).2 : ℝ) / (n : ℝ)
            - (hammingWeight (bellSwap z.2 z.1).1 : ℝ) / (n : ℝ)| ≤ (A1 + A2) / (n : ℝ) := by
        rw [div_sub_div_same, hgap, abs_div, abs_of_pos hnR]
        gcongr
      have hfin : 2 * (entropyGap delta + epsilon) ≤ (A1 + A2) / (n : ℝ) := le_trans hP hsplit
      rw [le_div_iff₀ hnR] at hfin
      nlinarith [hfin, h1, h2]
    rcases hor with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  · rw [if_neg hP]
    have hz := hnonneg z
    split_ifs <;> linarith

end QAlgorithms.Papers.Independent.Intake100.P99

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open scoped Matrix Kronecker ComplexOrder

attribute [local instance] Classical.propDecidable

theorem solution {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (hrho : IsDensityMatrix rho)
    (delta epsilon : ℝ) :
    phaseBitGapFailure rho delta epsilon
      ≤ densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)|)
        + densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)|) :=
  QAlgorithms.Papers.Independent.Intake100.P99.phaseBitGapFailure_le_coin_deviations rho hrho delta epsilon

end
