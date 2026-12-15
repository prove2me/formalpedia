-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P30.postselectionState
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T01:07:08.295112+00:00
-- url     : https://prove2.me/submissions/10e6d4a5-3bea-4ef3-9335-ff495bf277b8

import Definitions.hex_82.hex_42.Def_QAlgorithms_Papers_Independent_Intakethird100_P30

open QAlgorithms
open QAlgorithms.Papers
open QAlgorithms.Papers.Independent
open QAlgorithms.Papers.Independent.Intakethird100
open QAlgorithms.Papers.Independent.Intakethird100.P30

noncomputable section


open scoped BigOperators Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J K L A B : Type}

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [Fintype A] [Fintype B]

namespace P30aux

def ind2 (x : Bool × Bool) : ℝ := if x.1 = x.2 then 1 else 0
def ind2' (x y : Bool × Bool) : ℝ := if x = y then 1 else 0

lemma sqrt2_inv_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma bell_apply (p : Bool × Bool) :
    sixStateBellPair p = if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  unfold sixStateBellPair maxEntangled
  simp [funext_iff]

lemma pure_apply (u v : Bool × Bool) :
    pureDensity sixStateBellPair u v = ((1 / 2 * ind2 u * ind2 v : ℝ) : ℂ) := by
  unfold pureDensity
  simp only [Matrix.of_apply]
  rw [bell_apply, bell_apply]
  unfold ind2
  by_cases hu : u.1 = u.2 <;> by_cases hv : v.1 = v.2 <;> simp only [hu, hv, if_true, if_false]
  · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, sqrt2_inv_mul]; norm_num
  all_goals simp

lemma sixState_apply (Q : ℝ) (x y : Bool × Bool) :
    sixState Q x y = (((1 - 2 * Q) / 2 * ind2 x * ind2 y + Q / 2 * ind2' x y : ℝ) : ℂ) := by
  unfold sixState
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pure_apply]
  unfold ind2 ind2'
  split_ifs <;> simp <;> ring

end P30aux

namespace P30aux

def rD (Q : ℝ) (x : Bool × Bool) : ℝ :=
  (1 - 2 * Q) / 2 * ind2 x * ind2 x + Q / 2 * ind2' x x

lemma sixState_diag (Q : ℝ) (x : Bool × Bool) : sixState Q x x = ((rD Q x : ℝ) : ℂ) := by
  rw [sixState_apply]; rfl

lemma rD_sum_fst (Q : ℝ) (b : Bool) : ∑ x : Bool, rD Q (x, b) = 1 / 2 := by
  cases b <;> simp [rD, ind2, ind2', Fintype.sum_bool] <;> ring

lemma rD_sum_all (Q : ℝ) : ∑ x : Bool × Bool, rD Q x = 1 := by
  simp [rD, ind2, ind2', Fintype.sum_prod_type, Fintype.sum_bool]; ring

lemma sum_sixState_diag (Q : ℝ) : ∑ x : Bool × Bool, sixState Q x x = 1 := by
  simp only [sixState_diag]
  rw [← Complex.ofReal_sum, rD_sum_all]; simp

lemma sum_pair_prod {R : Type} [CommSemiring R] (I : Type) [Fintype I] (F : I → Bool × Bool → R) :
    ∑ p : (I → Bool) × (I → Bool), ∏ i, F i (p.1 i, p.2 i) = ∏ i, ∑ x : Bool × Bool, F i x := by
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool))
    (fun x => ∏ i, F i (x i)) (fun p => ∏ i, F i (p.1 i, p.2 i)) (fun x => rfl)).symm

def gv (c d : ℝ) : Option (Bool × Bool) → Bool × Bool → ℂ
  | none, x => ((Real.sqrt c * ind2 x : ℝ) : ℂ)
  | some y, x => ((Real.sqrt d * ind2' x y : ℝ) : ℂ)

lemma gv_sum (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (x y : Bool × Bool) :
    ∑ t, conj (gv c d t x) * gv c d t y = ((c * ind2 x * ind2 y + d * ind2' x y : ℝ) : ℂ) := by
  rw [Fintype.sum_option]
  simp only [gv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
    simp [ind2, ind2', Fintype.sum_prod_type, Fintype.sum_bool, Real.mul_self_sqrt hc,
      Real.mul_self_sqrt hd] <;> ring_nf

def gram (I : Type) [Fintype I] (c d : ℝ) :
    Matrix (I → Option (Bool × Bool)) ((I → Bool) × (I → Bool)) ℂ :=
  fun J p => ∏ i, gv c d (J i) (p.1 i, p.2 i)

lemma sixStateCopies_eq_gram (I : Type) [Fintype I] (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) :
    sixStateCopies I Q = (gram I ((1 - 2 * Q) / 2) (Q / 2))ᴴ * gram I ((1 - 2 * Q) / 2) (Q / 2) := by
  have hc : 0 ≤ (1 - 2 * Q) / 2 := by linarith
  have hd : 0 ≤ Q / 2 := by linarith
  ext p q
  have h1 : sixStateCopies I Q p q = ∏ i, ∑ t, conj (gv ((1 - 2 * Q) / 2) (Q / 2) t (p.1 i, p.2 i)) * gv ((1 - 2 * Q) / 2) (Q / 2) t (q.1 i, q.2 i) := by
    simp only [sixStateCopies]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gv_sum _ _ hc hd, sixState_apply]
  rw [h1, Fintype.prod_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Matrix.conjTranspose_apply, gram, Complex.star_def, map_prod, Finset.prod_mul_distrib]

lemma sixStateCopies_psd (I : Type) [Fintype I] (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) :
    (sixStateCopies I Q).PosSemidef := by
  rw [sixStateCopies_eq_gram I Q hQ0 hQ1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma sixStateCopies_diag (I : Type) [Fintype I] (Q : ℝ) (p : (I → Bool) × (I → Bool)) :
    sixStateCopies I Q p p = ((∏ i, rD Q (p.1 i, p.2 i) : ℝ) : ℂ) := by
  simp only [sixStateCopies]
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => sixState_diag _ _

lemma trace_sixStateCopies (I : Type) [Fintype I] (Q : ℝ) :
    Matrix.trace (sixStateCopies I Q) = ∏ i : I, ∑ x : Bool × Bool, sixState Q x x := by
  have h := sum_pair_prod I (fun _ (x : Bool × Bool) => sixState Q x x)
  simp only [Matrix.trace, Matrix.diag, sixStateCopies]
  exact h

lemma acceptanceMass_eq {K : Type} [Fintype K] {I : Type} [Fintype I] (C : K → (I → Bool))
    (Q : ℝ) : acceptanceMass C Q = (Fintype.card K : ℝ) / 2 ^ Fintype.card I := by
  unfold acceptanceMass
  simp only [sixStateCopies_diag, Complex.ofReal_re]
  rw [Finset.sum_comm]
  have hk : ∀ k : K, ∑ a : I → Bool, ∏ i, rD Q (a i, C k i) = (1 / 2) ^ Fintype.card I := by
    intro k
    rw [show (∑ a : I → Bool, ∏ i, rD Q (a i, C k i)) = ∏ i, ∑ j : Bool, rD Q (j, C k i) from
      (Fintype.prod_sum (fun i j => rD Q (j, C k i))).symm]
    simp only [rD_sum_fst]
    simp
  simp only [hk]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div_pow]
  ring

lemma F_apply {K : Type} [Fintype K] {I : Type} [Fintype I] (C : K → (I → Bool)) (a : I → Bool)
    (k : K) (q : (I → Bool) × (I → Bool)) :
    Matrix.kronecker (1 : Matrix (I → Bool) (I → Bool) ℂ) (codeKraus C) (a, k) q =
      if q = (a, C k) then 1 else 0 := by
  obtain ⟨b, w⟩ := q
  by_cases h1 : b = a <;> by_cases h2 : w = C k <;> simp_all [Matrix.kronecker_apply, codeKraus, Matrix.one_apply, eq_comm]

lemma bobState_diag {K : Type} [Fintype K] {I : Type} [Fintype I] (C : K → (I → Bool)) (Q : ℝ)
    (a : I → Bool) (k : K) :
    bobState C Q (a, k) (a, k) = sixStateCopies I Q (a, C k) (a, C k) := by
  simp only [bobState]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F_apply, Complex.star_def]
  simp [ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, apply_ite (starRingEnd ℂ)]

lemma trace_bobState {K : Type} [Fintype K] {I : Type} [Fintype I] (C : K → (I → Bool)) (Q : ℝ) :
    (bobState C Q).trace = ((acceptanceMass C Q : ℝ) : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, bobState_diag]
  unfold acceptanceMass
  simp only [sixStateCopies_diag, Complex.ofReal_re, Complex.ofReal_sum]

lemma bobState_psd {K : Type} [Fintype K] {I : Type} [Fintype I] (C : K → (I → Bool)) (Q : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) : (bobState C Q).PosSemidef := by
  unfold bobState
  exact Matrix.PosSemidef.mul_mul_conjTranspose_same (sixStateCopies_psd I Q hQ0 hQ1) _

end P30aux

/-- PDF pp.2–3, (1)–(2): actual filtering, positive acceptance mass m/2^n,
and the complete conditional joint law, rather than only a yes/no event. -/
theorem solution {n : ℕ} (hn : 1 ≤ n) [Nonempty K]
    (C : K → Qubits n) (hC : Function.Injective C) (Q : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) :
    IsDensityMatrix (sixStateCopies (Fin n) Q) ∧ (bobState C Q).PosSemidef ∧
    (bobState C Q).trace = ((Fintype.card K : ℂ) / 2 ^ n) ∧
    acceptanceMass C Q = (Fintype.card K : ℝ) / 2 ^ n ∧
    0 < acceptanceMass C Q ∧
    ∀ (a : Qubits n) (k : K),
      diagonalLaw (bobState C Q) a k =
        (sixStateCopies (Fin n) Q (a, C k) (a, C k)).re / acceptanceMass C Q := by
  have hacc : acceptanceMass C Q = (Fintype.card K : ℝ) / 2 ^ n := by
    rw [P30aux.acceptanceMass_eq, Fintype.card_fin]
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hsum : ∏ i : Fin n, ∑ x : Bool × Bool, sixState Q x x = 1 := by
    simp [P30aux.sum_sixState_diag]
  have htr : ((acceptanceMass C Q : ℝ) : ℂ) = (Fintype.card K : ℂ) / 2 ^ n := by
    rw [hacc]; simp
  refine ⟨⟨P30aux.sixStateCopies_psd (Fin n) Q hQ0 hQ1, ?_⟩, P30aux.bobState_psd C Q hQ0 hQ1,
    ?_, hacc, ?_, ?_⟩
  · convert (P30aux.trace_sixStateCopies (Fin n) Q).trans hsum
  · convert (P30aux.trace_bobState C Q).trans htr
  · rw [hacc]
    exact div_pos hK (by positivity)
  · intro a k
    unfold diagonalLaw
    have h0 : (bobState C Q).trace.re = ((acceptanceMass C Q : ℝ) : ℂ).re := by
      convert congrArg Complex.re (P30aux.trace_bobState C Q)
    rw [P30aux.bobState_diag, h0, Complex.ofReal_re]

end
