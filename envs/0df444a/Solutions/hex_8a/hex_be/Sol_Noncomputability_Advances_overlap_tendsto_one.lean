-- Prove2me | solution 1 for Noncomputability.Advances.overlap_tendsto_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:21:23.659486+00:00
-- url     : https://prove2.me/submissions/dee577f4-1cda-4aec-8344-235984bc38bc

import Definitions.hex_4b.hex_4d.Def_NCLimits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_aa.hex_8a.Def_NCOverlap

/- Advances.Decay.PolynomialTensor -/
section
/-!
# Product output spectra

We retain a concrete eigenbasis of a single output. Its product basis
diagonalizes the repeated output even if the sorted spectrum at blocklength
n + 1 has degeneracies. No choice of a compatible ordering is needed.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open Noncomputability.Advances.Dilation
open scoped Matrix ComplexOrder

namespace Repeated

variable {I O B : Type}

private def tensorVec {K : Type} [CommMonoid K] (n : ℕ) (v : I → K) :
    PositiveTensorIndex I n → K :=
  fun x => ∏ i, v ((coords I n).symm x i)

private def tensorMat (n : ℕ) (A : Matrix I O ℂ) :
    Matrix (PositiveTensorIndex I n) (PositiveTensorIndex O n) ℂ :=
  Matrix.of fun x y => ∏ i, A ((coords I n).symm x i) ((coords O n).symm y i)

private lemma tensorMat_adj (n : ℕ) (A : Matrix I O ℂ) :
    tensorMat n Aᴴ = (tensorMat n A)ᴴ := by
  ext i j
  simp only [tensorMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private lemma tensorMat_mul [Fintype O] (n : ℕ) (A : Matrix I O ℂ) (C : Matrix O B ℂ) :
    tensorMat n (A * C) = tensorMat n A * tensorMat n C := by
  ext x y
  simp only [tensorMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum, ← (coords O n).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.symm_apply_apply, prod_mul_distrib]

private lemma tensorMat_diagonal [DecidableEq I] (n : ℕ) (p : I → ℝ) :
    tensorMat n (Matrix.diagonal fun i => (p i : ℂ)) =
      Matrix.diagonal fun i => ((tensorVec n p i : ℝ) : ℂ) := by
  ext x y
  simp only [tensorMat, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero,
    ← funext_iff, (coords I n).symm.injective.eq_iff, tensorVec, Complex.ofReal_prod]

private lemma tensorMat_one [DecidableEq I] (n : ℕ) :
    tensorMat n (1 : Matrix I I ℂ) = 1 := by
  ext x y
  simp only [tensorMat, Matrix.of_apply, Matrix.one_apply, Fintype.prod_ite_zero,
    ← funext_iff, (coords I n).symm.injective.eq_iff, prod_const_one]

variable [Fintype I] [Fintype O] [Fintype B]

private lemma tensorVec_unit (n : ℕ) (v : I → ℂ) (hv : energy v = 1) :
    energy (tensorVec n v) = 1 := by
  rw [energy, ← (coords I n).sum_comp]
  simp only [tensorVec, Equiv.symm_apply_apply, map_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin (n+1) => I) (fun _ i => Complex.normSq (v i))]
  unfold energy at hv
  simp only [hv, prod_const_one]

variable [DecidableEq I] [DecidableEq O] (N : KrausChannel I O B)

private lemma tensorVec_iso (n : ℕ) (v : I → ℂ) :
    reshape (iso (positiveTensorPower N n) *ᵥ tensorVec n v) =
      tensorMat n (reshape (iso N *ᵥ v)) := by
  ext x y
  obtain ⟨x, rfl⟩ := (coords O n).surjective x
  obtain ⟨y, rfl⟩ := (coords B n).surjective y
  simp only [reshape, iso, Matrix.mulVec, dotProduct, Matrix.of_apply, tensorMat,
    Equiv.symm_apply_apply]
  rw [← (coords I n).sum_comp, Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [kraus_power, tensorVec, Equiv.symm_apply_apply, prod_mul_distrib]

private lemma tensorVec_output (n : ℕ) (v : I → ℂ) (hv : energy v = 1) :
    ((positiveTensorPower N n).output
        (pureState (tensorVec n v) (tensorVec_unit n v hv))).matrix =
      tensorMat n (N.output (pureState v hv)).matrix := by
  rw [gram, gram, tensorVec_iso, tensorMat_mul, tensorMat_adj]

private lemma diagonal_mass (ρ : DensityMatrix O) (p : O → ℝ)
    (U : unitary (Matrix O O ℂ))
    (hρ : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal fun i => (p i : ℂ))) (s : Finset O) :
    ∃ t : Finset O, t.card = s.card ∧ (∑ i ∈ s, p i) ≤ ∑ i ∈ t, ρ.weights i := by
  let A := Matrix.diagonal fun i : O => if i ∈ s then (1 : ℂ) else 0
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hs : star A = A :=
    (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint (fun i : O => if i ∈ s then (1 : ℂ) else 0)
        from funext fun i => by by_cases h : i ∈ s <;> simp [h])).eq
  have hi : A * A = A := by
    unfold A
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have ht : (f A).trace = s.card := by
    rw [show f = Unitary.conjStarAlgAut ℂ _ U from rfl, Schmidt.trace_conj,
      show A = Matrix.diagonal (fun i : O => if i ∈ s then (1 : ℂ) else 0) from rfl,
      Matrix.trace_diagonal, sum_ite_mem univ s (fun _ => (1:ℂ)), univ_inter,
      sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨t, he, hw⟩ := Schmidt.projection_weight ρ (f A)
    (show star (f A) = f A by rw [← map_star, hs]) (by rw [← map_mul, hi])
    s.card (card_le_univ s) ht
  refine ⟨t, he, le_trans (le_of_eq ?_) hw⟩
  rw [hρ, show f = Unitary.conjStarAlgAut ℂ _ U from rfl, ← map_mul, Schmidt.trace_conj]
  simp only [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ite_mul,
    one_mul, zero_mul, sum_ite_mem, univ_inter, Complex.re_sum, Complex.ofReal_re]

/-- Every set of output eigenvalue strings gives a lower bound at its cardinality. -/
theorem mass (v : I → ℂ) (hv : energy v = 1) (n k : ℕ)
    (s : Finset (Fin (n+1) → O)) (hs : s.card ≤ k) :
    (∑ x ∈ s, ∏ i, (N.output (pureState v hv)).weights (x i)) ≤
      maxMass (positiveTensorPower N n) k := by
  let ρ := N.output (pureState v hv)
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let W : unitary (Matrix (PositiveTensorIndex O n) (PositiveTensorIndex O n) ℂ) :=
    ⟨tensorMat n U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose, ← tensorMat_adj, ← tensorMat_mul,
        ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, tensorMat_one])⟩
  let σ := (positiveTensorPower N n).output (pureState (tensorVec n v) (tensorVec_unit n v hv))
  have hρ : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal fun i => (ρ.weights i : ℂ)) := ρ.positive.isHermitian.spectral_theorem
  have hσ : σ.matrix = Unitary.conjStarAlgAut ℂ _ W
      (Matrix.diagonal fun i => ((tensorVec n ρ.weights i : ℝ) : ℂ)) := by
    have h : σ.matrix = tensorMat n ρ.matrix := tensorVec_output N n v hv
    rw [h, hρ, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, tensorMat_mul,
      tensorMat_mul, Matrix.star_eq_conjTranspose, tensorMat_adj, tensorMat_diagonal]
    rfl
  obtain ⟨t, he, ht⟩ := diagonal_mass σ _ W hσ (s.map (coords O n).toEmbedding)
  rw [card_map] at he
  rw [sum_map] at ht
  simp only [Equiv.toEmbedding_apply, tensorVec, Equiv.symm_apply_apply] at ht
  exact ht.trans (mass_le_maxMass _ _ _ (tensorVec_unit n v hv) t (he.le.trans hs))

end Repeated
end Noncomputability.Advances
end
end


/- Noncomputability.Typical -/
section
/-!
# Spectral concentration for the decoupling estimate

The eigenvalues of the tensor power are products of single-copy eigenvalues.
We compute the second moment of the centered information content directly.
Zero eigenvalues disappear from the probability sums and are excluded
before we take logarithms of products.
-/
noncomputable section
namespace Noncomputability.Typical
open Finset Filter

variable {I : Type} [Fintype I] {n : ℕ}

def prob (p : I → ℝ) (x : Fin n → I) := ∏ j, p (x j)

def deviation (f : I → ℝ) (x : Fin n → I) := ∑ j, f (x j)

private theorem total (p : I → ℝ) (one : ∑ i, p i = 1) (n : ℕ) :
    (∑ x : Fin n → I, prob p x) = 1 := by
  simpa [prob,one] using (Fintype.prod_sum (fun _ : Fin n => p)).symm

private theorem split_sum (φ : (Fin (n+1) → I) → ℝ) :
    (∑ x, φ x) = ∑ x : Fin n → I, ∑ i : I, φ (Fin.cons i x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp φ, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The cross term is zero after summing the first letter. -/
theorem variance (p f : I → ℝ) (one : ∑ i, p i = 1) (zero : ∑ i, p i * f i = 0) (n : ℕ) :
    (∑ x : Fin n → I, prob p x * deviation f x ^ 2) = n * ∑ i, p i * f i ^ 2 := by
  let V := ∑ i, p i * f i ^ 2
  have step {k : ℕ} (x : Fin k → I) :
      (∑ i : I, prob p (Fin.cons i x) * deviation f (Fin.cons i x) ^ 2) =
        prob p x * V + prob p x * deviation f x ^ 2 := by
    have eq (i : I) :
        prob p (Fin.cons i x) * deviation f (Fin.cons i x) ^ 2 =
          prob p x * (p i * f i^2) + (2 * prob p x * deviation f x) * (p i * f i) +
          (prob p x * deviation f x^2) * p i := by
      simp only [prob,deviation,Fin.prod_univ_succ,Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [eq, sum_add_distrib, ← mul_sum, zero, one, mul_zero, add_zero, mul_one, V]
  induction n with
  | zero => simp [deviation]
  | succ n ih =>
    rw [split_sum]
    simp only [step, sum_add_distrib, ← sum_mul, total p one, ih, Nat.cast_succ, V]
    ring

/-- Finite Chebyshev estimate, in a form that does not divide by the
width or by any probability. -/
theorem concentration (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1) (zero : ∑ i, p i * f i = 0) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∃ s : Finset (Fin n → I),
      t^2 * (1 - ∑ x ∈ s, prob p x) ≤ n * ∑ i, p i * f i ^ 2 ∧
      (∑ x ∈ s, prob p x) ≤ 1 ∧
      ∀ x ∈ s, 0 < prob p x ∧ |deviation f x| ≤ t := by
  classical
  let s : Finset (Fin n → I) := univ.filter fun x => 0 < prob p x ∧ |deviation f x| ≤ t
  have nonneg (x : Fin n → I) : 0 ≤ prob p x := prod_nonneg fun _ _ => hp _
  refine ⟨s,?_,?_,fun _ h => (mem_filter.mp h).2⟩
  · rw [← variance p f one zero n, ← total p one n, ← sum_sdiff (subset_univ s)]
    rw [add_sub_cancel_right,mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun x _ _ => mul_nonneg (nonneg x) (sq_nonneg _)))
    intro x hx
    by_cases hx' : 0 < prob p x
    · have bad : t < |deviation f x| := by
        by_contra! h
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hx',h⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ ht bad.le 2) hx'.le
    · rw [le_antisymm (not_lt.mp hx') (nonneg x),mul_zero,zero_mul]
  · rw [← total p one n]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => nonneg x

theorem spectral_set (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (H : ℝ) (hH : H = ∑ i, p i * (-Real.log (p i)))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → I),
      1 - δ ≤ ∑ x ∈ s, ∏ j, p (x j) ∧
      (s.card : ℝ) ≤ Real.exp (n * (H + ε)) ∧
      ∀ x ∈ s, Real.exp (-(n : ℝ) * (H + ε)) ≤ ∏ j, p (x j) ∧
        (∏ j, p (x j)) ≤ Real.exp (-(n : ℝ) * (H - ε)) := by
  let f := fun i => -Real.log (p i) - H
  let V := ∑ i, p i * f i ^ 2
  have zero : ∑ i, p i * f i = 0 := by
    simp only [f,mul_sub,sum_sub_distrib,← sum_mul,one,one_mul,← hH,sub_self]
  obtain ⟨N,hN⟩ := exists_nat_gt (V / (ε^2 * δ))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn'
  have big : V ≤ n * (ε^2 * δ) :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast hn))
  obtain ⟨s,tail,mass,hs⟩ := concentration p f hp one zero (n*ε) (by positivity) n
  have each (x : Fin n → I) (hx : x ∈ s) :
      Real.exp (-(n : ℝ) * (H + ε)) ≤ prob p x ∧
      prob p x ≤ Real.exp (-(n : ℝ) * (H - ε)) := by
    obtain ⟨posx,dev⟩ := hs x hx
    have nz : ∀ i ∈ univ, p (x i) ≠ 0 := fun i hi h =>
      posx.ne' (prod_eq_zero hi h)
    have eq : deviation f x = -Real.log (prob p x) - n*H := by
      simp only [deviation,f,prob,Real.log_prod nz,sum_sub_distrib,
        sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [eq,abs_le] at dev
    rw [← Real.le_log_iff_exp_le posx, ← Real.log_le_iff_le_exp posx]
    constructor <;> linarith
  refine ⟨s,?_,?_,each⟩
  · have loss : 1 - ∑ x ∈ s, prob p x ≤ δ := by
      apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ)*ε)^2 by positivity)
      refine le_trans tail ?_
      calc
        _ ≤ (n : ℝ) * (n * (ε^2 * δ)) := mul_le_mul_of_nonneg_left big pos.le
        _ = _ := by ring
    change 1 - δ ≤ ∑ x ∈ s, prob p x
    linarith
  · have bound := (sum_le_sum (s := s) fun x hx => (each x hx).1).trans mass
    rw [sum_const,nsmul_eq_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _),one_mul] at bound
    exact bound

end Noncomputability.Typical
end
end


/- Advances.Decay.PolynomialTypical -/
section
/-!
# Overlaps above the entropy threshold tend to one

Repeat a block with entropy strictly below the target rate. Typical strings
in its product eigenbasis fit inside a slightly smaller budget. Leaving one
to m + 1 sites as a remainder suffices to cover every large blocklength.
The whole remainder output fits into the spare rank.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open Filter Topology

namespace Repeated

/-- A strict rate gap absorbs any fixed overhead, including the floor loss. -/
private lemma room (R H c : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) (hlt : H < R * Real.log 2) :
    ∀ᶠ n in atTop, ∀ j ≤ n, ((j+1 : ℕ) : ℝ) * H + c ≤ Real.log (rankBudget R n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((c + Real.log 2) / (R * Real.log 2 - H))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro j hj
  have hb := (div_lt_iff₀ (sub_pos.mpr hlt)).mp
    (hN.trans_le (Nat.cast_le.mpr (hn.trans (Nat.le_succ n))))
  have hj' := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.succ_le_succ hj) : (↑(j+1 : ℕ) : ℝ) ≤ ↑(n+1 : ℕ)) hH
  linarith only [hj', hb, (rankBudget_log_bounds R hR n).1]

/-- Above the one-use minimum entropy, an independent input suffices. -/
private lemma single (T : Channel) (R δ : ℝ) (hR : T.h 0 < R) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - δ ≤ overlap T R n := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  have hR' := (T.h_nonneg 0).trans hR.le
  have h : T.kraus.minimumEntropy < R * Real.log 2 := by
    apply (div_lt_iff₀ Scalar.log_two_pos).mp
    rw [Channel.h, Nat.zero_add, Nat.cast_one, div_one] at hR
    exact hR
  have h' := not_le.mpr h
  rw [Channel.le_minimumEntropy_iff_pure] at h'
  push Not at h'
  obtain ⟨v, hv, he⟩ := h'
  let ρ := T.kraus.output (pureState v hv)
  obtain ⟨H, hH, hH'⟩ := exists_between he
  have hne : 0 ≤ H := ρ.vonNeumann_nonneg.trans hH.le
  have heq : ρ.vonNeumann = ∑ i, ρ.weights i * (-Real.log (ρ.weights i)) := by
    simp [DensityMatrix.vonNeumann, shannon, sum_neg_distrib]
  have ht := Typical.spectral_set ρ.weights ρ.weights_nonneg ρ.weights_sum _ heq
    (H - ρ.vonNeumann) δ (sub_pos.mpr hH) hδ
  rw [add_sub_cancel] at ht
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ht, room R H 0 hR' hne hH'] with n hn hg
  obtain ⟨s, hmass, hcard, _⟩ := hn
  have hpos : (0 : ℝ) < rankBudget R n := Nat.cast_pos.mpr (rankBudget_pos R n)
  have hle : (s.card : ℝ) ≤ rankBudget R n :=
    hcard.trans ((Real.le_log_iff_exp_le hpos).mp (by simpa using hg n le_rfl))
  exact hmass.trans (mass T.kraus v hv n _ s (Nat.cast_le.mp hle))

private lemma slack (R S : ℝ) (d : ℕ) (hd : 0 < d) (hS : 0 ≤ S) (hR : S < R) :
    ∀ᶠ n in atTop, ∀ j ≤ n, rankBudget S j * d ≤ rankBudget R n := by
  have h₂ := Scalar.log_two_pos
  filter_upwards [room R (S * Real.log 2) (Real.log d) (hS.trans hR.le)
    (mul_nonneg hS h₂.le) (mul_lt_mul_of_pos_right hR h₂)] with n hn
  intro j hj
  have hp : (0:ℝ) < rankBudget S j := Nat.cast_pos.mpr (rankBudget_pos S j)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, ← Real.log_le_log_iff (mul_pos hp hd')
    (Nat.cast_pos.mpr (rankBudget_pos R n)), Real.log_mul hp.ne' hd'.ne']
  have hh := hn j hj
  rw [← mul_assoc] at hh
  exact (add_le_add_left (rankBudget_log_bounds S hS j).2 _).trans hh

private lemma pad (T : Channel) (R S : ℝ) (j r m : ℕ) (hr : r ≤ m)
    (hk : rankBudget S j * T.output ^ (m+1) ≤ rankBudget R (j+r+1)) :
    overlap T S j ≤ overlap T R (j+r+1) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let N := positiveTensorPower T.kraus r
  let d := T.output ^ (m+1)
  have hfull : maxMass N d = 1 := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (PositiveTensorIndex (Fin T.input) r))
    have hc : (univ : Finset (PositiveTensorIndex (Fin T.output) r)).card ≤ d := by
      rw [card_univ, positiveTensorIndex_card, Fintype.card_fin]
      exact Nat.pow_le_pow_right T.output_pos (Nat.succ_le_succ hr)
    have h := mass_le_maxMass N d _ (basis_unit a) univ hc
    rw [DensityMatrix.weights_sum] at h
    exact le_antisymm (maxMass_le_one N d) h
  unfold overlap
  rw [mass_relabel (Channel.split T.kraus j r)]
  simpa only [hfull, mul_one] using tensor_mass (N := positiveTensorPower T.kraus j)
    (M := N) (rankBudget S j) d _ (pow_pos T.output_pos _) hk

lemma all_lengths (T : Channel) (R δ : ℝ) (hR : T.hInf < R) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - δ ≤ overlap T R n := by
  obtain ⟨S, hS, hSR⟩ := exists_between hR
  obtain ⟨m,hm⟩ := (T.h_tendsto_hInf.eventually_lt_const hS).exists
  have he : (T.power m).h 0 < ((m+1 : ℕ) : ℝ) * S := by
    rw [Channel.h_power]
    exact mul_lt_mul_of_pos_left hm (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (single _ _ δ he hδ)
  have hb := slack R S (T.output ^ (m+1)) (pow_pos T.output_pos _)
    (T.hInf_nonneg.trans hS.le) hSR
  filter_upwards [eventually_ge_atTop ((N+1)*(m+1)), hb] with n hn hg
  have hq : N+1 ≤ n / (m+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n / (m+1) ≠ 0 by omega)
  change n / (m+1) = k+1 at hk
  let r := n % (m+1)
  have hr : r ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hl : Channel.grouped m k + r + 1 = n := by
    rw [Nat.add_right_comm, Channel.grouped_succ, ← hk]
    exact Nat.div_add_mod n (m+1)
  have ha := hN k (by omega)
  rw [overlap_power] at ha
  have hfit := hg (Channel.grouped m k) (by omega)
  rw [← hl] at hfit ⊢
  exact ha.trans (pad T R S _ r m hr hfit)

end Repeated

/-- Above the entropy threshold the overlaps themselves converge to one. -/
theorem overlap_tendsto_one (T : Channel) (R : ℝ) (hR : T.hInf < R) :
    Tendsto (overlap T R) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    Eventually.of_forall fun n => (overlap_le_one T R n).trans_lt hb⟩
  filter_upwards [Repeated.all_lengths T R ((1-a)/2) hR (by linarith)] with n hn
  linarith only [hn, ha]

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open Filter Topology

theorem solution : ∀ (T : Channel) (R : ℝ) (hR : T.hInf < R),
    Tendsto (overlap T R) atTop (𝓝 1) :=
  @Noncomputability.Advances.overlap_tendsto_one
