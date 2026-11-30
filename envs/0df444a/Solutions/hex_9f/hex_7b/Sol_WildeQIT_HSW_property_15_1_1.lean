-- Prove2me | solution 1 for WildeQIT.HSW.property_15_1_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:06.720343+00:00
-- url     : https://prove2.me/submissions/546f5f11-df31-4185-abf8-ef4f023b8be1

import Definitions.hex_ee.hex_7f.Def_HolevoCQ_tensorPowMat
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_56.hex_5d.Def_WildeQIT_Schumacher_typicalProjector
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCA
open WildeQIT
variable {α : Type} [Fintype α]

theorem sum_prod_iid (p : FinDist α) (n : ℕ) (f : Fin n → α → ℝ) :
    ∑ x : Fin n → α, ∏ i, f i (x i) = ∏ i, ∑ a, f i a := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) f
  simp only [Fintype.piFinset_univ] at h
  exact h.symm

/-- Chebyshev for sample means of any function on the alphabet, over the support. -/
theorem cheb (p : FinDist α) (f : α → ℝ) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - ∑ a, p.prob a * f a|), (p.iid n).prob x
      ≤ (∑ a, p.prob a * (f a - ∑ b, p.prob b * f b)^2) / (n * δ^2) := by
  classical
  set μ := ∑ a, p.prob a * f a with hμ
  set g : α → ℝ := fun a => f a - μ with hg
  set V := ∑ a, p.prob a * g a ^ 2 with hV
  have g0 : ∑ a, p.prob a * g a = 0 := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul, ← hμ, sub_self]
  have second : ∑ x : Fin n → α, (p.iid n).prob x * (∑ i, g (x i))^2 = n * V := by
    have e : ∀ x : Fin n → α, (p.iid n).prob x * (∑ i, g (x i))^2
        = ∑ i, ∑ j, (p.iid n).prob x * (g (x i) * g (x j)) := by
      intro x
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm]
    have inner : ∀ i, ∑ x : Fin n → α, ∑ j, (p.iid n).prob x * (g (x i) * g (x j)) = V := by
      intro i
      rw [Finset.sum_comm]
      have term : ∀ j, ∑ x : Fin n → α, (p.iid n).prob x * (g (x i) * g (x j)) = if i = j then V else 0 := by
        intro j
        set F : Fin n → α → ℝ := fun k a => p.prob a * ((if k = i then g a else 1) * (if k = j then g a else 1)) with hF
        have pr : ∀ x : Fin n → α, (p.iid n).prob x * (g (x i) * g (x j)) = ∏ k, F k (x k) := by
          intro x
          simp only [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true, FinDist.iid_prob]
        rw [Finset.sum_congr rfl (fun x _ => pr x), sum_prod_iid p]
        split_ifs with h
        · subst h
          have : ∀ k, ∑ a, F k a = if k = i then V else 1 := by
            intro k
            by_cases hk : k = i
            · simp only [hF, if_pos hk, hV, sq]
            · simp only [hF, if_neg hk, mul_one, p.sum_eq_one]
          rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [hF, if_true, if_neg h, mul_one]
          exact g0
      rw [Finset.sum_congr rfl (fun j _ => term j), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun i _ => inner i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have key : (n * δ)^2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - μ|), (p.iid n).prob x
      ≤ n * V := by
    rw [← second, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun x hx => ?_)) (Finset.sum_le_univ_sum_of_nonneg (fun x => mul_nonneg ((p.iid n).nonneg x) (sq_nonneg _)))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ((p.iid n).nonneg x)
    have h := (Finset.mem_filter.1 hx).2
    have e : (∑ i, f (x i)) / n - μ = (∑ i, g (x i)) / n := by
      simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos nR, lt_div_iff₀ nR] at h
    rw [← sq_abs (∑ i, g (x i))]
    exact pow_le_pow_left₀ (mul_nonneg nR.le hδ.le) (by linarith) 2
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ nR
  refine le_trans (le_of_eq ?_) key
  ring

/-- The typical set has probability tending to one. -/
theorem typ_prob (p : FinDist α) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → α =>
      0 < (p.iid n).prob x ∧ |(-(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x)) - (-∑ a, p.prob a * Real.logb 2 (p.prob a))| ≤ δ), (p.iid n).prob x := by
  classical
  set f : α → ℝ := fun a => -Real.logb 2 (p.prob a) with hf
  set V := ∑ a, p.prob a * (f a - ∑ b, p.prob b * f b)^2 with hV
  have V0 : 0 ≤ V := Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  refine ⟨⌈V / (δ^2 * ε)⌉₊ + 1, fun n hn => ?_⟩
  have n0 : 0 < n := by omega
  have nR : (0:ℝ) < n := by exact_mod_cast n0
  have nbig : V / (δ^2 * ε) ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈V / (δ^2 * ε)⌉₊ ≤ n)
  have bad := cheb p f δ hδ n n0
  have small : V / (n * δ^2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at nbig
    linarith
  set T := Finset.univ.filter (fun x : Fin n → α =>
      0 < (p.iid n).prob x ∧ |(-(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x)) - (-∑ a, p.prob a * Real.logb 2 (p.prob a))| ≤ δ) with hT
  set B := Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - ∑ a, p.prob a * f a|) with hB
  have comp : ∑ x ∈ Finset.univ.filter (fun x => x ∉ T), (p.iid n).prob x ≤ ∑ x ∈ B, (p.iid n).prob x := by
    rw [Finset.sum_filter, hB, Finset.sum_filter]
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases hx : x ∈ T
    · rw [if_neg (not_not.2 hx)]
      split_ifs
      · exact (p.iid n).nonneg x
      · exact le_rfl
    rw [if_pos hx]
    rcases ((p.iid n).nonneg x).eq_or_lt with h | h
    · rw [← h]; split_ifs <;> exact le_rfl
    refine le_of_eq (if_pos ?_).symm
    have nz : ∀ i, p.prob (x i) ≠ 0 := by
      intro i hi
      have : (p.iid n).prob x = 0 := by
        rw [FinDist.iid_prob]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      exact h.ne' this
    have lg : Real.logb 2 ((p.iid n).prob x) = ∑ i, Real.logb 2 (p.prob (x i)) := by
      rw [FinDist.iid_prob, Real.logb_prod _ _ (fun i _ => nz i)]
    have h1 : (∑ i, f (x i)) / n = -(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x) := by
      rw [lg]
      simp only [hf, Finset.sum_neg_distrib]
      ring
    have h2 : ∑ a, p.prob a * f a = -∑ a, p.prob a * Real.logb 2 (p.prob a) := by
      simp only [hf, mul_neg, Finset.sum_neg_distrib]
    rw [h1, h2]
    by_contra hc
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, not_lt.1 hc⟩)
  have total := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T) (fun x => (p.iid n).prob x)
  rw [(p.iid n).sum_eq_one, Finset.filter_mem_eq_inter, Finset.univ_inter] at total
  have := comp.trans (bad.trans small)
  linarith

/-- Pointwise bounds on typical sequences. -/
theorem typ_bounds {n : ℕ} (hn : 0 < n) (P H δ : ℝ) (hP : 0 < P) (h : |(-(1 / (n : ℝ)) * Real.logb 2 P) - H| ≤ δ) :
    (2:ℝ) ^ (-((n:ℝ) * (H + δ))) ≤ P ∧ P ≤ (2:ℝ) ^ (-((n:ℝ) * (H - δ))) := by
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at h
  have e : (2:ℝ) ^ (Real.logb 2 P) = P := Real.rpow_logb two_pos (by norm_num) hP
  have m : (n:ℝ) * (-(1 / (n : ℝ)) * Real.logb 2 P) = - Real.logb 2 P := by field_simp
  have a := mul_le_mul_of_nonneg_left h.1 nR.le
  have b := mul_le_mul_of_nonneg_left h.2 nR.le
  rw [mul_sub, m] at a b
  constructor
  · conv_rhs => rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [mul_add]; linarith)
  · conv_lhs => rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [mul_sub]; linarith)

end WCA

namespace WCQ
open Matrix WildeQIT
variable {a : Type} [Fintype a] [DecidableEq a]

/-- Quadratic form of a tensor power on a product vector. -/
theorem quad (ρ U : Matrix a a ℂ) {n : ℕ} (x : Fin n → a) :
    ∑ y : Fin n → a, ∑ z : Fin n → a, star (∏ i, U (y i) (x i)) * ((∏ i, ρ (y i) (z i)) * ∏ i, U (z i) (x i))
      = ∏ i, (Uᴴ * ρ * U) (x i) (x i) := by
  have one : ∀ k : a, (Uᴴ * ρ * U) k k = ∑ s, ∑ t, star (U s k) * (ρ s t * U t k) := by
    intro k
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Matrix.mul_apply, Finset.mul_sum]
    rfl
  simp only [one]
  rw [Fintype.prod_sum (fun i s => ∑ t, star (U s (x i)) * (ρ s t * U t (x i)))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.prod_sum (fun i t => star (U (y i) (x i)) * (ρ (y i) t * U t (x i)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_prod]

theorem trace_proj (ρ U : Matrix a a ℂ) (q : a → ℝ) (hd : Uᴴ * ρ * U = diagonal (fun k => (q k : ℂ))) {n : ℕ}
    (T : Finset (Fin n → a)) :
    Matrix.trace ((∑ x ∈ T, Matrix.vecMulVec (fun y : Fin n → a => ∏ i, U (y i) (x i))
        (star fun y : Fin n → a => ∏ i, U (y i) (x i))) * (Matrix.of fun y z : Fin n → a => ∏ i, ρ (y i) (z i)))
      = ((∑ x ∈ T, ∏ i, q (x i) : ℝ) : ℂ) := by
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : Matrix.trace (Matrix.vecMulVec (fun y : Fin n → a => ∏ i, U (y i) (x i))
        (star fun y : Fin n → a => ∏ i, U (y i) (x i)) * (Matrix.of fun y z : Fin n → a => ∏ i, ρ (y i) (z i)))
      = ∑ y : Fin n → a, ∑ z : Fin n → a, star (∏ i, U (y i) (x i)) * ((∏ i, ρ (y i) (z i)) * ∏ i, U (z i) (x i)) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by ring))
  rw [e, quad, hd, Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun i _ => diagonal_apply_eq _ _)

theorem mass_trace (U : Matrix a a ℂ) (hU : U ∈ Matrix.unitaryGroup a ℂ) (p : FinDist a) (ρ : Matrix a a ℂ)
    (hs : ρ = U * Matrix.diagonal (fun x => (p.prob x : ℂ)) * Uᴴ) :
    Uᴴ * ρ * U = diagonal (fun k => (p.prob k : ℂ)) := by
  have u : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [hs]
  simp only [Matrix.mul_assoc]
  rw [u, Matrix.mul_one, ← Matrix.mul_assoc, u, Matrix.one_mul]

end WCQ
end

open Filter
namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Property 15.1.1
(Unit Probability), p. 467: "Suppose that we perform a typical subspace measurement of a state
ρ_{Aⁿ}. Then the probability that the quantum state ρ_{Aⁿ} is in the typical subspace T^δ_{Aⁿ}
approaches one as n becomes large. That is, Tr{Π^δ_{Aⁿ} ρ_{Aⁿ}} ≥ 1 − ε, (15.17) for all
ε ∈ (0, 1), δ > 0, and sufficiently large n, where Π^δ_{Aⁿ} is the typical subspace projector
from Definition 15.1.3."

**Formalization Note.** The state is `ρ_{Aⁿ} = ρ_A^{⊗n}` (15.5), the published `HolevoCQ.tensorPowMat ρ n`,
and `ρ_A = Σ_x p_X(x)|x⟩⟨x|` (15.2) is a spectral decomposition given by its data: an
orthonormal eigenbasis, the columns of a unitary `U`, and eigenvalues forming a probability
distribution `p` (any such decomposition, including any choice of eigenbasis in a degenerate
eigenspace). These data make `ρ` a density operator. `Π^δ_{Aⁿ}` is
`WildeQIT.Schumacher.typicalProjector U p n δ`, built on the weakly typical set (Definition 14.2.3).
"Sufficiently large n" is `∀ᶠ n in atTop`; the trace is real here and its real part is taken. -/
theorem _root_.solution {A : Type} [Fintype A] [DecidableEq A]
    (ρ U : Matrix A A ℂ) (p : WildeQIT.FinDist A) (hU : U ∈ Matrix.unitaryGroup A ℂ)
    (hspec : ρ = ∑ x, ((p.prob x : ℝ) : ℂ) •
      Matrix.vecMulVec (fun a => U a x) (star (fun a => U a x)))
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (Matrix.trace (WildeQIT.Schumacher.typicalProjector U p n δ * HolevoCQ.tensorPowMat ρ n)).re  := by
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := WCA.typ_prob p ε hε0 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have sd : ρ = U * Matrix.diagonal (fun x => (p.prob x : ℂ)) * U.conjTranspose := by
    rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    show (p.prob x : ℂ) * (U i x * star (U j x)) = _
    ring
  have d := WCQ.mass_trace U hU p ρ sd
  have t := WCQ.trace_proj ρ U p.prob d (WildeQIT.typicalSet p n δ)
  have e : (WildeQIT.Schumacher.typicalProjector U p n δ * HolevoCQ.tensorPowMat ρ n).trace
      = ((∑ x ∈ WildeQIT.typicalSet p n δ, ∏ i, p.prob (x i) : ℝ) : ℂ) := t
  rw [e, Complex.ofReal_re]
  refine (hN n hn).trans (le_of_eq ?_)
  unfold WildeQIT.typicalSet WildeQIT.sampleEntropy WildeQIT.entropy
  rfl


end WildeQIT.HSW

