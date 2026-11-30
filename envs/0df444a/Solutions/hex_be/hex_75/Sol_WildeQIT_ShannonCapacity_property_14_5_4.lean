-- Prove2me | solution 1 for WildeQIT.ShannonCapacity.property_14_5_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:40:54.121951+00:00
-- url     : https://prove2.me/submissions/c2854990-7038-4bbc-8865-d7b4903e6f3a

import Definitions.hex_4c.hex_43.Def_WildeQIT_jointTypicalSet
import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

namespace WCA
open WildeQIT
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem marg_fst (p : FinDist (α × β)) (n : ℕ) (S : (Fin n → α) → Prop) [DecidablePred S] :
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → α × β => S (seqFst z)), (p.iid n).prob z
      = ∑ x ∈ Finset.univ.filter S, (p.fst.iid n).prob x := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ∀ y : Fin n → β, seqFst ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm (x, y)) = x := fun y => rfl
  simp only [e]
  split_ifs with h
  · show ∑ y : Fin n → β, ∏ i, p.prob (x i, y i) = ∏ i, p.fst.prob (x i)
    rw [sum_prod_iid p.snd n (fun i b => p.prob (x i, b))]
    rfl
  · simp

theorem marg_snd (p : FinDist (α × β)) (n : ℕ) (S : (Fin n → β) → Prop) [DecidablePred S] :
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → α × β => S (seqSnd z)), (p.iid n).prob z
      = ∑ y ∈ Finset.univ.filter S, (p.snd.iid n).prob y := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : ∀ x : Fin n → α, seqSnd ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm (x, y)) = y := fun x => rfl
  simp only [e]
  split_ifs with h
  · show ∑ x : Fin n → α, ∏ i, p.prob (x i, y i) = ∏ i, p.snd.prob (y i)
    rw [sum_prod_iid p.fst n (fun i a => p.prob (a, y i))]
    rfl
  · simp

theorem typ_mass {γ : Type} [Fintype γ] (q : FinDist γ) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε ≤ ∑ x ∈ typicalSet q n δ, (q.iid n).prob x := by
  obtain ⟨N, hN⟩ := typ_prob q ε hε δ hδ
  refine ⟨N, fun n hn => (hN n hn).trans (le_of_eq ?_)⟩
  unfold typicalSet sampleEntropy entropy
  rfl

theorem out_mass {γ : Type} [Fintype γ] [DecidableEq γ] (q : FinDist γ) (T : Finset γ) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ T), q.prob x = 1 - ∑ x ∈ T, q.prob x := by
  have total := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T) (fun x => q.prob x)
  rw [q.sum_eq_one, Finset.filter_mem_eq_inter, Finset.univ_inter] at total
  linarith

theorem joint_mass (p : FinDist (α × β)) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε ≤ ∑ z ∈ jointTypicalSet p n δ, (p.iid n).prob z := by
  classical
  obtain ⟨N1, h1⟩ := typ_mass p (ε/3) (by positivity) δ hδ
  obtain ⟨N2, h2⟩ := typ_mass p.fst (ε/3) (by positivity) δ hδ
  obtain ⟨N3, h3⟩ := typ_mass p.snd (ε/3) (by positivity) δ hδ
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have a := h1 n (le_trans (le_max_left _ _) hn)
  have b := h2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have c := h3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have A := out_mass (p.iid n) (typicalSet p n δ)
  have B := out_mass (p.fst.iid n) (typicalSet p.fst n δ)
  have C := out_mass (p.snd.iid n) (typicalSet p.snd n δ)
  have J := out_mass (p.iid n) (jointTypicalSet p n δ)
  rw [← marg_fst p n (fun x => x ∉ typicalSet p.fst n δ)] at B
  rw [← marg_snd p n (fun x => x ∉ typicalSet p.snd n δ)] at C
  have ub : ∑ z ∈ Finset.univ.filter (fun z => z ∉ jointTypicalSet p n δ), (p.iid n).prob z
      ≤ ∑ z ∈ Finset.univ.filter (fun z => z ∉ typicalSet p n δ), (p.iid n).prob z
        + ∑ z ∈ Finset.univ.filter (fun z : Fin n → α × β => seqFst z ∉ typicalSet p.fst n δ), (p.iid n).prob z
        + ∑ z ∈ Finset.univ.filter (fun z : Fin n → α × β => seqSnd z ∉ typicalSet p.snd n δ), (p.iid n).prob z := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun z _ => ?_)
    have nn := (p.iid n).nonneg z
    have key : z ∉ jointTypicalSet p n δ → z ∉ typicalSet p n δ ∨ seqFst z ∉ typicalSet p.fst n δ ∨ seqSnd z ∉ typicalSet p.snd n δ := by
      intro h
      by_contra hc
      simp only [not_or, not_not] at hc
      apply h
      rw [mem_jointTypicalSet]
      have m := mem_typicalSet.1 hc.1
      exact ⟨m.1, m.2, hc.2.1, hc.2.2⟩
    by_cases hj : z ∉ jointTypicalSet p n δ
    · rw [if_pos hj]
      rcases key hj with h | h | h
      · rw [if_pos h]; split_ifs <;> linarith
      · rw [if_pos h]; split_ifs <;> linarith
      · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_neg hj]; split_ifs <;> linarith
  linarith

end WCA
end

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Property 14.5.4, p. 434.
-/

namespace WildeQIT.ShannonCapacity

/-- **Property 14.5.4 (Probability of Joint Typicality)** (Wilde, arXiv:1106.1445v8, p. 434,
eqs. (14.38)–(14.40)). Let `X̃ⁿ` and `Ỹⁿ` be independent, distributed according to the marginal
laws `p_{Xⁿ}` and `p_{Yⁿ}` of the i.i.d. pair `(Xⁿ, Yⁿ)`. Then
`Pr{(X̃ⁿ, Ỹⁿ) ∈ T_δ^{XⁿYⁿ}} ≤ 2^{−n(I(X;Y)−3δ)}`.

Formalization Note: the pair `(X, Y)` is a joint distribution `p` on `α × β`; a pair of
sequences is `z : Fin n → α × β` with components `seqFst z = xⁿ` and `seqSnd z = yⁿ`, so the
probability on the left is `∑_{z ∈ T_δ^{XⁿYⁿ}} p_{Xⁿ}(xⁿ) p_{Yⁿ}(yⁿ)` (14.40), with
`p_{Xⁿ} = p.fst.iid n` and `p_{Yⁿ} = p.snd.iid n`. `I(X;Y)` is the published `mutualInfo p`, in
bits. The bound is stated for every `n` and every `δ > 0`, as printed. -/
theorem _root_.solution {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : FinDist (α × β)) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∑ z ∈ jointTypicalSet p n δ, (p.fst.iid n).prob (seqFst z) * (p.snd.iid n).prob (seqSnd z) ≤
      (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo p - 3 * δ)))  := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | n0
  · subst h0
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, WildeQIT.FinDist.iid_prob, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Finset.sum_const, nsmul_eq_mul]
    have : (WildeQIT.jointTypicalSet p 0 δ).card ≤ 1 := Finset.card_le_one.2 (fun a _ b _ => Subsingleton.elim a b)
    exact_mod_cast this
  have ci : WildeQIT.mutualInfo p = WildeQIT.entropy p.fst + WildeQIT.entropy p.snd - WildeQIT.entropy p := by
    have ce : WildeQIT.condEntropy p = WildeQIT.entropy p - WildeQIT.entropy p.snd := by
      unfold WildeQIT.condEntropy WildeQIT.entropy
      have term : ∀ x y, p.prob (x, y) * Real.logb 2 (p.prob (x, y) / p.snd.prob y)
          = p.prob (x, y) * Real.logb 2 (p.prob (x, y)) - p.prob (x, y) * Real.logb 2 (p.snd.prob y) := by
        intro x y
        rcases (p.nonneg (x, y)).eq_or_lt with h | h
        · rw [← h]; simp
        have : 0 < p.snd.prob y := lt_of_lt_of_le h (Finset.single_le_sum (f := fun x => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ x))
        rw [Real.logb_div h.ne' this.ne', mul_sub]
      simp only [term, Finset.sum_sub_distrib]
      rw [Fintype.sum_prod_type]
      have e : ∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.snd.prob y) = ∑ y, p.snd.prob y * Real.logb 2 (p.snd.prob y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.sum_mul]; rfl
      rw [e]; ring
    unfold WildeQIT.mutualInfo
    rw [ce]; ring
  have mp : ∀ {γ : Type} [Fintype γ] (q : WildeQIT.FinDist γ) (x : Fin n → γ), x ∈ WildeQIT.typicalSet q n δ →
      (q.iid n).prob x ≤ (2:ℝ) ^ (-((n:ℝ) * (WildeQIT.entropy q - δ))) := by
    intro γ _ q x hx
    have m := WildeQIT.mem_typicalSet.1 hx
    exact (WCA.typ_bounds n0 _ (WildeQIT.entropy q) δ m.1 m.2).2
  have card : ((WildeQIT.jointTypicalSet p n δ).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (WildeQIT.entropy p + δ)) := by
    have low : ∀ z ∈ WildeQIT.jointTypicalSet p n δ, (2:ℝ) ^ (-((n:ℝ) * (WildeQIT.entropy p + δ))) ≤ (p.iid n).prob z := by
      intro z hz
      have m := WildeQIT.mem_jointTypicalSet.1 hz
      exact (WCA.typ_bounds n0 _ (WildeQIT.entropy p) δ m.1 m.2.1).1
    have s : ((WildeQIT.jointTypicalSet p n δ).card : ℝ) * (2:ℝ) ^ (-((n:ℝ) * (WildeQIT.entropy p + δ))) ≤ 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← (p.iid n).sum_eq_one]
      exact (Finset.sum_le_sum low).trans (Finset.sum_le_univ_sum_of_nonneg (p.iid n).nonneg)
    rwa [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos two_pos _)] at s
  have each : ∀ z ∈ WildeQIT.jointTypicalSet p n δ,
      (p.fst.iid n).prob (WildeQIT.seqFst z) * (p.snd.iid n).prob (WildeQIT.seqSnd z)
        ≤ (2:ℝ) ^ (-((n:ℝ) * (WildeQIT.entropy p.fst - δ))) * (2:ℝ) ^ (-((n:ℝ) * (WildeQIT.entropy p.snd - δ))) := by
    intro z hz
    have m := WildeQIT.mem_jointTypicalSet.1 hz
    exact mul_le_mul (mp p.fst _ m.2.2.1) (mp p.snd _ m.2.2.2) ((p.snd.iid n).nonneg _) (Real.rpow_nonneg zero_le_two _)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _))).trans (le_of_eq ?_)
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ci]
  congr 1; ring


end WildeQIT.ShannonCapacity

