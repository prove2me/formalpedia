-- Prove2me | solution 1 for WildeQIT.Wiretap.regularized_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:46:10.421065+00:00
-- url     : https://prove2.me/submissions/6eee8d5b-3527-4a2e-9566-6a05526cfb04

import Definitions.hex_fb.hex_af.Def_WildeQIT_iid
import Definitions.hex_bd.hex_a2.Def_WildeQIT_Wiretap_channelMutualInfo
import Definitions.hex_94.hex_d0.Def_WildeQIT_Wiretap_powChannel
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
set_option maxHeartbeats 1000000

section
namespace WCB
open WildeQIT

theorem logb_term {a b : ℝ} : a * Real.logb 2 b = (a * Real.log b) / Real.log 2 := by
  unfold Real.logb; ring

/-- Gibbs inequality. -/
theorem gibbs {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, a i * Real.log (b i) ≤ ∑ i, a i * Real.log (a i) := by
  have : ∀ i, a i * Real.log (b i) - a i * Real.log (a i) ≤ b i - a i := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · rw [← h]; simpa using hb i
    have hbi := supp i h
    have l := Real.log_le_sub_one_of_pos (div_pos hbi h)
    rw [Real.log_div hbi.ne' h.ne'] at l
    have := mul_le_mul_of_nonneg_left l h.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
    exact this
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => this i)
  simp only [Finset.sum_sub_distrib] at s
  linarith

theorem gibbsb {ι : Type} [Fintype ι] (a : FinDist ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a.prob i → 0 < b i) :
    entropy a ≤ -∑ i, a.prob i * Real.logb 2 (b i) := by
  unfold entropy
  refine neg_le_neg ?_
  simp only [logb_term, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (gibbs a.prob b a.nonneg hb a.sum_eq_one sb supp) (Real.log_nonneg one_le_two)

variable {α β : Type} [Fintype α] [Fintype β]

theorem le_fst (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ y, p.prob (x, y) :=
  Finset.single_le_sum (f := fun y => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ y)

theorem le_snd (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ x, p.prob (x, y) :=
  Finset.single_le_sum (f := fun x => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ x)

theorem sum_fst (p : FinDist (α × β)) (f : α → ℝ) : ∑ z : α × β, p.prob z * f z.1 = ∑ x, p.fst.prob x * f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => by rw [FinDist.fst_prob, Finset.sum_mul])

theorem sum_snd (p : FinDist (α × β)) (f : β → ℝ) : ∑ z : α × β, p.prob z * f z.2 = ∑ y, p.snd.prob y * f y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => by rw [FinDist.snd_prob, Finset.sum_mul])

theorem chain (p : FinDist (α × β)) : condEntropy p = entropy p - entropy p.snd := by
  unfold condEntropy entropy
  have term : ∀ x y, p.prob (x, y) * Real.logb 2 (p.prob (x, y) / p.snd.prob y)
      = p.prob (x, y) * Real.logb 2 (p.prob (x, y)) - p.prob (x, y) * Real.logb 2 (p.snd.prob y) := by
    intro x y
    rcases (p.nonneg (x, y)).eq_or_lt with h | h
    · rw [← h]; simp
    have : 0 < p.snd.prob y := lt_of_lt_of_le h (le_snd p x y)
    rw [Real.logb_div h.ne' this.ne', mul_sub]
  simp only [term, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, ← Fintype.sum_prod_type' (fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y)),
    sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  ring

theorem subadd (p : FinDist (α × β)) : entropy p ≤ entropy p.fst + entropy p.snd := by
  have pos : ∀ z : α × β, 0 < p.prob z → 0 < p.fst.prob z.1 ∧ 0 < p.snd.prob z.2 :=
    fun z h => ⟨lt_of_lt_of_le h (le_fst p z.1 z.2), lt_of_lt_of_le h (le_snd p z.1 z.2)⟩
  refine (gibbsb p (fun z => p.fst.prob z.1 * p.snd.prob z.2) (fun z => mul_nonneg (p.fst.nonneg _) (p.snd.nonneg _))
    (le_of_eq ((p.fst.prod p.snd).sum_eq_one)) (fun z h => mul_pos (pos z h).1 (pos z h).2)).trans (le_of_eq ?_)
  have t : ∀ z, p.prob z * Real.logb 2 (p.fst.prob z.1 * p.snd.prob z.2)
      = p.prob z * Real.logb 2 (p.fst.prob z.1) + p.prob z * Real.logb 2 (p.snd.prob z.2) := by
    intro z
    rcases (p.nonneg z).eq_or_lt with h | h
    · rw [← h]; simp
    rw [Real.logb_mul (pos z h).1.ne' (pos z h).2.ne', mul_add]
  simp only [t, Finset.sum_add_distrib]
  rw [sum_fst p (fun x => Real.logb 2 (p.fst.prob x)), sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  unfold entropy
  ring

theorem formula {a b : Type} [Fintype a] [Fintype b] (r : FinDist a) (W : Channel a b) :
      mutualInfo (WiretapFeedback.jointLaw r W)
        = entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * entropy (W x) := by
  classical
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  have form : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W)
        = WildeQIT.entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * WildeQIT.entropy (W x) := by
    intro a b _ _ r W
    rw [mi]
    have f : WildeQIT.entropy (WiretapFeedback.jointLaw r W).fst = WildeQIT.entropy r := by
      unfold WildeQIT.entropy
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : (WiretapFeedback.jointLaw r W).fst.prob x = r.prob x := by
        show ∑ y, r.prob x * (W x).prob y = r.prob x
        rw [← Finset.mul_sum, (W x).sum_eq_one, mul_one]
      rw [this]
    have j : WildeQIT.entropy (WiretapFeedback.jointLaw r W) = WildeQIT.entropy r + ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      unfold WildeQIT.entropy
      rw [Fintype.sum_prod_type]
      have each : ∀ x, ∑ y, (WiretapFeedback.jointLaw r W).prob (x, y) * Real.logb 2 ((WiretapFeedback.jointLaw r W).prob (x, y))
          = r.prob x * Real.logb 2 (r.prob x) - r.prob x * (-∑ y, (W x).prob y * Real.logb 2 ((W x).prob y)) := by
        intro x
        show ∑ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y) = _
        have t : ∀ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y)
            = (r.prob x * Real.logb 2 (r.prob x)) * (W x).prob y + r.prob x * ((W x).prob y * Real.logb 2 ((W x).prob y)) := by
          intro y
          rcases eq_or_ne (r.prob x) 0 with h | h
          · rw [h]; simp
          rcases eq_or_ne ((W x).prob y) 0 with h' | h'
          · rw [h']; simp
          rw [Real.logb_mul h h']; ring
        rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (W x).sum_eq_one]
        ring
      rw [Finset.sum_congr rfl (fun x _ => each x), Finset.sum_sub_distrib]
      ring
    rw [f, j]; ring
  have ub : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
    intro a b _ _ r W
    rw [form]
    have h0 : 0 ≤ ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      refine Finset.sum_nonneg (fun x _ => mul_nonneg (r.nonneg x) ?_)
      unfold WildeQIT.entropy
      rw [neg_nonneg]
      exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((W x).nonneg y)
        (Real.logb_nonpos one_lt_two ((W x).nonneg y) ((W x).prob_le_one y)))
    have h1 : ∀ s : WildeQIT.FinDist b, WildeQIT.entropy s ≤ (Fintype.card b : ℝ) / Real.log 2 := by
      intro s
      unfold WildeQIT.entropy
      simp only [WCB.logb_term, ← Finset.sum_div]
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      rw [← Finset.sum_neg_distrib]
      have : ∀ y, -(s.prob y * Real.log (s.prob y)) ≤ 1 := by
        intro y
        have a := Real.negMulLog_le_one_sub_self (s.nonneg y)
        rw [Real.negMulLog] at a
        have := s.nonneg y
        linarith
      refine (Finset.sum_le_sum (fun y _ => this y)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := h1 (WiretapFeedback.jointLaw r W).snd
    linarith
  have bdd : ∀ {a b : Type} [Fintype a] [Fintype b] (W : WildeQIT.Channel a b),
      BddAbove (Set.range (fun r : WildeQIT.FinDist a => WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W))) := by
    intro a b _ _ W
    exact ⟨_, by rintro _ ⟨r, rfl⟩; exact ub r W⟩
  exact form r W

theorem ubound {a b : Type} [Fintype a] [Fintype b] (r : FinDist a) (W : Channel a b) :
      mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  have form : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W)
        = WildeQIT.entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * WildeQIT.entropy (W x) := by
    intro a b _ _ r W
    rw [mi]
    have f : WildeQIT.entropy (WiretapFeedback.jointLaw r W).fst = WildeQIT.entropy r := by
      unfold WildeQIT.entropy
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : (WiretapFeedback.jointLaw r W).fst.prob x = r.prob x := by
        show ∑ y, r.prob x * (W x).prob y = r.prob x
        rw [← Finset.mul_sum, (W x).sum_eq_one, mul_one]
      rw [this]
    have j : WildeQIT.entropy (WiretapFeedback.jointLaw r W) = WildeQIT.entropy r + ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      unfold WildeQIT.entropy
      rw [Fintype.sum_prod_type]
      have each : ∀ x, ∑ y, (WiretapFeedback.jointLaw r W).prob (x, y) * Real.logb 2 ((WiretapFeedback.jointLaw r W).prob (x, y))
          = r.prob x * Real.logb 2 (r.prob x) - r.prob x * (-∑ y, (W x).prob y * Real.logb 2 ((W x).prob y)) := by
        intro x
        show ∑ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y) = _
        have t : ∀ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y)
            = (r.prob x * Real.logb 2 (r.prob x)) * (W x).prob y + r.prob x * ((W x).prob y * Real.logb 2 ((W x).prob y)) := by
          intro y
          rcases eq_or_ne (r.prob x) 0 with h | h
          · rw [h]; simp
          rcases eq_or_ne ((W x).prob y) 0 with h' | h'
          · rw [h']; simp
          rw [Real.logb_mul h h']; ring
        rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (W x).sum_eq_one]
        ring
      rw [Finset.sum_congr rfl (fun x _ => each x), Finset.sum_sub_distrib]
      ring
    rw [f, j]; ring
  have ub : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
    intro a b _ _ r W
    rw [form]
    have h0 : 0 ≤ ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      refine Finset.sum_nonneg (fun x _ => mul_nonneg (r.nonneg x) ?_)
      unfold WildeQIT.entropy
      rw [neg_nonneg]
      exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((W x).nonneg y)
        (Real.logb_nonpos one_lt_two ((W x).nonneg y) ((W x).prob_le_one y)))
    have h1 : ∀ s : WildeQIT.FinDist b, WildeQIT.entropy s ≤ (Fintype.card b : ℝ) / Real.log 2 := by
      intro s
      unfold WildeQIT.entropy
      simp only [WCB.logb_term, ← Finset.sum_div]
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      rw [← Finset.sum_neg_distrib]
      have : ∀ y, -(s.prob y * Real.log (s.prob y)) ≤ 1 := by
        intro y
        have a := Real.negMulLog_le_one_sub_self (s.nonneg y)
        rw [Real.negMulLog] at a
        have := s.nonneg y
        linarith
      refine (Finset.sum_le_sum (fun y _ => this y)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := h1 (WiretapFeedback.jointLaw r W).snd
    linarith
  have bdd : ∀ {a b : Type} [Fintype a] [Fintype b] (W : WildeQIT.Channel a b),
      BddAbove (Set.range (fun r : WildeQIT.FinDist a => WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W))) := by
    intro a b _ _ W
    exact ⟨_, by rintro _ ⟨r, rfl⟩; exact ub r W⟩
  exact ub r W

end WCB

end

namespace WildeQIT.Wiretap

open WildeQIT Filter Topology

/-- **Corollary 13.1.1 (regularized mutual information).**
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Corollary 13.1.1, (13.34),
p. 393, with the definitions (13.9)–(13.11), p. 390: the regularized mutual information
`I_reg(N) ≡ lim_{n→∞} (1/n) I(N^{⊗n})` of a classical channel is equal to its mutual information,
`I_reg(N) = I(N)`.

Stated as: the sequence `(1/n) I(N^{⊗n})` converges, and its limit is `I(N)`.

**Formalization Note.** `N^{⊗n}` is `powChannel N n` on sequences `Fin n → α`, with arbitrary
(correlated) input distributions on sequences, as in (13.10). The term at `n = 0` is `0/0 = 0`
and does not affect the limit. The input alphabet is nonempty. -/
theorem _root_.solution {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    (N : Channel α β) :
    Tendsto (fun n : ℕ => channelMutualInfo (powChannel N n) / n) atTop
      (𝓝 (channelMutualInfo N))  := by
  classical
  have ne : Nonempty (WildeQIT.FinDist α) := by
    obtain ⟨a0⟩ := ‹Nonempty α›
    refine ⟨⟨fun x => if x = a0 then 1 else 0, fun x => by split_ifs <;> norm_num, ?_⟩⟩
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have key : ∀ n : ℕ, WildeQIT.Wiretap.channelMutualInfo (WildeQIT.Wiretap.powChannel N n) = n * WildeQIT.Wiretap.channelMutualInfo N := by
    intro n
    have sumprod : ∀ f : Fin n → β → ℝ, ∑ y : Fin n → β, ∏ i, f i (y i) = ∏ i, ∑ b, f i b := by
      intro f; exact (Fintype.prod_sum f).symm
    -- marginal of a product weight
    have marg : ∀ (w : Fin n → β → ℝ), (∀ i, ∑ b, w i b = 1) → ∀ (i : Fin n) (g : β → ℝ),
        ∑ y : Fin n → β, (∏ k, w k (y k)) * g (y i) = ∑ b, w i b * g b := by
      intro w hw i g
      have e : ∀ y : Fin n → β, (∏ k, w k (y k)) * g (y i) = ∏ k, w k (y k) * (if k = i then g (y k) else 1) := by
        intro y
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
      rw [Finset.sum_congr rfl (fun y _ => e y), sumprod (fun k b => w k b * (if k = i then g b else 1))]
      have each : ∀ k, ∑ b, w k b * (if k = i then g b else 1) = if k = i then ∑ b, w i b * g b else 1 := by
        intro k
        by_cases h : k = i
        · subst h; simp only [if_true]
        · simp only [if_neg h, mul_one, hw]
      rw [Finset.prod_congr rfl (fun k _ => each k), Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    -- entropy of a product law over coordinates, as a cross entropy
    have cross : ∀ (s : WildeQIT.FinDist (Fin n → β)) (m : Fin n → WildeQIT.FinDist β),
        (∀ i b, (m i).prob b = ∑ y ∈ Finset.univ.filter (fun y : Fin n → β => y i = b), s.prob y) →
        (∀ y, 0 < s.prob y → ∀ i, 0 < (m i).prob (y i)) →
        -∑ y, s.prob y * Real.logb 2 (∏ i, (m i).prob (y i)) = ∑ i, WildeQIT.entropy (m i) := by
      intro s m hm hp
      have t : ∀ y, s.prob y * Real.logb 2 (∏ i, (m i).prob (y i)) = ∑ i, s.prob y * Real.logb 2 ((m i).prob (y i)) := by
        intro y
        rcases (s.nonneg y).eq_or_lt with h | h
        · rw [← h]; simp
        rw [Real.logb_prod _ _ (fun i _ => (hp y h i).ne'), Finset.mul_sum]
      have u : ∀ i, ∑ y, s.prob y * Real.logb 2 ((m i).prob (y i)) = ∑ b, (m i).prob b * Real.logb 2 ((m i).prob b) := by
        intro i
        rw [← Finset.sum_fiberwise Finset.univ (fun y : Fin n → β => y i)]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        conv_rhs => arg 1; rw [hm i b]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [(Finset.mem_filter.1 hy).2]
      rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_comm, Finset.sum_congr rfl (fun i _ => u i),
        ← Finset.sum_neg_distrib]
      rfl
    have pw : ∀ x : Fin n → α, WildeQIT.entropy (WildeQIT.Wiretap.powChannel N n x) = ∑ i, WildeQIT.entropy (N (x i)) := by
      intro x
      have := cross (WildeQIT.Wiretap.powChannel N n x) (fun i => N (x i)) (fun i b => by
          rw [Finset.sum_filter]
          have := marg (fun k b => (N (x k)).prob b) (fun k => (N (x k)).sum_eq_one) i (fun c => if c = b then 1 else 0)
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
          exact this.symm) (fun y h i => by
          refine lt_of_le_of_ne ((N (x i)).nonneg _) (fun e => h.ne' ?_)
          exact Finset.prod_eq_zero (Finset.mem_univ i) e.symm)
      exact this
    have bdd : ∀ {a b : Type} [Fintype a] [Fintype b] (W : WildeQIT.Channel a b),
        BddAbove (Set.range (fun r : WildeQIT.FinDist a => WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W))) := by
      intro a b _ _ W
      exact ⟨_, by rintro _ ⟨r, rfl⟩; exact WCB.ubound r W⟩
    haveI : Nonempty (WildeQIT.FinDist (Fin n → α)) := by
      obtain ⟨a0⟩ := ‹Nonempty α›
      refine ⟨⟨fun x => if x = fun _ => a0 then 1 else 0, fun x => by split_ifs <;> norm_num, ?_⟩⟩
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    unfold WildeQIT.Wiretap.channelMutualInfo
    apply le_antisymm
    · refine ciSup_le (fun r => ?_)
      set J := WiretapFeedback.jointLaw r (WildeQIT.Wiretap.powChannel N n) with hJ
      have sout : ∀ y, J.snd.prob y = ∑ x, r.prob x * ∏ i, (N (x i)).prob (y i) := fun y => rfl
      let ri : Fin n → WildeQIT.FinDist α := fun i => r.map (fun x => x i)
      have rsum : ∀ (i : Fin n) (g : α → ℝ), ∑ x, r.prob x * g (x i) = ∑ a, (ri i).prob a * g a := by
        intro i g
        rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin n → α => x i)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        show _ = (∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x i = a), r.prob x) * g a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.1 hx).2]
      let m : Fin n → WildeQIT.FinDist β := fun i => (WiretapFeedback.jointLaw (ri i) N).snd
      have mprob : ∀ i b, (m i).prob b = ∑ x, r.prob x * (N (x i)).prob b := by
        intro i b
        exact (rsum i (fun a => (N a).prob b)).symm
      have hm : ∀ i b, (m i).prob b = ∑ y ∈ Finset.univ.filter (fun y : Fin n → β => y i = b), J.snd.prob y := by
        intro i b
        rw [mprob, Finset.sum_filter]
        have : ∀ y : Fin n → β, (if y i = b then J.snd.prob y else 0)
            = ∑ x, r.prob x * ((∏ k, (N (x k)).prob (y k)) * (if y i = b then 1 else 0)) := by
          intro y
          split_ifs
          · simp only [mul_one, sout]
          · simp
        rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.mul_sum]
        have := marg (fun k b => (N (x k)).prob b) (fun k => (N (x k)).sum_eq_one) i (fun c => if c = b then 1 else 0)
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this ⊢
        rw [this]
      have hp : ∀ y, 0 < J.snd.prob y → ∀ i, 0 < (m i).prob (y i) := by
        intro y h i
        rw [hm]
        exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun y => J.snd.prob y) (fun _ _ => J.snd.nonneg _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
      have msum : ∑ y : Fin n → β, ∏ i, (m i).prob (y i) = 1 := by
        rw [sumprod (fun i b => (m i).prob b)]
        exact Finset.prod_eq_one (fun i _ => (m i).sum_eq_one)
      have sub : WildeQIT.entropy J.snd ≤ ∑ i, WildeQIT.entropy (m i) := by
        refine (WCB.gibbsb J.snd (fun y => ∏ i, (m i).prob (y i)) (fun y => Finset.prod_nonneg (fun i _ => (m i).nonneg _))
          msum.le (fun y h => Finset.prod_pos (fun i _ => hp y h i))).trans_eq (cross J.snd m hm hp)
      have cond : ∑ x, r.prob x * WildeQIT.entropy (WildeQIT.Wiretap.powChannel N n x)
          = ∑ i, ∑ a, (ri i).prob a * WildeQIT.entropy (N a) := by
        simp only [pw, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => rsum i (fun a => WildeQIT.entropy (N a)))
      have f := WCB.formula r (WildeQIT.Wiretap.powChannel N n)
      rw [← hJ, cond] at f
      rw [f]
      have each : ∀ i, WildeQIT.entropy (m i) - ∑ a, (ri i).prob a * WildeQIT.entropy (N a)
          ≤ ⨆ p : WildeQIT.FinDist α, WildeQIT.mutualInfo (WiretapFeedback.jointLaw p N) := by
        intro i
        have a := le_ciSup (bdd N) (ri i)
        rwa [WCB.formula] at a
      have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
      linarith
    · rcases Nat.eq_zero_or_pos n with h0 | n0
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul]
        subst h0
        obtain ⟨r⟩ := this
        refine le_trans (le_of_eq ?_) (le_ciSup (bdd (WildeQIT.Wiretap.powChannel N 0)) r)
        rw [WCB.formula]
        have a : ∑ x, r.prob x * WildeQIT.entropy (WildeQIT.Wiretap.powChannel N 0 x) = 0 := by
          refine Finset.sum_eq_zero (fun x _ => ?_)
          rw [pw]; simp
        have b : WildeQIT.entropy (WiretapFeedback.jointLaw r (WildeQIT.Wiretap.powChannel N 0)).snd = 0 := by
          unfold WildeQIT.entropy
          rw [neg_eq_zero.2]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have : (WiretapFeedback.jointLaw r (WildeQIT.Wiretap.powChannel N 0)).snd.prob y = 1 := by
            have s := (WiretapFeedback.jointLaw r (WildeQIT.Wiretap.powChannel N 0)).snd.sum_eq_one
            rwa [Fintype.sum_subsingleton _ y] at s
          rw [this, Real.logb_one, mul_zero]
        rw [a, b, sub_zero]
      have nR : (0:ℝ) < n := by exact_mod_cast n0
      rw [mul_comm, ← le_div_iff₀ nR]
      refine ciSup_le (fun r1 => ?_)
      rw [le_div_iff₀ nR, mul_comm]
      refine le_trans (le_of_eq ?_) (le_ciSup (bdd (WildeQIT.Wiretap.powChannel N n)) (r1.iid n))
      set J := WiretapFeedback.jointLaw (r1.iid n) (WildeQIT.Wiretap.powChannel N n) with hJ
      set s1 := (WiretapFeedback.jointLaw r1 N).snd with hs1
      have out : ∀ y, J.snd.prob y = ∏ i, s1.prob (y i) := by
        intro y
        show ∑ x : Fin n → α, (∏ i, r1.prob (x i)) * ∏ i, (N (x i)).prob (y i) = ∏ i, ∑ a, r1.prob a * (N a).prob (y i)
        rw [Fintype.prod_sum (fun i a => r1.prob a * (N a).prob (y i))]
        exact Finset.sum_congr rfl (fun x _ => Finset.prod_mul_distrib.symm)
      have Hout : WildeQIT.entropy J.snd = ∑ _i : Fin n, WildeQIT.entropy s1 := by
        have hm : ∀ (i : Fin n) b, s1.prob b = ∑ y ∈ Finset.univ.filter (fun y : Fin n → β => y i = b), J.snd.prob y := by
          intro i b
          rw [Finset.sum_filter]
          have := marg (fun _ b => s1.prob b) (fun _ => s1.sum_eq_one) i (fun c => if c = b then 1 else 0)
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
          simp only [out]
          exact this.symm
        have c := cross J.snd (fun _ => s1) hm (fun y h i => by
          refine lt_of_le_of_ne (s1.nonneg _) (fun e => h.ne' ?_)
          rw [out]
          exact Finset.prod_eq_zero (Finset.mem_univ i) e.symm)
        rw [← c]
        unfold WildeQIT.entropy
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by rw [out])
      have cond : ∑ x, (r1.iid n).prob x * WildeQIT.entropy (WildeQIT.Wiretap.powChannel N n x)
          = ∑ _i : Fin n, ∑ a, r1.prob a * WildeQIT.entropy (N a) := by
        simp only [pw, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have sp : ∑ x : Fin n → α, (∏ k, r1.prob (x k)) * WildeQIT.entropy (N (x i)) = ∑ a, r1.prob a * WildeQIT.entropy (N a) := by
          have e : ∀ x : Fin n → α, (∏ k, r1.prob (x k)) * WildeQIT.entropy (N (x i))
              = ∏ k, r1.prob (x k) * (if k = i then WildeQIT.entropy (N (x k)) else 1) := by
            intro x
            rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
          rw [Finset.sum_congr rfl (fun x _ => e x), ← Fintype.prod_sum (fun k a => r1.prob a * (if k = i then WildeQIT.entropy (N a) else 1))]
          have each : ∀ k, ∑ a, r1.prob a * (if k = i then WildeQIT.entropy (N a) else 1)
              = if k = i then ∑ a, r1.prob a * WildeQIT.entropy (N a) else 1 := by
            intro k
            by_cases h : k = i
            · simp only [if_pos h]
            · simp only [if_neg h, mul_one, r1.sum_eq_one]
          rw [Finset.prod_congr rfl (fun k _ => each k), Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
        exact sp
      have f := WCB.formula (r1.iid n) (WildeQIT.Wiretap.powChannel N n)
      rw [← hJ, cond, Hout] at f
      rw [f, WCB.formula r1 N, ← hs1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have ev : (fun n : ℕ => WildeQIT.Wiretap.channelMutualInfo (WildeQIT.Wiretap.powChannel N n) / n)
      =ᶠ[atTop] fun _ => WildeQIT.Wiretap.channelMutualInfo N := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nR : (n:ℝ) ≠ 0 := by positivity
    rw [key, mul_div_cancel_left₀ _ nR]
  exact tendsto_const_nhds.congr' ev.symm


end WildeQIT.Wiretap

