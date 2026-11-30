-- Prove2me | solution 1 for WildeQIT.Wiretap.channelMutualInfo_additive
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:44:06.265225+00:00
-- url     : https://prove2.me/submissions/dff83e9c-d7d1-4c63-b0c5-9e52eadd2bb7

import Definitions.hex_bd.hex_a2.Def_WildeQIT_Wiretap_channelMutualInfo
import Definitions.hex_da.hex_30.Def_WildeQIT_Wiretap_prodChannel
import Mathlib.Tactic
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

end WCB
end

namespace WildeQIT.Wiretap

open WildeQIT

/-- **Theorem 13.1.1 (Additivity of Mutual Information of Classical Channels).**
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.1.1, (13.17),
p. 391: the mutual information of the classical joint channel `N₁ ⊗ N₂` is the sum of their
individual mutual informations, `I(N₁ ⊗ N₂) = I(N₁) + I(N₂)`.

The joint channel's input distributions range over all distributions on pairs `(x₁, x₂)`
(correlated inputs, (13.16)).

**Formalization Note.** Finite alphabets; `I(N)` is the supremum of `channelMutualInfo`. The input
alphabets are nonempty (otherwise no input distribution exists and the book's quantity is
undefined). -/
theorem _root_.solution {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] [Nonempty α₁] [Nonempty α₂]
    (N₁ : Channel α₁ β₁) (N₂ : Channel α₂ β₂) :
    channelMutualInfo (prodChannel N₁ N₂) = channelMutualInfo N₁ + channelMutualInfo N₂  := by
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  -- I = H(Y) - H(Y|X)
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
  have ne : ∀ (a : Type) [Fintype a] [Nonempty a], Nonempty (WildeQIT.FinDist a) := by
    intro a _ _
    obtain ⟨a0⟩ := ‹Nonempty a›
    refine ⟨⟨fun x => if x = a0 then 1 else 0, fun x => by split_ifs <;> norm_num, ?_⟩⟩
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  haveI := ne α₁
  haveI := ne α₂
  haveI := ne (α₁ × α₂)
  -- conditional entropy of a product channel splits
  have hprod : ∀ x : α₁ × α₂, WildeQIT.entropy (WildeQIT.Wiretap.prodChannel N₁ N₂ x) = WildeQIT.entropy (N₁ x.1) + WildeQIT.entropy (N₂ x.2) := by
    intro x
    have t : ∀ y : β₁ × β₂, ((N₁ x.1).prod (N₂ x.2)).prob y * Real.logb 2 (((N₁ x.1).prod (N₂ x.2)).prob y)
        = ((N₁ x.1).prob y.1 * Real.logb 2 ((N₁ x.1).prob y.1)) * (N₂ x.2).prob y.2
          + (N₁ x.1).prob y.1 * ((N₂ x.2).prob y.2 * Real.logb 2 ((N₂ x.2).prob y.2)) := by
      intro y
      show ((N₁ x.1).prob y.1 * (N₂ x.2).prob y.2) * Real.logb 2 ((N₁ x.1).prob y.1 * (N₂ x.2).prob y.2) = _
      rcases eq_or_ne ((N₁ x.1).prob y.1) 0 with h | h
      · rw [h]; simp
      rcases eq_or_ne ((N₂ x.2).prob y.2) 0 with h' | h'
      · rw [h']; simp
      rw [Real.logb_mul h h']; ring
    show WildeQIT.entropy ((N₁ x.1).prod (N₂ x.2)) = _
    unfold WildeQIT.entropy
    rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, (N₂ x.2).sum_eq_one, (N₁ x.1).sum_eq_one, mul_one, one_mul]
    ring
  unfold WildeQIT.Wiretap.channelMutualInfo
  apply le_antisymm
  · refine ciSup_le (fun r => ?_)
    set J := WiretapFeedback.jointLaw r (WildeQIT.Wiretap.prodChannel N₁ N₂) with hJ
    have m1 : ∀ y1, J.snd.fst.prob y1 = (WiretapFeedback.jointLaw r.fst N₁).snd.prob y1 := by
      intro y1
      show ∑ y2, ∑ x : α₁ × α₂, r.prob x * ((N₁ x.1).prob y1 * (N₂ x.2).prob y2) = ∑ x1, r.fst.prob x1 * (N₁ x1).prob y1
      rw [Finset.sum_comm]
      have : ∀ x : α₁ × α₂, ∑ y2, r.prob x * ((N₁ x.1).prob y1 * (N₂ x.2).prob y2) = r.prob x * (N₁ x.1).prob y1 := by
        intro x
        rw [← Finset.mul_sum, ← Finset.mul_sum, (N₂ x.2).sum_eq_one, mul_one]
      rw [Finset.sum_congr rfl (fun x _ => this x)]
      exact WCB.sum_fst r (fun x1 => (N₁ x1).prob y1)
    have m2 : ∀ y2, J.snd.snd.prob y2 = (WiretapFeedback.jointLaw r.snd N₂).snd.prob y2 := by
      intro y2
      show ∑ y1, ∑ x : α₁ × α₂, r.prob x * ((N₁ x.1).prob y1 * (N₂ x.2).prob y2) = ∑ x2, r.snd.prob x2 * (N₂ x2).prob y2
      rw [Finset.sum_comm]
      have : ∀ x : α₁ × α₂, ∑ y1, r.prob x * ((N₁ x.1).prob y1 * (N₂ x.2).prob y2) = r.prob x * (N₂ x.2).prob y2 := by
        intro x
        rw [← Finset.mul_sum, ← Finset.sum_mul, (N₁ x.1).sum_eq_one, one_mul]
      rw [Finset.sum_congr rfl (fun x _ => this x)]
      exact WCB.sum_snd r (fun x2 => (N₂ x2).prob y2)
    have h1 : WildeQIT.entropy J.snd.fst = WildeQIT.entropy (WiretapFeedback.jointLaw r.fst N₁).snd := by
      unfold WildeQIT.entropy; simp only [m1]
    have h2 : WildeQIT.entropy J.snd.snd = WildeQIT.entropy (WiretapFeedback.jointLaw r.snd N₂).snd := by
      unfold WildeQIT.entropy; simp only [m2]
    have sa := WCB.subadd J.snd
    rw [h1, h2] at sa
    have cond : ∑ x, r.prob x * WildeQIT.entropy (WildeQIT.Wiretap.prodChannel N₁ N₂ x)
        = ∑ x1, r.fst.prob x1 * WildeQIT.entropy (N₁ x1) + ∑ x2, r.snd.prob x2 * WildeQIT.entropy (N₂ x2) := by
      simp only [hprod, mul_add, Finset.sum_add_distrib]
      rw [WCB.sum_fst r (fun x1 => WildeQIT.entropy (N₁ x1)), WCB.sum_snd r (fun x2 => WildeQIT.entropy (N₂ x2))]
    have a := le_ciSup (bdd N₁) r.fst
    have b := le_ciSup (bdd N₂) r.snd
    have f := form r (WildeQIT.Wiretap.prodChannel N₁ N₂)
    rw [← hJ, cond] at f
    rw [form r.fst N₁] at a
    rw [form r.snd N₂] at b
    rw [f]
    linarith
  · refine le_sub_iff_add_le.1 (ciSup_le (fun r1 => ?_))
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine ciSup_le (fun r2 => ?_)
    rw [le_sub_iff_add_le, add_comm]
    refine le_trans (le_of_eq ?_) (le_ciSup (bdd (WildeQIT.Wiretap.prodChannel N₁ N₂)) (r1.prod r2))
    set J := WiretapFeedback.jointLaw (r1.prod r2) (WildeQIT.Wiretap.prodChannel N₁ N₂) with hJ
    have out : ∀ y : β₁ × β₂, J.snd.prob y = ((WiretapFeedback.jointLaw r1 N₁).snd.prod (WiretapFeedback.jointLaw r2 N₂).snd).prob y := by
      intro y
      show ∑ x : α₁ × α₂, (r1.prob x.1 * r2.prob x.2) * ((N₁ x.1).prob y.1 * (N₂ x.2).prob y.2)
        = (∑ x1, r1.prob x1 * (N₁ x1).prob y.1) * (∑ x2, r2.prob x2 * (N₂ x2).prob y.2)
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have Hout : WildeQIT.entropy J.snd = WildeQIT.entropy (WiretapFeedback.jointLaw r1 N₁).snd + WildeQIT.entropy (WiretapFeedback.jointLaw r2 N₂).snd := by
      set s1 := (WiretapFeedback.jointLaw r1 N₁).snd with hs1
      set s2 := (WiretapFeedback.jointLaw r2 N₂).snd with hs2
      have t : ∀ y : β₁ × β₂, (s1.prod s2).prob y * Real.logb 2 ((s1.prod s2).prob y)
          = (s1.prob y.1 * Real.logb 2 (s1.prob y.1)) * s2.prob y.2 + s1.prob y.1 * (s2.prob y.2 * Real.logb 2 (s2.prob y.2)) := by
        intro y
        show (s1.prob y.1 * s2.prob y.2) * Real.logb 2 (s1.prob y.1 * s2.prob y.2) = _
        rcases eq_or_ne (s1.prob y.1) 0 with h | h
        · rw [h]; simp
        rcases eq_or_ne (s2.prob y.2) 0 with h' | h'
        · rw [h']; simp
        rw [Real.logb_mul h h']; ring
      unfold WildeQIT.entropy
      simp only [out]
      rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, s2.sum_eq_one, s1.sum_eq_one, mul_one, one_mul]
      ring
    have cond : ∑ x, (r1.prod r2).prob x * WildeQIT.entropy (WildeQIT.Wiretap.prodChannel N₁ N₂ x)
        = ∑ x1, r1.prob x1 * WildeQIT.entropy (N₁ x1) + ∑ x2, r2.prob x2 * WildeQIT.entropy (N₂ x2) := by
      simp only [hprod, mul_add, Finset.sum_add_distrib]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      show ∑ x1, ∑ x2, (r1.prob x1 * r2.prob x2) * WildeQIT.entropy (N₁ x1) + ∑ x1, ∑ x2, (r1.prob x1 * r2.prob x2) * WildeQIT.entropy (N₂ x2) = _
      congr 1
      · refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum, r2.sum_eq_one, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        rw [← Finset.sum_mul, ← Finset.sum_mul, r1.sum_eq_one, one_mul]
    have f := form (r1.prod r2) (WildeQIT.Wiretap.prodChannel N₁ N₂)
    rw [← hJ, cond, Hout] at f
    rw [f, form r1 N₁, form r2 N₂]
    ring


end WildeQIT.Wiretap

