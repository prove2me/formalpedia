-- Prove2me | solution 1 for WildeQIT.PinskerRefined.condMutualInfo_eq_relEntropy_markovLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:53.382055+00:00
-- url     : https://prove2.me/submissions/a4a138cb-5490-4fc9-9670-8624a8e3187e

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_25.hex_87.Def_WildeQIT_condMutualInfo
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist
import Definitions.hex_4c.hex_8c.Def_WildeQIT_relEntropy
import Definitions.hex_69.hex_1d.Def_WildeQIT_PinskerRefined_markovLaw
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open WildeQIT Finset

namespace WildeQIT.PRAux

lemma mul_logb_div' (a b : ℝ) (hb : b ≠ 0) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · rw [Real.logb_div h hb]; ring

lemma mul_logb_div (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · exact mul_logb_div' a b (h.trans_le hab).ne'

lemma mul_logb_div_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : a ≤ c) :
    a * Real.logb 2 (a / (b * c)) =
      a * Real.logb 2 a - a * Real.logb 2 b - a * Real.logb 2 c := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · have hb' : b ≠ 0 := (h.trans_le hb).ne'
    have hc' : c ≠ 0 := (h.trans_le hc).ne'
    rw [Real.logb_div h.ne' (mul_ne_zero hb' hc'), Real.logb_mul hb' hc']; ring

lemma binaryEntropy_eq (t : ℝ) : binaryEntropy t = (Real.log 2)⁻¹ • Real.binEntropy t := by
  unfold binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv, smul_eq_mul]
  ring

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have h := Real.strictConcave_binEntropy.concaveOn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : binaryEntropy = fun t => (Real.log 2)⁻¹ • Real.binEntropy t := by
    funext t; exact binaryEntropy_eq t
  rw [this]
  exact h.smul (inv_nonneg.2 h2.le)

lemma binaryEntropy_jensen {ι : Type} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, w i * binaryEntropy (t i) ≤ binaryEntropy (∑ i ∈ s, w i * t i) := by
  simpa [smul_eq_mul] using concaveOn_binaryEntropy.le_map_sum hw hw1 ht

lemma half_traceDist_mem {α : Type} [Fintype α] (p q : FinDist α) :
    1 / 2 * classicalTraceDist p.prob q.prob ∈ Set.Icc (0:ℝ) 1 := by
  unfold classicalTraceDist
  have h0 : 0 ≤ ∑ x, |p.prob x - q.prob x| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ x, |p.prob x - q.prob x| ≤ ∑ x, (p.prob x + q.prob x) :=
    sum_le_sum fun x _ => by
      rw [abs_le]; constructor <;> linarith [p.nonneg x, q.nonneg x]
  rw [sum_add_distrib, p.sum_eq_one, q.sum_eq_one] at h1
  constructor <;> linarith

lemma condEntropy_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    condEntropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) +
      ∑ y, p.snd.prob y * Real.logb 2 (p.snd.prob y) := by
  unfold condEntropy
  have hle : ∀ x y, p.prob (x, y) ≤ p.snd.prob y := fun x y => by
    simp only [FinDist.snd_prob]
    exact single_le_sum (f := fun x => p.prob (x, y)) (fun i _ => p.nonneg _) (mem_univ x)
  simp_rw [mul_logb_div _ _ (p.nonneg _) (hle _ _), sum_sub_distrib]
  rw [sum_comm (f := fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y))]
  simp_rw [← sum_mul]
  simp only [FinDist.snd_prob]
  ring

lemma entropy_pair {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    entropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) := by
  unfold entropy; rw [Fintype.sum_prod_type]

lemma mutualInfo_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p = entropy p.fst + entropy p.snd - entropy p := by
  unfold mutualInfo
  rw [condEntropy_eq, entropy_pair]
  unfold entropy
  ring

end WildeQIT.PRAux


open WildeQIT Finset WildeQIT.PRAux WildeQIT.PinskerRefined

lemma mul_logb_markov (a b c d : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) :
    a * Real.logb 2 (a / (b * c / d)) =
      a * Real.logb 2 a - a * Real.logb 2 b - a * Real.logb 2 c + a * Real.logb 2 d := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · have hb' : b ≠ 0 := (h.trans_le hb).ne'
    have hc' : c ≠ 0 := (h.trans_le hc).ne'
    have hd' : d ≠ 0 := (h.trans_le hd).ne'
    rw [Real.logb_div h.ne' (div_ne_zero (mul_ne_zero hb' hc') hd'),
      Real.logb_div (mul_ne_zero hb' hc') hd', Real.logb_mul hb' hc']; ring

theorem solution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : FinDist (α × β × γ)) :
    relEntropy p (markovLaw p).prob = ((condMutualInfo p : ℝ) : EReal) := by
  set A : α → γ → ℝ := fun x z => ∑ y, p.prob (x, y, z) with hAdef
  set B : β → γ → ℝ := fun y z => ∑ x, p.prob (x, y, z) with hBdef
  set C : γ → ℝ := fun z => ∑ y, ∑ x, p.prob (x, y, z) with hCdef
  have hpA : ∀ x y z, p.prob (x, y, z) ≤ A x z := fun x y z =>
    single_le_sum (f := fun t => p.prob (x, t, z)) (fun t _ => p.nonneg _) (mem_univ y)
  have hpB : ∀ x y z, p.prob (x, y, z) ≤ B y z := fun x y z =>
    single_le_sum (f := fun t => p.prob (t, y, z)) (fun t _ => p.nonneg _) (mem_univ x)
  have hBC : ∀ y z, B y z ≤ C z := fun y z =>
    single_le_sum (f := fun t => B t z) (fun t _ => sum_nonneg fun _ _ => p.nonneg _) (mem_univ y)
  have hpC : ∀ x y z, p.prob (x, y, z) ≤ C z := fun x y z => (hpB x y z).trans (hBC y z)
  have hmk : ∀ x y z, (markovLaw p).prob (x, y, z) = A x z * B y z / C z := fun x y z => rfl
  have hsupp : Function.support p.prob ⊆ Function.support (markovLaw p).prob := by
    rintro ⟨x, y, z⟩ h
    have hp : 0 < p.prob (x, y, z) := lt_of_le_of_ne (p.nonneg _) (Ne.symm h)
    simp only [Function.mem_support, hmk]
    exact div_ne_zero (mul_ne_zero (hp.trans_le (hpA x y z)).ne' (hp.trans_le (hpB x y z)).ne')
      (hp.trans_le (hpC x y z)).ne'
  rw [relEntropy, if_pos hsupp]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hmk,
    mul_logb_markov _ _ _ _ (p.nonneg _) (hpA _ _ _) (hpB _ _ _) (hpC _ _ _)]
  unfold condMutualInfo
  rw [condEntropy_eq, condEntropy_eq]
  simp only [FinDist.margYZ_prob, FinDist.snd_prob, FinDist.groupY_XZ_prob, Fintype.sum_prod_type]
  -- express all pieces as triple sums Σ x Σ y Σ z
  have e1 : ∑ y, ∑ z, (∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ x, p.prob (x, y, z)) =
      ∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.logb 2 (B y z) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul]
  have e2 : ∑ z, (∑ y, ∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ y, ∑ x, p.prob (x, y, z)) =
      ∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.logb 2 (C z) := by
    have : ∀ z, (∑ y, ∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ y, ∑ x, p.prob (x, y, z)) =
        ∑ x, ∑ y, p.prob (x, y, z) * Real.logb 2 (C z) := by
      intro z
      simp only [sum_mul]
      rw [sum_comm]
    rw [sum_congr rfl fun z _ => this z, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have e3 : ∑ y, ∑ x, ∑ z, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z)) =
      ∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z)) := sum_comm
  have e4 : ∑ x, ∑ z, (∑ y, p.prob (x, y, z)) * Real.logb 2 (∑ y, p.prob (x, y, z)) =
      ∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.logb 2 (A x z) := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul]
  rw [e1, e2, e3, e4]
  simp only [sum_add_distrib, sum_sub_distrib]
  ring
