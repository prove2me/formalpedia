-- Prove2me | solution 1 for WildeQIT.PinskerRefined.condMutualInfo_eq_sum_slices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:53.934181+00:00
-- url     : https://prove2.me/submissions/b441288b-1384-4707-a368-4738189c2b2e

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


open WildeQIT Finset WildeQIT.PRAux

lemma scaled_negEnt {ι : Type} [Fintype ι] (f g : ι → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hg : ∀ i, g i = f i / c) (hf : ∑ i, f i = c) :
    c * (-∑ i, g i * Real.logb 2 (g i)) =
      -∑ i, f i * Real.logb 2 (f i) + c * Real.logb 2 c := by
  simp_rw [hg]
  have : ∀ i, c * (f i / c * Real.logb 2 (f i / c)) =
      f i * Real.logb 2 (f i) - f i * Real.logb 2 c := by
    intro i
    rw [← mul_logb_div' _ _ hc]
    field_simp
  rw [mul_neg, mul_sum, sum_congr rfl fun i _ => this i, sum_sub_distrib, ← sum_mul, hf]
  ring

theorem solution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : FinDist (α × β × γ)) :
    ∃ r : γ → FinDist (α × β),
      (∀ x y z, p.margYZ.snd.prob z * (r z).prob (x, y) = p.prob (x, y, z)) ∧
        condMutualInfo p = ∑ z, p.margYZ.snd.prob z * mutualInfo (r z) := by
  classical
  set C : γ → ℝ := fun z => p.margYZ.snd.prob z with hCdef
  have hCe : ∀ z, C z = ∑ y, ∑ x, p.prob (x, y, z) := fun z => rfl
  have hCxy : ∀ z, ∑ x, ∑ y, p.prob (x, y, z) = C z := fun z => by rw [hCe, sum_comm]
  have hp0 : ∀ z, C z = 0 → ∀ x y, p.prob (x, y, z) = 0 := by
    intro z hz x y
    have h1 : ∑ x, ∑ y, p.prob (x, y, z) = 0 := by rw [hCxy, hz]
    have h2 := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => p.nonneg (x, y, z))).1
      h1 x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg (fun y _ => p.nonneg (x, y, z))).1 h2 y (mem_univ y)
  have hslice : ∀ z, ∃ q : FinDist (α × β),
      C z ≠ 0 → ∀ x y, q.prob (x, y) = p.prob (x, y, z) / C z := by
    intro z
    by_cases hz : C z = 0
    · exact ⟨p.margXY, fun h => absurd hz h⟩
    · refine ⟨⟨fun xy => p.prob (xy.1, xy.2, z) / C z, fun xy => div_nonneg (p.nonneg _)
        (p.margYZ.snd.nonneg z), ?_⟩, fun _ x y => rfl⟩
      rw [Fintype.sum_prod_type]
      simp_rw [← sum_div]
      rw [hCxy, div_self hz]
  choose r hr using hslice
  refine ⟨r, ?_, ?_⟩
  · intro x y z
    by_cases hz : C z = 0
    · change C z * _ = _
      rw [hz, hp0 z hz x y, zero_mul]
    · change C z * _ = _
      rw [hr z hz x y]; field_simp
  -- per-slice identity
  have key : ∀ z, C z * mutualInfo (r z) =
      -∑ y, (∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ x, p.prob (x, y, z))
      - ∑ x, (∑ y, p.prob (x, y, z)) * Real.logb 2 (∑ y, p.prob (x, y, z))
      + ∑ x, ∑ y, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z))
      + C z * Real.logb 2 (C z) := by
    intro z
    by_cases hz : C z = 0
    · simp [hz, hp0 z hz]
    · rw [mutualInfo_eq, mul_sub, mul_add]
      have h1 : C z * entropy (r z).fst =
          -∑ x, (∑ y, p.prob (x, y, z)) * Real.logb 2 (∑ y, p.prob (x, y, z)) +
            C z * Real.logb 2 (C z) := by
        unfold entropy
        apply scaled_negEnt _ _ _ hz
        · intro x; simp only [FinDist.fst_prob, hr z hz, ← sum_div]
        · exact hCxy z
      have h2 : C z * entropy (r z).snd =
          -∑ y, (∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ x, p.prob (x, y, z)) +
            C z * Real.logb 2 (C z) := by
        unfold entropy
        apply scaled_negEnt _ _ _ hz
        · intro y; simp only [FinDist.snd_prob, hr z hz, ← sum_div]
        · exact (hCe z).symm
      have h3 : C z * entropy (r z) =
          -∑ x, ∑ y, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z)) +
            C z * Real.logb 2 (C z) := by
        unfold entropy
        rw [scaled_negEnt (fun xy : α × β => p.prob (xy.1, xy.2, z)) _ _ hz]
        · rw [Fintype.sum_prod_type]
        · intro xy; exact hr z hz xy.1 xy.2
        · rw [Fintype.sum_prod_type]; exact hCxy z
      rw [h1, h2, h3]; ring
  rw [sum_congr rfl fun z _ => key z]
  unfold condMutualInfo
  rw [condEntropy_eq, condEntropy_eq]
  simp only [FinDist.margYZ_prob, FinDist.snd_prob, FinDist.groupY_XZ_prob, Fintype.sum_prod_type]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  have e1 : ∑ y, ∑ z, (∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ x, p.prob (x, y, z)) =
      ∑ z, ∑ y, (∑ x, p.prob (x, y, z)) * Real.logb 2 (∑ x, p.prob (x, y, z)) := sum_comm
  have e3 : ∑ y, ∑ x, ∑ z, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z)) =
      ∑ z, ∑ x, ∑ y, p.prob (x, y, z) * Real.logb 2 (p.prob (x, y, z)) := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    exact sum_comm
  have e4 : ∑ x, ∑ z, (∑ y, p.prob (x, y, z)) * Real.logb 2 (∑ y, p.prob (x, y, z)) =
      ∑ z, ∑ x, (∑ y, p.prob (x, y, z)) * Real.logb 2 (∑ y, p.prob (x, y, z)) := sum_comm
  rw [e1, e3, e4]
  simp only [hCe]
  ring
