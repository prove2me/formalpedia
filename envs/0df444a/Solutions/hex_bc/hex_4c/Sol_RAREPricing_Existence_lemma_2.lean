-- Prove2me | solution 1 for RAREPricing.Existence.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:24:19.646645+00:00
-- url     : https://prove2.me/submissions/eb25b753-6c41-46cc-92d7-b2e20e5e12d8

import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Lattice
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point

namespace RAREPricing.Existence

theorem _root_.solution {ι : Type*} [Fintype ι] [Nonempty ι] (ℓ h : ι → ℝ) (hℓh : ∀ j, ℓ j < h j)
    (g : ι → (ι → ℝ) → ℝ) (hg_cont : ∀ j, ContinuousOn (g j) (upperFaces ℓ h))
    (h_total : ∀ x ∈ upperFaces ℓ h, 0 ≤ ∑ j, g j x)
    (h_low : ∀ x ∈ upperFaces ℓ h, ∀ j, x j = ℓ j → g j x ≤ 0) :
    ∃ x ∈ upperFaces ℓ h, ∀ j, 0 ≤ g j x := by
  classical
  let K := stdSimplex ℝ ι
  let I : Finset ι := Finset.univ
  have hn : I.Nonempty := Finset.univ_nonempty
  have hex (t : ι → ℝ) (ht : t ∈ K) : ∃ i, 0 < t i := by
    by_contra! h
    have hz (i : ι) : t i = 0 := le_antisymm (h i) (ht.1 i)
    have h₁ := ht.2
    simpa [hz] using h₁
  let M (t : ι → ℝ) := I.sup' hn t
  have hM (t : ι → ℝ) (ht : t ∈ K) : 0 < M t := by
    obtain ⟨i,hi⟩ := hex t ht
    exact hi.trans_le (Finset.le_sup' t (Finset.mem_univ _))
  have hMc : Continuous M := Continuous.finset_sup'_apply hn (fun i _ => continuous_apply i)
  let x (t : ι → ℝ) (i : ι) := ℓ i + (h i - ℓ i) * (t i / M t)
  have hxc : ContinuousOn x K := continuousOn_pi.mpr fun i =>
    continuousOn_const.add (continuousOn_const.mul
      ((continuous_apply i).continuousOn.div hMc.continuousOn (fun t ht => (hM t ht).ne')))
  have hx (t : ι → ℝ) (ht : t ∈ K) : x t ∈ upperFaces ℓ h := by
    have hω (i : ι) : 0 ≤ t i / M t ∧ t i / M t ≤ 1 :=
      ⟨div_nonneg (ht.1 i) (hM t ht).le,
        (div_le_one (hM t ht)).mpr (Finset.le_sup' t (Finset.mem_univ _))⟩
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hℓh i).le) (hω i).1)
    · have h' := mul_le_mul_of_nonneg_left (hω i).2 (sub_nonneg.mpr (hℓh i).le)
      dsimp [x]
      linarith
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup' hn t
      refine ⟨j,?_⟩
      have hh : t j = M t := hmax.symm
      simp [x,hh,div_self (hM t ht).ne']
  by_contra! hnone
  let a (t : ι → ℝ) (j : ι) := max 0 (-g j (x t))
  let S (t : ι → ℝ) := ∑ j, a t j
  have ha (j : ι) : ContinuousOn (fun t => a t j) K := by
    change ContinuousOn (fun t => (0:ℝ) ⊔ (-g j (x t))) K
    exact ContinuousOn.sup continuousOn_const (((hg_cont j).comp hxc hx).neg)
  have hS : ContinuousOn S K := continuousOn_finsetSum _ (fun j _ => ha j)
  have hpos (t : ι → ℝ) (ht : t ∈ K) : 0 < S t := by
    obtain ⟨j,hj⟩ := hnone (x t) (hx t ht)
    have hja : 0 < a t j := (neg_pos.mpr hj).trans_le (le_max_right _ _)
    exact hja.trans_le (Finset.single_le_sum (f := a t) (fun _ _ => le_max_left _ _) (Finset.mem_univ _))
  let F (t : ι → ℝ) (j : ι) := a t j / S t
  have hF : ContinuousOn F K := continuousOn_pi.mpr fun j =>
    (ha j).div hS (fun t ht => (hpos t ht).ne')
  have hFK : Set.MapsTo F K K := fun t ht =>
    ⟨fun j => div_nonneg (le_max_left _ _) (hpos t ht).le,
      by simp only [F,← Finset.sum_div]; exact div_self (hpos t ht).ne'⟩
  have hKne : K.Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  obtain ⟨t,ht,he⟩ := AGT.brouwer_fixed_point (convex_stdSimplex ℝ ι)
    (isCompact_stdSimplex ℝ ι) hKne F hF hFK
  have hneg (j : ι) (hj : 0 < t j) : g j (x t) < 0 := by
    by_contra! h'
    have h0 := congrFun he j
    simp [F,a,max_eq_left (neg_nonpos.mpr h')] at h0
    exact hj.ne' h0.symm
  have hle (j : ι) : g j (x t) ≤ 0 := by
    by_cases hj : 0 < t j
    · exact (hneg j hj).le
    · have hz : t j = 0 := le_antisymm (le_of_not_gt hj) (ht.1 j)
      exact h_low (x t) (hx t ht) j (by simp [x,hz])
  obtain ⟨j,hj⟩ := hex t ht
  have hsum : ∑ i, g i (x t) < 0 := by
    simpa using (Finset.sum_lt_sum (s := Finset.univ) (g := fun _ => (0:ℝ))
      (fun i _ => hle i) ⟨j,Finset.mem_univ _,hneg j hj⟩)
  exact (not_lt_of_ge (h_total (x t) (hx t ht))) hsum


end RAREPricing.Existence
