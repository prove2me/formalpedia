-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveResidueAdjacentRoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:08.900999+00:00
-- url     : https://prove2.me/submissions/e59edc98-ce68-49eb-851f-a30c2566c58c

import Mathlib
import Theorems.hex_7e.hex_13.Thm_RefractedLevy2010_Bridges_positiveResiduePoleSigns

open Set Finset Filter
open scoped Topology BigOperators
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (ha : Function.Injective a) (hb : ∀ i, 0 < b i) (c : ℝ)
    (l r : ι) (hlr : a l < a r) (hGap : ∀ i, a i ≤ a l ∨ a r ≤ a i) :
    let F (t : ℝ) := c - ∑ i,b i/(t-a i)
    ∃! t : ℝ, t ∈ Ioo (a l) (a r) ∧ F t = 0 := by
  intro F
  let d := (a r-a l)/3
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨u,hu,hFu⟩ := (RefractedLevy2010.Bridges.positiveResiduePoleSigns a b ha hb c l d hd).2
  obtain ⟨v,hv,hFv⟩ := (RefractedLevy2010.Bridges.positiveResiduePoleSigns a b ha hb c r d hd).1
  change F u < 0 at hFu
  change 0 < F v at hFv
  have huv : u < v := by dsimp [d] at hu hv; linarith [hu.2,hv.1]
  have hAvoid (t : ℝ) (ht : t ∈ Ioo (a l) (a r)) (i : ι) : t-a i ≠ 0 := by
    rcases hGap i with H|H
    · exact sub_ne_zero.mpr (H.trans_lt ht.1).ne'
    · exact sub_ne_zero.mpr (ht.2.trans_le H).ne
  have hC : ContinuousOn F (Icc u v) := by
    have H (i : ι) : ContinuousOn (fun t => b i/(t-a i)) (Icc u v) := by
      apply continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      intro t ht
      exact hAvoid t ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩ i
    have theSum (s : Finset ι) : ContinuousOn (fun t => ∑ i ∈ s,b i/(t-a i)) (Icc u v) := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuousOn_const (c := (0:ℝ)) (s := Icc u v))
      | @insert i s hi ih =>
        have hh := (H i).add ih
        change ContinuousOn (fun t => b i/(t-a i)+∑ j ∈ s,b j/(t-a j)) (Icc u v) at hh
        simpa only [Finset.sum_insert hi] using hh
    exact continuousOn_const.sub (theSum Finset.univ)
  obtain ⟨t,ht,htF⟩ := (intermediate_value_Icc huv.le hC) ⟨hFu.le,hFv.le⟩
  have hmono : StrictMonoOn F (Ioo (a l) (a r)) := by
    intro s hs t ht hst
    have hs' (i : ι) : 0 < (s-a i)*(t-a i) := by
      rcases hGap i with H|H
      · exact mul_pos (sub_pos.mpr (H.trans_lt hs.1)) (sub_pos.mpr (H.trans_lt ht.1))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hs.2.trans_le H)) (sub_neg.mpr (ht.2.trans_le H))
    have H (i : ι) : b i/(t-a i) < b i/(s-a i) := by
      have HH := div_pos (mul_pos (hb i) (sub_pos.mpr hst)) (hs' i)
      have he : b i*(t-s)/((s-a i)*(t-a i)) = b i/(s-a i)-b i/(t-a i) := by
        field_simp [hAvoid s hs i,hAvoid t ht i]
        <;> ring
      rw [he] at HH
      linarith
    have hSum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨l,Finset.mem_univ l⟩
      (fun i _ => H i)
    dsimp only [F]
    linarith
  refine ⟨t,⟨⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩,htF⟩,?_⟩
  intro s hs
  exact (hmono.injOn hs.1 ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩ (hs.2.trans htF.symm))
