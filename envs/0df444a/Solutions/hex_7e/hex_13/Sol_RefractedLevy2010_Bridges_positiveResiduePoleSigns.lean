-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveResiduePoleSigns
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:13.866603+00:00
-- url     : https://prove2.me/submissions/f22813ca-58b2-4f5b-841c-2458a1f731f4

import Mathlib

open Set Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (ha : Function.Injective a) (hb : ∀ i, 0 < b i)
    (c : ℝ) (i : ι) (d : ℝ) (hd : 0 < d) :
    let F (t : ℝ) := c-∑ j,b j/(t-a j)
    (∃ t ∈ Ioo (a i-d) (a i), 0 < F t) ∧
      ∃ t ∈ Ioo (a i) (a i+d), F t < 0 := by
  intro F
  let G (t : ℝ) := c-∑ j ∈ Finset.univ.erase i,b j/(t-a j)
  have hGc : ContinuousAt G (a i) := by
    apply continuousAt_const.sub
    have hterm (j : ι) (hj : j ≠ i) : ContinuousAt (fun t => b j/(t-a j)) (a i) :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (fun e => hj (ha e).symm))
    have h (s : Finset ι) (hs : i ∉ s) : ContinuousAt (fun t => ∑ j ∈ s,b j/(t-a j)) (a i) := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const (x := a i) (y := (0 : ℝ)))
      | @insert j s hj ih =>
        have hji : j ≠ i := fun e => hs (mem_insert.mpr (Or.inl e.symm))
        have hsi : i ∉ s := fun H => hs (mem_insert.mpr (Or.inr H))
        have hh := (hterm j hji).add (ih hsi)
        change ContinuousAt (fun t => b j/(t-a j)+∑ k ∈ s,b k/(t-a k)) (a i) at hh
        simpa only [Finset.sum_insert hj] using hh
    exact h (Finset.univ.erase i) (notMem_erase _ _)
  obtain ⟨r,hr,hNear⟩ := Metric.continuousAt_iff.mp hGc 1 zero_lt_one
  let K := |G (a i)|+1
  have hK : 0 < K := by dsimp [K]; positivity
  let e := min (d/2) (min (r/2) (b i/(2*K)))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity [hb i]))
  have hed : e < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have her : e < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have heB : e ≤ b i/(2*K) := (min_le_right _ _).trans (min_le_right _ _)
  have heK : K < b i/e := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*K)).mp heB
    apply (lt_div_iff₀ he).mpr
    nlinarith [mul_pos he hK]
  have hG (t : ℝ) (ht : |t-a i| = e) : -K < G t ∧ G t < K := by
    have H := hNear (x := t) (by simpa only [Real.dist_eq,ht] using her)
    have H' := abs_lt.mp (show |G t-G (a i)| < 1 from H)
    dsimp [K]
    constructor <;> linarith [le_abs_self (G (a i)),neg_le_abs (G (a i)),H'.1,H'.2]
  have heq (t : ℝ) : F t = G t - b i/(t-a i) := by
    dsimp only [F,G]
    rw [← Finset.sum_erase_add Finset.univ (fun j => b j/(t-a j)) (Finset.mem_univ i)]
    ring
  constructor
  · refine ⟨a i-e,⟨by linarith,by linarith⟩,?_⟩
    have hG' := hG (a i-e) (by rw [show a i-e-a i = -e from by ring,abs_neg,abs_of_pos he])
    rw [heq,show a i-e-a i = -e from by ring,div_neg]
    linarith [hG'.1]
  · refine ⟨a i+e,⟨by linarith,by linarith⟩,?_⟩
    have hG' := hG (a i+e) (by rw [add_sub_cancel_left,abs_of_pos he])
    rw [heq,add_sub_cancel_left]
    linarith [hG'.2]
