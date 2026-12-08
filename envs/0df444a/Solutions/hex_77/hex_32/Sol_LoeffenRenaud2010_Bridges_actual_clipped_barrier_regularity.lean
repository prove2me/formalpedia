-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_clipped_barrier_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:23:34.674886+00:00
-- url     : https://prove2.me/submissions/4d6cae27-d35b-4a11-96f8-89728cf33847

import Theorems.hex_15.hex_cc.Thm_LoeffenRenaud2010_Bridges_actual_raw_barrier_regularity
import Theorems.hex_46.hex_13.Thm_LoeffenRenaud2010_Bridges_barrier_clip_regularity
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b)
    (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t) (hN : ∀ t < 0, W t=0)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hP : ∀ t > 0, 0 < deriv W t)
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
      LoeffenRenaud2010.LocallyLipschitzDerivative v := by
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let B := LoeffenRenaud2010.base W q m S K
  let A := LoeffenRenaud2010.A W q m S K
  let F := LoeffenRenaud2010.F W q m S K
  let g := fun t => B t+F b*W t
  obtain ⟨hBC,hB2,hLip⟩ :=
    LoeffenRenaud2010.Bridges.actual_raw_barrier_regularity W q m S K hM h0 hN hC hC1 hL
  have hV : v = fun t => if t ≤ b then g t else t-b+g b := by
    funext t
    by_cases hn : t < 0
    · have htb := hn.le.trans hb
      simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,LoeffenRenaud2010.base,hN t hn]
    · by_cases htb : t ≤ b
      · simp [v,LoeffenRenaud2010.barrierValue,hn,htb,g,B,F]
      · simp only [v,LoeffenRenaud2010.barrierValue,if_neg hn,if_neg htb,g,B,F]
        ring
  have hVC : ContinuousOn v (Ici 0) := by
    have hg : ContinuousOn g (Ici 0) := hBC.add (continuous_const.continuousOn.mul hC)
    have hmp : MapsTo (fun t : ℝ => min t b) (Ici 0) (Ici 0) :=
      fun t ht => le_min ht hb
    have hmin : Continuous (fun t : ℝ => min t b) := continuous_id.min continuous_const
    have hmax : Continuous (fun t : ℝ => max (t-b) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    refine ((hg.comp hmin.continuousOn hmp).add hmax.continuousOn).congr (fun t _ => ?_)
    rw [hV]
    change (if t ≤ b then g t else t-b+g b) = g (min t b)+max (t-b) 0
    by_cases ht : t ≤ b
    · simp [ht,min_eq_left ht,max_eq_right (sub_nonpos.mpr ht)]
    · have ht' := lt_of_not_ge ht
      simp only [if_neg ht,min_eq_right ht'.le,max_eq_left (sub_nonneg.mpr ht'.le)]
      ring
  change ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
    LoeffenRenaud2010.LocallyLipschitzDerivative v
  refine ⟨hVC,?_⟩
  by_cases hb0 : b = 0
  · have hEq : EqOn (fun t => t-b+g b) v (Ioi 0) := by
      intro t ht
      rw [hV]
      exact (if_neg (not_le_of_gt (show b<t by rwa [hb0]))).symm
    have hreg : ContDiffOn ℝ 1 (fun t : ℝ => t-b+g b) (Ioi 0) := by fun_prop
    refine ⟨hreg.congr (fun t ht => (hEq ht).symm),?_⟩
    intro a c ha hac
    have hd (t : ℝ) (ht : 0 < t) : deriv v t=1 := by
      have H : HasDerivAt (fun z : ℝ => z-b+g b) 1 t :=
        ((hasDerivAt_id t).sub_const b).add_const (g b)
      apply (H.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds ht] with z hz
      exact (hEq hz).symm
    refine ⟨0,le_rfl,fun u hu w hw => ?_⟩
    rw [hd u (ha.trans_le hu.1),hd w (ha.trans_le hw.1)]
    simp
  have hbpos := lt_of_le_of_ne hb (Ne.symm hb0)
  have hg1 : ContDiffOn ℝ 1 g (Ioi 0) := (hB2.of_le (by norm_num)).add (contDiffOn_const.mul hC1)
  have hWb : HasDerivAt W (deriv W b) b :=
    ((hC1.differentiableOn (by norm_num) b hbpos).differentiableAt (Ioi_mem_nhds hbpos)).hasDerivAt
  have hd := ((LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).2 b hbpos).add
    (hWb.const_mul (F b))
  have he : F b*deriv W b=1-A b := by
    have H : F b=(1-A b)/deriv W b := by
      simp [F,A,LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,hbpos.ne',AvramDividend.Classical.divE]
    rw [H,div_mul_cancel₀ _ (hP b hbpos).ne']
  have ht : HasDerivAt g 1 b := by rw [he,show A b+(1-A b)=1 by ring] at hd; exact hd
  rw [hV]
  exact LoeffenRenaud2010.Bridges.barrier_clip_regularity g b hbpos hg1 (hLip (F b)) ht
