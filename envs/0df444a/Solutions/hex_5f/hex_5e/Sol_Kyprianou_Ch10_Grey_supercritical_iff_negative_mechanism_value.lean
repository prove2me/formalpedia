-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.supercritical_iff_negative_mechanism_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:04:45.536315+00:00
-- url     : https://prove2.me/submissions/e1182ff7-36ad-4c9a-9bf8-402d4d641bb6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0) :
    SupercriticalMechanism (Mechanism.psi T) ↔
      ∃ θ : Time, 0 < θ ∧ Mechanism.psi T θ < 0 := by
  let f : Time → EReal := fun θ => ((Mechanism.psi T θ / (θ : ℝ) : ℝ) : EReal)
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hEq (c : EReal) : HasRightSlope (Mechanism.psi T) c ↔
      Tendsto f (nhdsWithin (0 : Time) (Ioi 0)) (nhds c) := by
    simp only [HasRightSlope,h0,EReal.coe_zero,sub_zero,f,EReal.coe_div]
  constructor
  · rintro ⟨c,hc,hn⟩
    have hN := ((hEq c).mp hc).eventually_lt tendsto_const_nhds hn
    have hev : ∀ᶠ θ : Time in nhdsWithin (0 : Time) (Ioi 0), 0 < θ :=
      self_mem_nhdsWithin
    obtain ⟨θ,hθ,hnθ⟩ := (hev.and hN).exists
    refine ⟨θ,hθ,?_⟩
    have hh : Mechanism.psi T θ / (θ : ℝ) < 0 := by
      dsimp [f] at hnθ
      exact_mod_cast hnθ
    by_contra! h
    exact hh.not_ge (div_nonneg h θ.coe_nonneg)
  · rintro ⟨θ,hθ,hneg⟩
    have hv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
    have hm : MonotoneOn f (Ioi (0 : Time)) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with he | he
      · rw [he]
      have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hbr : (a : ℝ) < (b : ℝ) := by exact_mod_cast he
      have H := hv.secant_mono_aux2 (x := (0 : ℝ)) (y := (a : ℝ)) (z := (b : ℝ))
        (by simp) b.coe_nonneg har hbr
      simp only [Real.toNNReal_coe, Real.toNNReal_zero, h0, sub_zero] at H
      dsimp [f]
      exact_mod_cast H
    let c := sInf (f '' Ioi (0 : Time))
    refine ⟨c,(hEq c).mpr (hm.tendsto_nhdsGT (OrderBot.bddBelow _)),?_⟩
    have hcc : c ≤ f θ := sInf_le (show f θ ∈ f '' Ioi (0 : Time) from ⟨θ,hθ,rfl⟩)
    apply hcc.trans_lt
    have hr : Mechanism.psi T θ / (θ : ℝ) < 0 :=
      div_neg_of_neg_of_pos hneg (by exact_mod_cast hθ)
    dsimp [f]
    exact_mod_cast hr
