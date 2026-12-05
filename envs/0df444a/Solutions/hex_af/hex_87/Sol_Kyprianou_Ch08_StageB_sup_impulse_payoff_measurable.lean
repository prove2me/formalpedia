-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_payoff_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:02:27.425079+00:00
-- url     : https://prove2.me/submissions/de7ab4c5-4e59-4ffe-ae01-c3dad194d383

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_27.hex_50.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hb : ∀ (ω : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω}) :
    Measurable (supImpulsePayoff X q θ x a d) := by
  classical
  let g := fun (t : ℝ≥0) (n : ℕ) (ω : Ω) =>
    if n = 0 ∨ tauPlus X (x + (n : ℝ) * d) ω ≤ (t : WithTop ℝ≥0)
    then (n : ℝ) * d else 0
  have hg (t : ℝ≥0) (n : ℕ) : Measurable (g t n) := by
    have hclock := (strict_passage_extended_clocks_measurable X (x + (n : ℝ) * d) hm hr).1
    apply Measurable.ite _ measurable_const measurable_const
    exact (MeasurableSet.const (n = 0)).union
      (measurableSet_le hclock (measurable_const (a := (t : ℝ≥0∞))))
  have hpay (t : ℝ≥0) : Measurable (fun ω => supImpulsePayments X x d t ω) := by
    have he (ω : Ω) : supImpulsePayments X x d t ω = ⨆ n, g t n ω := by
      unfold supImpulsePayments
      change sSup _ = sSup (Set.range fun n => g t n ω)
      congr 1
      ext v
      constructor
      · rintro ⟨n, rfl, hn⟩
        exact ⟨n, if_pos hn⟩
      · rintro ⟨n, rfl⟩
        by_cases hn : n = 0 ∨ tauPlus X (x + (n : ℝ) * d) ω ≤ (t : WithTop ℝ≥0)
        · have hh : g t n ω = (n : ℝ) * d := if_pos hn
          refine ⟨n, hh, ?_⟩
          change n = 0 ∨ tauPlus X (x + g t n ω) ω ≤ (t : WithTop ℝ≥0)
          rw [hh]
          exact hn
        · have hh : g t n ω = 0 := if_neg hn
          exact ⟨0, by simpa only [Nat.cast_zero, zero_mul] using hh, Or.inl rfl⟩
    simp_rw [he]
    exact Measurable.iSup (hg t)
  have hRm (t : ℝ≥0) : Measurable (supImpulseReserve X x a d t) :=
    (measurable_const.add (hm t)).sub (hpay t)
  have hRc (ω : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => supImpulseReserve X x a d s ω) (Ici t) t := by
    have hcont := sup_impulse_payments_right_continuous X ω x d hd (hr ω) (hb ω) t
    exact (continuousWithinAt_const.add (hr ω t)).sub hcont
  let C : Ω → ℝ≥0∞ := fun ω => supImpulseRuin X x a d ω
  have hCm : Measurable C :=
    (strict_passage_extended_clocks_measurable (supImpulseReserve X x a d) 0 hRm hRc).2
  have hJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
    (supImpulseReserve X x a d) hRm hRc
  have hfin : Measurable (fun ω => (C ω).toNNReal) := ENNReal.measurable_toNNReal.comp hCm
  have hval : Measurable (fun ω => supImpulseReserve X x a d (C ω).toNNReal ω) :=
    hJoint.comp (hfin.prodMk measurable_id)
  have hreal := measurable_coe_nnreal_real.comp hfin
  have htest : Measurable (fun ω => if C ω = ⊤ then 0 else
      Real.exp (-q * (((C ω).toNNReal : ℝ≥0) : ℝ) -
        θ * (a - supImpulseReserve X x a d (C ω).toNNReal ω))) :=
    Measurable.ite (measurableSet_eq_fun hCm measurable_const) measurable_const
      (Real.measurable_exp.comp ((measurable_const.mul hreal).sub
        (measurable_const.mul (measurable_const.sub hval))))
  have heq : supImpulsePayoff X q θ x a d = fun ω => if C ω = ⊤ then 0 else
      Real.exp (-q * (C ω).toNNReal - θ * (a - supImpulseReserve X x a d (C ω).toNNReal ω)) := by
    funext ω
    unfold supImpulsePayoff C
    cases supImpulseRuin X x a d ω using WithTop.recTopCoe
    · change (0 : ℝ) = if (⊤ : ℝ≥0∞) = ⊤ then 0 else _
      rw [if_pos rfl]
    · simp [ENNReal.toNNReal_coe]
  rw [heq]
  exact htest
