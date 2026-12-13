-- Prove2me | solution 1 for KLP2012.Bridges.delayedDividendRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:47.412969+00:00
-- url     : https://prove2.me/submissions/1e370537-36c9-4484-8e99-b4cca39519c6

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (hδ : 0≤δ) (s : ℝ≥0) :
    let l (t : ℝ≥0) (_ : Ω) := if s<t then δ else 0
    KLP2012.AdmissibleRate X x δ l ∧
    ∀ t (ω : Ω),KLP2012.cumulative l t ω=δ*max 0 ((t:ℝ)-(s:ℝ)) := by
  intro l
  have hC (t : ℝ≥0) (ω : Ω) : KLP2012.cumulative l t ω=δ*max 0 ((t:ℝ)-(s:ℝ)) := by
    unfold KLP2012.cumulative
    have hh := intervalIntegral.integral_of_le (f:=fun r : ℝ=>l r.toNNReal ω) (μ:=volume) (show (0:ℝ) ≤ (t:ℝ) from t.2)
    rw [hh]
    have hE (r : ℝ) (hr : r∈Ioc (0:ℝ) (t:ℝ)) :
        l r.toNNReal ω=(Ioi (s:ℝ)).indicator (fun _=>δ) r := by
      have e : s<r.toNNReal ↔ (s:ℝ)<r := by
        rw [←NNReal.coe_lt_coe,Real.coe_toNNReal r hr.1.le]
      simp [l,e,indicator_apply]
    rw [setIntegral_congr_fun measurableSet_Ioc hE,integral_indicator measurableSet_Ioi]
    by_cases h : s≤t
    · have he : Ioi (s:ℝ) ∩ Ioc (0:ℝ) (t:ℝ)=Ioc (s:ℝ) (t:ℝ) := by
        ext r; constructor
        · rintro ⟨h₁,h₂⟩; exact ⟨h₁,h₂.2⟩
        · intro hr; exact ⟨hr.1,lt_of_le_of_lt s.2 hr.1,hr.2⟩
      rw [Measure.restrict_restrict measurableSet_Ioi,he,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),
        max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
      ring
    · have he : Ioi (s:ℝ) ∩ Ioc (0:ℝ) (t:ℝ)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro r ⟨ha,hb⟩
        exact h (NNReal.coe_le_coe.mp (ha.le.trans hb.2))
      rw [Measure.restrict_restrict measurableSet_Ioi,he,max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge h)))]
      simp
  refine ⟨⟨?_,?_,?_⟩,hC⟩
  · exact measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  · intro t ω
    by_cases ht : s<t <;> simp [l,ht,hδ]
  · intro t
    have H : KLP2012.cumulative l t = fun _ : Ω=>δ*max 0 ((t:ℝ)-(s:ℝ)) := funext (hC t)
    rw [H]
    exact measurable_const
