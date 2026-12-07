-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_infinite_physical_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:47:58.101486+00:00
-- url     : https://prove2.me/submissions/576f3370-2b76-47c6-bd3e-3f599a693a08

import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_7a.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
import Theorems.hex_78.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_occupation_clock_right_continuous_before_positive_band_end
import Theorems.hex_de.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_at_flat_or_infinite_endpoint
import Theorems.hex_ae.hex_4b.Thm_Kyprianou_Ch10_LampertiRepair_signed_compensator_transport_extends_to_infinite_physical_endpoint
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hYm : Measurable (fun t : Time => Y t w))
    (hBand : ∀ t : Time, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (q a : Time) (hq : 0 < q) (c : ℝ)
    (hIntegrable : Progeny.total Y w ≠ ⊤ → IntegrableOn
      (fun r : ℝ => (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal))))
      (Ioi 0) volume) :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A
    let K (r : ℝ) := (Y r.toNNReal w).toReal *
      (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
    let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
    let R := if θ a = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
      (expNegMass q (Y (θ a).toNNReal w)).toReal - ∫ r in Ioc (0 : ℝ) (θ a).toReal, K r
    R = (expNegMass q (U a)).toReal -
      c * ∫ s in Ioc (0 : ℝ) (min (a : Mass) (Progeny.total Y w)).toReal,
        (expNegMass q (U (ENNReal.ofReal s))).toReal := by
  let A := Clock.occupation Y w
  let θ := Clock.inverse A
  let K (r : ℝ) := (Y r.toNNReal w).toReal *
    (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
  let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
  let G (s : ℝ) := (expNegMass q (Y (θ (ENNReal.ofReal s)).toNNReal w)).toReal
  let L := Progeny.total Y w
  have hY' : Measurable (fun r : ℝ => Y r.toNNReal w) := hYm.comp measurable_real_toNNReal
  have hInv (s : Mass) : θ s < ⊤ ↔ s < L :=
    Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny Y w hY' s
  have hFin (t : Time) : A t ≠ ⊤ := by
    obtain ⟨d,D,hd,hdD,hD⟩ := hBand t
    have H : A t ≤ ∫⁻ _ in Icc (0:ℝ) (t:ℝ), (D:Mass) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := (t:ℝ)))] with s hs
      exact (hD s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).2
    apply ne_top_of_le_ne_top _ H
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hTransport (t : Time) :
      (∫ r in Ioc (0:ℝ) (t:ℝ), K r) = c * ∫ s in Ioc 0 (A t).toReal, G s :=
    Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff Y w t hYm (hFin t) q hq c (fun s _ => hBand s)
  have hG_eq (l : Mass) (hl : l ≤ L) (hlFin : l ≠ ⊤) :
      (∫ s in Ioc (0:ℝ) l.toReal, G s) = ∫ s in Ioc 0 l.toReal,
        (expNegMass q (U (ENNReal.ofReal s))).toReal := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hsL : ENNReal.ofReal s < l := by
      rw [← ENNReal.ofReal_toReal hlFin]
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hs.2,hs.1.trans hs.2⟩
    have hsbot : θ (ENNReal.ofReal s) ≠ ⊤ := ne_top_of_lt ((hInv _).mpr (hsL.trans_le hl))
    simp only [U,G,hsbot,if_false]
  change (if θ (a : Mass) = ⊤ then 1 - ∫ r in Ioi (0:ℝ), K r else
      (expNegMass q (Y (θ (a : Mass)).toNNReal w)).toReal -
        ∫ r in Ioc (0:ℝ) (θ (a : Mass)).toReal, K r) =
    (expNegMass q (U (a : Mass))).toReal -
      c * ∫ s in Ioc (0:ℝ) (min (a : Mass) L).toReal,
        (expNegMass q (U (ENNReal.ofReal s))).toReal
  by_cases ha : (a : Mass) < L
  · have hθ : θ a < ⊤ := (hInv _).mpr ha
    obtain ⟨v,hv,_⟩ := sInf_lt_iff.mp hθ
    let b := v.toNNReal
    have hba : (a : Mass) < A b := hv.2
    have hRight (s : Time) (hs : s < b) : ContinuousWithinAt A (Ici s) s := by
      obtain ⟨d,D,hd,hdD,hD⟩ := hBand b
      exact Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end Y w b hYm d D hd hdD hD s hs
    have hRecover := (Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint Y w b a hRight).1 hba
    have hExact : A (θ a).toNNReal = (a : Mass) := hRecover.2
    have H := hTransport (θ a).toNNReal
    rw [hExact,hG_eq (a : Mass) ha.le ENNReal.coe_ne_top] at H
    simp only [ne_top_of_lt hθ,if_false,U,min_eq_left ha.le,ENNReal.toReal,H]
  · have hθ : θ a = ⊤ := top_unique (le_of_not_gt (fun h => ha ((hInv _).mp h)))
    have hL : L ≤ (a : Mass) := le_of_not_gt ha
    have hLt : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hL
    have hGM : Measurable G := by
      have hθm : Monotone θ := by
        intro u v huv
        exact sInf_le_sInf (fun _ hz => ⟨hz.1,huv.trans_lt hz.2⟩)
      exact (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous q hq).2.measurable.comp
        (hYm.comp (ENNReal.measurable_toNNReal.comp (hθm.measurable.comp ENNReal.measurable_ofReal)))
    have hg (x y : ℝ) : IntervalIntegrable (fun s => c*G s) volume x y := by
      apply IntegrableOn.intervalIntegrable
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc x y)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
      refine Integrable.of_bound (hGM.const_mul c).aestronglyMeasurable |c| (Eventually.of_forall fun s => ?_)
      rw [norm_mul,Real.norm_eq_abs c]
      apply mul_le_of_le_one_right (abs_nonneg _)
      let z := Y (θ (ENNReal.ofReal s)).toNNReal w
      change ‖(expNegMass q z).toReal‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hz : z = ⊤
      · simp [expNegMass,hz]
      simp only [expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
    have hWhole := Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_infinite_physical_endpoint Y w hY' hLt
      K (fun s => c*G s) (hIntegrable hLt) hg (fun t => by
        rw [integral_const_mul]
        exact hTransport t)
    change (∫ r in Ioi (0:ℝ),K r) = ∫ s in Ioc 0 L.toReal,c*G s at hWhole
    rw [integral_const_mul,hG_eq L le_rfl hLt] at hWhole
    simp only [hθ,if_pos,U,min_eq_right hL,hWhole,expNegMass_zero_finite]
    simp [expNegMass]
