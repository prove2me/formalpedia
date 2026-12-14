-- Prove2me | solution 1 for RobustRiskOpt.perturbation_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:10.751919+00:00
-- url     : https://prove2.me/submissions/f91554c7-2078-4072-b6f8-ca9093beb09f

import Mathlib
import Definitions.hex_ee.hex_88.Def_RobustRiskOpt_Admissible
import Definitions.hex_6b.hex_be.Def_RobustRiskOpt_Model

open MeasureTheory RobustRiskOpt

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (M : UncertaintyModel) (X Z : Ω → E n)
    (hX : X ∈ M.carrier P) (hZ : Measurable Z) (ε : ℝ) (hε : 0 < ε)
    (hZX : ∀ ω, ‖Z ω - X ω‖ ≤ ε) :
    Z ∈ M.carrier P ∧ M.dist P Z X ≤ ENNReal.ofReal ε := by
  cases M with
  | weak =>
    change Measurable X at hX
    refine ⟨hZ, levyProkhorovEDist_le_of_forall (P.map Z) (P.map X) _ ?_⟩
    intro r B hr hfin hB
    have hlt : ε < r.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hε.le hfin.ne).mp hr
    have hd (ω : Ω) : dist (Z ω) (X ω) < r.toReal := by
      rw [dist_eq_norm]
      exact (hZX ω).trans_lt hlt
    rw [Measure.map_apply hZ hB, Measure.map_apply hX hB,
      Measure.map_apply hX Metric.isOpen_thickening.measurableSet,
      Measure.map_apply hZ Metric.isOpen_thickening.measurableSet]
    constructor
    · refine le_add_right (measure_mono ?_)
      intro ω hω
      exact Metric.mem_thickening_iff.mpr ⟨Z ω, hω, (dist_comm _ _).trans_lt (hd ω)⟩
    · refine le_add_right (measure_mono ?_)
      intro ω hω
      exact Metric.mem_thickening_iff.mpr ⟨X ω, hω, hd ω⟩
  | lp q hq =>
    change Measurable X ∧ MemLp X q P at hX
    have hb : eLpNorm (Z - X) q P ≤ ENNReal.ofReal ε := by
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
        (eLpNorm_le_of_ae_bound (f := Z - X) (p := q) (μ := P) (C := ε)
          (Filter.Eventually.of_forall hZX))
    have hD : MemLp (Z - X) q P :=
      ⟨(hZ.sub hX.1).aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨⟨hZ, ?_⟩, hb⟩
    simpa only [sub_add_cancel] using hD.add hX.2
