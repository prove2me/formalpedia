-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.conditioned_reverse_law_by_clock_inversion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:33:59.084485+00:00
-- url     : https://prove2.me/submissions/b33577af-427b-4be7-b270-9080ae6df150

import Theorems.hex_1a.hex_cb.Thm_Kyprianou_Ch10_LampertiRepair_reverse_raw_forward_clock_recovers_original_path
import Theorems.hex_d1.hex_77.Thm_Kyprianou_Ch10_LampertiRepair_canonical_reverse_mass_path_measurable
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (QX : Measure Ω) (QY : Measure D)
    (hX : ∀ w, Measurable (fun t => X.path t w))
    (hR : ∀ w t, ContinuousWithinAt (lampertiForward X (fun _ => ⊤) w) (Ici t) t)
    (hPath : Measurable (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)))
    (hXLive : ∀ᵐ w ∂QX, Levy.firstStrictNegative X.path w = ⊤ ∧
      (∀ t : Time, Clock.reciprocal X.path w t ≠ ⊤) ∧
      ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤)
    (hYR : ∀ᵐ w ∂QY, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hLaw : QX.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
      QY.map (fun w : D => fun t : Time => Y.process t w)) :
    QY.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      QX.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)) := by
  obtain ⟨R,hM,hRight⟩ := Kyprianou.Ch10.LampertiRepair.canonical_reverse_mass_path_measurable
  let P (w : Ω) (t : Time) := ENNReal.ofReal
    (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)
  let Py (w : D) (t : Time) := Y.process t w
  have hY : Measurable Py := measurable_pi_lambda _ Y.measurable_coordinate
  have hYEq : R ∘ Py =ᵐ[QY] fun w t => encodeKilled (lampertiReverse Y w t) := by
    filter_upwards [hYR] with w hw
    funext t
    exact hRight (Py w) hw t
  have hXEq : R ∘ P =ᵐ[QX] fun w t =>
      encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w) := by
    filter_upwards [hXLive] with w hw
    have hNeg (t : Time) : 0 ≤ X.path t w := by
      by_contra! h
      have H : Levy.firstStrictNegative X.path w ≤ (t : Mass) :=
        sInf_le ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
      exact ENNReal.coe_ne_top (top_unique (hw.1 ▸ H))
    have hPW (t : Time) : P w t = lampertiForward X (fun _ => ⊤) w t := by
      simp only [P,lampertiForward,ne_eq,not_true_eq_false,hw.1,false_and,if_false,hw.2.2 t]
    have hPR (t : Time) : ContinuousWithinAt (P w) (Ici t) t := by
      rw [funext hPW]
      exact hR w t
    funext t
    have hInv := Kyprianou.Ch10.LampertiRepair.reverse_raw_forward_clock_recovers_original_path (fun s => X.path s w) (hX w) hNeg hw.2.1 t
    have hZ := hRight (P w) hPR t
    let φ := Clock.inverse (Clock.occupation (fun s (_ : Unit) => P w s) ()) (t : Mass)
    change R (P w) t = encodeKilled (if φ = ⊤ then none else
      if P w φ.toNNReal = ⊤ then none else some (P w φ.toNNReal).toReal) at hZ
    change φ ≠ ⊤ ∧ P w φ.toNNReal = ENNReal.ofReal (X.path t w) at hInv
    change R (P w) t = encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)
    rw [hZ,if_neg hInv.1,hInv.2,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (hNeg _)]
    simp [Killing.atLifetime,hw.1]
  rw [← Measure.map_congr hYEq,← Measure.map_congr hXEq,← Measure.map_map hM hY,← Measure.map_map hM hPath,hLaw]
