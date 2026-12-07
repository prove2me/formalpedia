-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.positive_rate_progeny_from_driver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:43:36.739783+00:00
-- url     : https://prove2.me/submissions/e6832586-8356-4688-a9a6-d7e916e027c2

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_f9.hex_51.Thm_Kyprianou_Ch10_Bridges_same_law_first_strict_negative_laplace
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem solution {ΩY ΩX : Type} [MeasurableSpace ΩY] [MeasurableSpace ΩX]
    (Y : CSBPRaw ΩY) (X : Levy.PositiveJumpPaths ΩX) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X) (hL : HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x q : Time) (hq : 0 < q)
    (hZ : AEMeasurable (Progeny.total Y.process) (Y.law x))
    (hLaw : (Y.law x).map (Progeny.total Y.process) =
      (X.law (x : ℝ)).map (Levy.firstStrictNegative X.path)) :
    (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by
  have hExp (a : Time) : Measurable (expNegMass a) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hKer (z : Mass) : extendedProgenyLaplace q z = expNegMass q z := by
    by_cases hz : z = ⊤
    · subst z
      simp [extendedProgenyLaplace,expNegMass,Immigration.expNegExtended,hq.ne']
    · simp [extendedProgenyLaplace,expNegMass,Immigration.expNegExtended,hq.ne',hz,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hz,ENNReal.toReal_mul]
  simp only [hKer]
  rw [← lintegral_map' (hExp q).aemeasurable hZ,hLaw,
    lintegral_map (hExp q) (Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX),
    Kyprianou.Ch10.Bridges.same_law_first_strict_negative_laplace X T hX hL hk hg x q hq]
  obtain ⟨r,_,_,hr⟩ := Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root T hk hg q hq
  simp [hr,expNegMass,Immigration.expNegExtended,ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
    ENNReal.toReal_mul]
