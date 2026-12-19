-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarPoint_jtilde_zero_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:41:35.747842+00:00
-- url     : https://prove2.me/submissions/31ce258a-ed19-4059-9fc2-e92ab13d2afa

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_84.hex_19.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp



/-!
# The graph defect along a horizontal section: dependence on the field
-/

namespace FiniteEnergyPlane

theorem graphDbarPoint_jtilde_zero_eq_add_aux (H : V 1 → ℝ) (J J' : V 1 → V 1 →L[ℝ] V 1)
    (Φ : ℂ × ℂ → V 1) (q b : ℂ) :
    graphDbarPoint Φ (Jtilde H J) (q, b, 0) = graphDbarPoint Φ (Jtilde H J') (q, b, 0) +
      ((fderiv ℝ Φ (q, b)).inverse ((J (proj H (Φ (q, b))) - J' (proj H (Φ (q, b))))
        ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (q, b)) -
          Jtilde H (fun _ => 0) (Φ (q, b))) (fderiv ℝ Φ (q, b) (1, 0))))).2 := by
  have e := jtilde_sub_jtilde_eq_comp H J J' (Φ (q, b))
  rw [sub_eq_iff_eq_add] at e
  simp only [graphDbarPoint, map_zero, ContinuousMultilinearMap.zero_apply,
    ContinuousLinearMap.zero_apply, sub_zero]
  rw [e, ContinuousLinearMap.add_apply, map_add, Prod.snd_add, ContinuousLinearMap.comp_apply,
    add_comm]

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (H : V 1 → ℝ) (J J' : V 1 → V 1 →L[ℝ] V 1)
    (Φ : ℂ × ℂ → V 1) (q b : ℂ) :
    graphDbarPoint Φ (Jtilde H J) (q, b, 0) = graphDbarPoint Φ (Jtilde H J') (q, b, 0) +
      ((fderiv ℝ Φ (q, b)).inverse ((J (proj H (Φ (q, b))) - J' (proj H (Φ (q, b))))
        ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (q, b)) -
          Jtilde H (fun _ => 0) (Φ (q, b))) (fderiv ℝ Φ (q, b) (1, 0))))).2 :=
  graphDbarPoint_jtilde_zero_eq_add_aux H J J' Φ q b
