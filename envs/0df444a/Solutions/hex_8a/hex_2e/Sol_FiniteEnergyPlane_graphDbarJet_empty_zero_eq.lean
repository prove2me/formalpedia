-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_empty_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:41:40.040249+00:00
-- url     : https://prove2.me/submissions/7b2a1018-42fc-4398-8542-1251f047fc86

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib



/-!
# The unweighted graph jet along a section with vanishing first derivative
-/

namespace FiniteEnergyPlane

theorem graphDbarJet_empty_zero_eq_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) := by
  have hw : cylWeight (∅ : Finset ℂ) = fun _ => (1 : ℝ) := by
    funext w; simp [cylWeight]
  have hinc : HasFDerivAt (fun q : ℂ => (q, b, (0 : ℂ [×1]→L[ℝ] ℂ)))
      ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ _)
  have hchain : HasFDerivAt (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0))
      ((fderiv ℝ (graphDbarPoint Φ Jt) (z, b, 0)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) z :=
    HasFDerivAt.comp z (g := graphDbarPoint Φ Jt) (f := fun q : ℂ => (q, b, (0 : ℂ [×1]→L[ℝ] ℂ)))
      h.hasFDerivAt hinc
  rw [hchain.fderiv]
  unfold graphDbarJet
  simp only [hw, one_smul, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_smulRight,
    zero_add, map_zero]
  congr 3
  ext <;> simp <;> rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) :=
  graphDbarJet_empty_zero_eq_aux Φ Jt z b h
