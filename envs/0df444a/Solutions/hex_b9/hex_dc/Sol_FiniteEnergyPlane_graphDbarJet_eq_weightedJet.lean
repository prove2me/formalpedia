-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_eq_weightedJet
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:26:38.942176+00:00
-- url     : https://prove2.me/submissions/23091016-f593-4252-b9b5-bf7b63d48572

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart



/-!
# `graphDbarJet` is the weighted 1-jet of the weighted graph defect
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KLJ

lemma iter_one_eq (g : ℂ → ℂ) (z : ℂ) :
    iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm (fderiv ℝ g z) := by
  ext m : 1
  rw [iteratedFDeriv_one_apply]
  rfl

lemma curry_iter_one (g : ℂ → ℂ) (z : ℂ) :
    continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 g z) = fderiv ℝ g z := by
  rw [iter_one_eq, LinearIsometryEquiv.apply_symm_apply]

lemma hasFDerivAt_iter_one {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    HasFDerivAt (iteratedFDeriv ℝ 1 v)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ (iteratedFDeriv ℝ 2 v z)) z := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 v) z :=
    hv.differentiableAt_iteratedFDeriv (by norm_num)
  have h2 := h1.hasFDerivAt
  rw [fderiv_iteratedFDeriv] at h2
  exact h2

end KLJ

open KLJ in
/-- At a point `z` where the weight and the graph defect are differentiable, `graphDbarJet` on the
2-jet of `v` is the weighted 1-jet of `g = w • graphDbarPoint Φ Jt (·, v ·, Dv ·)`. -/
theorem graphDbarJet_eq_weightedJet_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) := by
  have hv1 : HasFDerivAt v (continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)) z := by
    rw [curry_iter_one]
    exact (hv.differentiable (by simp) z).hasFDerivAt
  have hv2 := hasFDerivAt_iter_one ((hv.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 v).contDiffAt (x := z))
  have hc := hG.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hv1.prodMk hv2))
  have hprod := hw.hasFDerivAt.smul hc
  refine Prod.ext rfl ?_
  simp only [graphDbarJet]
  have hd : fderiv ℝ (fun z' => cylWeight Γ₀ z' •
      graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z =
      cylWeight Γ₀ z • ((fderiv ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod
          ((continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)).prod
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
              (iteratedFDeriv ℝ 2 v z))))) +
        (fderiv ℝ (cylWeight Γ₀) z).smulRight
          (graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z)) :=
    hprod.fderiv
  rw [iter_one_eq (fun z' => cylWeight Γ₀ z' •
      graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z, hd, add_comm]

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) :=
  graphDbarJet_eq_weightedJet_aux Φ Jt Γ₀ v hv z hw hG
