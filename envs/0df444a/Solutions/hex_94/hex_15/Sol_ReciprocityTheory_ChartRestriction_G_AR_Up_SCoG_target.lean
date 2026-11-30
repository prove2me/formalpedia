-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:53:45.3031+00:00
-- url     : https://prove2.me/submissions/243876fa-168f-47b6-8457-fd405bfd64b5

import Mathlib
import Definitions.hex_02.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
noncomputable section
open Filter Topology
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
theorem _root_.solution {Fr : Type*} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr] {n N : ℕ}
    (W : Fin (N + 1) → Fr → ℂ) (c : EuclideanSpace ℂ (Fin n) → Fr) (j0 : Fin (N + 1))
    (hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℂ (Fin n)), W j0 (c z) ≠ 0)
    (Dv : Fin (N + 1) → (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ))
    (hDv : ∀ j, HasFDerivAt (fun z => W j (c z) / W j0 (c z)) (Dv j) 0)
    (t : Fin (n + 1) × Fin (N + 1) → ℂ) (hx0 : W j0 (c 0) ≠ 0)
    (hs : ∀ i : Fin n, ∑ j, t (i.succ, j) * W j (c 0) = 0) (hw : ∑ j, t (0, j) * W j (c 0) ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℂ (Fin n) => (WithLp.toLp 2 fun i =>
      (∑ j, t (i.succ, j) * W j (c z)) / (∑ j, t (0, j) * W j (c z)) : EuclideanSpace ℂ (Fin n)))
      (((EuclideanSpace.equiv (Fin n) ℂ).symm : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
        (ContinuousLinearMap.pi fun i =>
          ((∑ j, t (0, j) * W j (c 0)) / W j0 (c 0))⁻¹ • ∑ j, t (i.succ, j) • Dv j)) 0 := by
  set Num : Fin n → EuclideanSpace ℂ (Fin n) → ℂ := fun i z => ∑ j, t (i.succ, j) * (W j (c z) / W j0 (c z))
    with hNumd
  set Den : EuclideanSpace ℂ (Fin n) → ℂ := fun z => ∑ j, t (0, j) * (W j (c z) / W j0 (c z)) with hDend
  have hNum : ∀ i, HasFDerivAt (Num i) (∑ j, t (i.succ, j) • Dv j) 0 := fun i =>
    HasFDerivAt.fun_sum fun j _ => (hDv j).const_mul _
  have hDen : HasFDerivAt Den (∑ j, t (0, j) • Dv j) 0 :=
    HasFDerivAt.fun_sum fun j _ => (hDv j).const_mul _
  have hNum0 : ∀ i, Num i 0 = 0 := by
    intro i
    simp only [hNumd, mul_div_assoc']
    rw [← Finset.sum_div, hs i, zero_div]
  have hDen0' : Den 0 = (∑ j, t (0, j) * W j (c 0)) / W j0 (c 0) := by
    simp only [hDend, mul_div_assoc']
    rw [← Finset.sum_div]
  have hDen0 : Den 0 ≠ 0 := by rw [hDen0']; exact div_ne_zero hw hx0
  have hQ : ∀ i, HasFDerivAt (fun z => Num i z * (Den z)⁻¹) ((Den 0)⁻¹ • ∑ j, t (i.succ, j) • Dv j) 0 := by
    intro i
    have hinv := (hDen.differentiableAt.inv hDen0).hasFDerivAt
    have h := (hNum i).mul hinv
    rw [hNum0 i, zero_smul, zero_add] at h
    exact h
  rw [← hDen0']
  have h1 := ((EuclideanSpace.equiv (Fin n) ℂ).symm.hasFDerivAt).comp (0 : EuclideanSpace ℂ (Fin n))
    (hasFDerivAt_pi.2 hQ)
  refine h1.congr_of_eventuallyEq (hev.mono fun z hz => ?_)
  show (WithLp.toLp 2 fun i => _ : EuclideanSpace ℂ (Fin n)) = WithLp.toLp 2 fun i => _
  congr 1
  funext i
  simp only [hNumd, hDend, mul_div_assoc']
  rw [← Finset.sum_div, ← Finset.sum_div, inv_div, div_mul_div_cancel₀ hz]
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
