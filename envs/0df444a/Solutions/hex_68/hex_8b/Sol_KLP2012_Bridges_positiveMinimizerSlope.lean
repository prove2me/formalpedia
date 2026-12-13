-- Prove2me | solution 1 for KLP2012.Bridges.positiveMinimizerSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:24:40.846719+00:00
-- url     : https://prove2.me/submissions/0b1ebeef-5ddb-4fbe-a836-427fbb41ebfe

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem solution (H : ℝ → ℝ) (b : ℝ) (hb : 0≤b)
    (hC : ContinuousOn H (Ici 0)) (hV : ConvexOn ℝ (Ici 0) H)
    (hD : ∀ x>0,DifferentiableAt ℝ H x)
    (hM : ∀ x≥0,H b≤H x)
    (hU : ∀ x≥0, x≠b → H b<H x) :
    (0<b ↔ ∃ x>0, deriv H x<0) ∧
    ∀ x>0,∀ y>0,x≤y → deriv H x≤deriv H y := by
  have hMono : MonotoneOn (deriv H) (Ioi 0) :=
    (hV.subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv (fun x hx=>hD x hx)
  refine ⟨?_,fun x hx y hy hxy=>hMono hx hy hxy⟩
  constructor
  · intro hb'
    by_contra h
    push_neg at h
    have hInc : MonotoneOn H (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hC ?_ ?_
      · rw [interior_Ici]
        exact fun x hx=>(hD x hx).differentiableWithinAt
      · rw [interior_Ici]
        exact fun x hx=>h x hx
    exact (hU 0 le_rfl hb'.ne).not_ge (hInc (mem_Ici.mpr le_rfl) hb hb)
  · rintro ⟨x,hx,hn⟩
    by_contra hc
    have heq : b=0 := le_antisymm (le_of_not_gt hc) hb
    have hanti : StrictAntiOn H (Icc 0 x) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 x) (hC.mono Icc_subset_Ici_self) ?_
      · rw [interior_Icc]
        exact fun y hy=>(hMono hy.1 hx hy.2.le).trans_lt hn
    have hLt := hanti (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx.le⟩) ⟨hx.le,le_rfl⟩ hx
    exact hLt.not_ge (heq ▸ hM x hx.le)
