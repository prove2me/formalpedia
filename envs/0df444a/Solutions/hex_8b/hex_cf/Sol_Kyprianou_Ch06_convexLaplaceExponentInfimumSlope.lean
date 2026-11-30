-- Prove2me | solution 1 for Kyprianou.Ch06.convexLaplaceExponentInfimumSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:49.945371+00:00
-- url     : https://prove2.me/submissions/017b6d7c-e65f-4a1a-9793-1584707a93cf

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- The positive-axis convex exponent has infimum secant slope equal to its right derivative at zero. -/
theorem solution (psi M : ℝ → ℝ) (m : ℝ)
    (h0 : psi 0 = 0) (hM : ∀ q : ℝ, 0 ≤ q → M q = Real.exp (psi q))
    (hc : ConvexOn ℝ (Ici 0) psi)
    (hlim : Tendsto (fun q : ℝ => (M q-1)/q)
      (nhdsWithin 0 (Ioi 0)) (nhds m)) :
    Tendsto (fun q : ℝ => psi q/q) (nhdsWithin 0 (Ioi 0)) (nhds m) ∧
      sInf ((fun q : ℝ => psi q/q) '' Ioi 0) = m := by
  have hM0 : M 0 = 1 := by rw [hM 0 le_rfl,h0,Real.exp_zero]
  have hd : HasDerivWithinAt M m (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mpr
    convert hlim using 1
    funext q
    rw [slope_def_field,hM0,sub_zero]
  have hlog : HasDerivWithinAt (fun q => Real.log (M q)) m (Ioi 0) 0 := by
    simpa [hM0] using hd.log (by rw [hM0]; exact one_ne_zero)
  have hp : HasDerivWithinAt psi m (Ioi 0) 0 :=
    hlog.congr (fun q hq => by rw [hM q hq.le,Real.log_exp])
      (by rw [hM0,Real.log_one,h0])
  have hl : Tendsto (fun q : ℝ => psi q/q)
      (nhdsWithin 0 (Ioi 0)) (nhds m) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hp
    convert ht using 1
    funext q
    simp [slope_def_field,h0]
  refine ⟨hl,?_⟩
  have hlow (q : ℝ) (hq : 0 < q) : m ≤ psi q/q := by
    have h := hc.le_slope_of_hasDerivWithinAt_Ioi (show (0:ℝ) ∈ Ici 0 by simp)
      (show q ∈ Ici 0 from hq.le) hq hp
    simpa [slope_def_field,h0] using h
  let S := (fun q : ℝ => psi q/q) '' Ioi 0
  have hS : S.Nonempty := ⟨_,1,by simp,rfl⟩
  have hB : BddBelow S := ⟨m,fun z hz => by obtain ⟨q,hq,hqz⟩ := hz; rw [← hqz]; exact hlow q hq⟩
  apply le_antisymm
  · exact ge_of_tendsto hl ((show ∀ᶠ q : ℝ in nhdsWithin 0 (Ioi 0), q ∈ Ioi 0 from self_mem_nhdsWithin).mono fun q hq =>
      csInf_le hB ⟨q,hq,rfl⟩)
  · exact le_csInf hS (fun z hz => by obtain ⟨q,hq,hqz⟩ := hz; rw [← hqz]; exact hlow q hq)
