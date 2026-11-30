-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.sec_le_of_eq_ratMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:27.91343+00:00
-- url     : https://prove2.me/submissions/259d6155-be0e-497e-8307-70dd7374b7f1

import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo Polynomial
variable {Ω : Type*} [Field Ω] [CharZero Ω] {κ : Type*} [Finite κ] {D : ℕ}
variable {ι : Type*}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (x x' : ι → Ω) (c : ι → ℚ) (hc : ∀ i, x' i = algebraMap ℚ Ω (c i) * x i)
    (n : ℕ) : sec ℚ x' n ≤ sec ℚ x n := by

  intro v hv
  simp only [sec, Submodule.mem_map] at hv ⊢
  obtain ⟨P, hP, rfl⟩ := hv
  refine ⟨MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i) P, ?_, ?_⟩
  · rw [MvPolynomial.mem_homogeneousSubmodule] at hP ⊢
    have h := hP.eval₂ MvPolynomial.C (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)
      (fun r => MvPolynomial.isHomogeneous_C _ r) (fun i => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
    rw [one_mul] at h
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    exact h
  · have hfun : (fun i => MvPolynomial.aeval x (MvPolynomial.C (c i) * MvPolynomial.X i)) = x' := by
      funext i
      simp [hc i]
    simp only [AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hfun]
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
