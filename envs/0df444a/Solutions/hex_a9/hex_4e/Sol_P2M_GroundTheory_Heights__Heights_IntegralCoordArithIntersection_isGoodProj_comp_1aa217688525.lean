-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:19:48.723051+00:00
-- url     : https://prove2.me/submissions/e28c04c4-acb8-4c01-a1d4-2da15e5abd17

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_77.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
import Theorems.hex_56.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segre_pt_05248e61a9e1
import Theorems.hex_e5.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}
namespace GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
theorem _root_.solution (hAB : A * B = 1) (hBA : B * A = 1) {Q : Ideal (MRing (dualBlocks X))}
    {Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (h : IsGoodProj (Q.comap (intCoordSubst A)) Ψ₂) : IsGoodProj Q (Ψ₂ ∘ₗ segreMap A) := by
  intro z hz
  rw [LinearMap.comp_apply, ← segre_pt]
  apply h
  rw [mem_mcPts hAB hBA, pt_pt hAB]
  exact hz
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
