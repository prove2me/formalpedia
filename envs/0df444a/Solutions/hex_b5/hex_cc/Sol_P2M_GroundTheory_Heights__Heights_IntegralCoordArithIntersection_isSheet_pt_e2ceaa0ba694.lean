-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isSheet_pt_e2ceaa0ba694
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:59:44.512154+00:00
-- url     : https://prove2.me/submissions/fd7c23a4-eaa8-493b-8ac3-92c9238141a7

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_47.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segreMap_segreMap_a30d974969c6
import Theorems.hex_56.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segre_pt_05248e61a9e1
import Theorems.hex_38.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_differentiableAt_pt_8c8fe267b5ee
import Theorems.hex_e5.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
    {Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {y : Fin e → ℂ}
    {w₂ : ((k : Unit) → dualBlocks Y k) → ℂ} {γ₂ : (Fin e → ℂ) → (Σ _ : Unit, Y) → ℂ}
    (h : IsSheet (Q.comap (intCoordSubst A)) Ψ₂ y w₂ γ₂) :
    IsSheet Q (Ψ₂ ∘ₗ segreMap A) y (segreMap B w₂) (fun y' => intCoordPt B (γ₂ y')) := by
  refine ⟨by rw [segre_pt, h.1], h.2.mono fun y' hy' => ⟨differentiableAt_pt B hy'.1,
    (mem_mcPts hAB hBA Q _).1 hy'.2.1, ?_⟩⟩
  rw [LinearMap.comp_apply, segre_pt, segreMap_segreMap hBA]
  exact hy'.2.2
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
