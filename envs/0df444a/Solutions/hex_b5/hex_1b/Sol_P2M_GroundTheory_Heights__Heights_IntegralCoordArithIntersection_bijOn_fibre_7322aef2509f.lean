-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_bijOn_fibre_7322aef2509f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:13.323084+00:00
-- url     : https://prove2.me/submissions/df0471f2-8ab5-4141-af73-55b2c6f875ba

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_77.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
import Theorems.hex_47.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segreMap_segreMap_a30d974969c6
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
theorem _root_.solution (hAB : A * B = 1) (hBA : B * A = 1) (Q : Ideal (MRing (dualBlocks X)))
    (Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (y : Fin e → ℂ) :
    Set.BijOn (segreMap B) (ReciprocityTheory.ChartRestriction.G.Geo.fibre (Q.comap (intCoordSubst A)) Ψ₂ y) (ReciprocityTheory.ChartRestriction.G.Geo.fibre Q (Ψ₂ ∘ₗ segreMap A) y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w₂ ⟨z₂, hz₂, rfl, hΨ⟩
    refine ⟨intCoordPt B z₂, (mem_mcPts hAB hBA Q z₂).1 hz₂, segre_pt B z₂, ?_⟩
    rw [LinearMap.comp_apply, segreMap_segreMap hBA]
    exact hΨ
  · intro v _ w _ hvw
    rw [← segreMap_segreMap hBA v, ← segreMap_segreMap hBA w, hvw]
  · rintro w ⟨z, hz, rfl, hΨ⟩
    refine ⟨segre (intCoordPt A z), ⟨intCoordPt A z, ?_, rfl, ?_⟩, ?_⟩
    · rw [mem_mcPts hAB hBA, pt_pt hAB]
      exact hz
    · rw [segre_pt]
      exact hΨ
    · rw [segre_pt, segreMap_segreMap hAB]
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
