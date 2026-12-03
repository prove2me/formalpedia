-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_exists_isGoodProj_972436e4655c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:14:53.603396+00:00
-- url     : https://prove2.me/submissions/2f9b17fb-016f-4d49-b908-d30d9fc1ddba

import Mathlib
import Definitions.hex_24.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightPtsIntegralPoints
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Theorems.hex_d8.hex_55.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_rel_equivalence_7165b98bf69b
import Theorems.hex_34.hex_da.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_segre_ne_zero_291e8e330c27
import Theorems.hex_46.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_smul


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
open ReciprocityTheory.ChartRestriction.G MeasureTheory
open GroundTheory.Heights₂.Heights.PtsIntegralPoints
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsIntegralPoints
theorem _root_.solution (P : Ideal (Geo.MRing ι)) (hfin : Finite (projPts P)) :
    ∃ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (0 + 1) → ℂ), Geo.IsGoodProj P Ψ := by
  have hE := rel_equivalence P
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (M := ((k : K) → ι k) → ℂ)
    (fun q : projPts P ↦ Geo.segre (Quot.out q).1)
    (fun q ↦ segre_ne_zero (z := (Quot.out q).1) (Quot.out q).2.1)
  refine ⟨LinearMap.pi fun _ ↦ f, fun z hz h ↦ ?_⟩
  obtain ⟨d, hd, hdz⟩ := hE.eqvGen_iff.mp (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ ⟨z, hz⟩ : projPts P)))
  have h0 : f (Geo.segre z) = 0 := congrFun h 0
  have hsz : Geo.segre z = (∏ k, d k) •
      Geo.segre (Quot.out (Quot.mk _ ⟨z, hz⟩ : projPts P) : Geo.mcPts P) := by
    rw [← Geo.segre_smul]
    exact congrArg Geo.segre hdz
  rw [hsz, map_smul, smul_eq_mul] at h0
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k) (hf _) h0
end GroundTheory.Heights₂.Heights.PtsIntegralPoints
