-- Prove2me | solution 1 for GlobalTheory.isCompleteCurve_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:53:14.985799+00:00
-- url     : https://prove2.me/submissions/835a24d5-f408-4482-b806-76a08c810281

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_InterModel_radical_ker
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)]
namespace GlobalTheory
theorem _root_.solution (i : Y ⟶ X) [IsClosedImmersion i] [IsIntegral Y]
    (hd : topologicalKrullDim Y = 1) [IsProper (i ≫ strHom k X)] :
    IsCompleteCurve k ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · have := (IrreducibleSpace.isIrreducible_univ Y).image i i.continuous.continuousOn
    rwa [Set.image_univ] at this
  · exact (topologicalKrullDim_eq_of_isEmbedding i.isClosedEmbedding.isEmbedding rfl).trans hd
  · have e : Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩ : Closeds X) = i.ker := by
      rw [← InterModel.radical_ker i, ← Scheme.IdealSheafData.vanishingIdeal_support]
      congr 1
      ext1
      rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      rfl
    change IsProper ((Scheme.IdealSheafData.vanishingIdeal _).subschemeι ≫ _)
    rw [e]
    have : IsIso i.toImage := inferInstance
    have e₂ : i.ker.subschemeι = inv i.toImage ≫ i := by
      rw [IsIso.eq_inv_comp]; exact i.toImage_imageι
    rw [e₂, Category.assoc]
    infer_instance
end GlobalTheory
