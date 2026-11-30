-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:38:28.479887+00:00
-- url     : https://prove2.me/submissions/f42d85fc-2364-479f-b8a5-a120640c3f72

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc
namespace GlobalTheory.GenLimit
theorem _root_.solution [∀ i, QuasiSeparatedSpace (D.obj i)] {i : I} (U : (D.obj i).Opens)
    (hU : IsCompact (U : Set (D.obj i))) (s : Γ(c.pt, c.π.app i ⁻¹ᵁ U)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U))
      (e : c.π.app i ⁻¹ᵁ U ≤ c.π.app j ⁻¹ᵁ (D.map f ⁻¹ᵁ U)), (c.π.app j).appLE _ _ e t = s := by
  have (j : Over i) : CompactSpace ((opensDiagram D i U).obj j) :=
    isCompact_iff_compactSpace.1 ((D.map j.hom).isCompact_preimage hU)
  have (j : Over i) : QuasiSeparatedSpace ((opensDiagram D i U).obj j) :=
    QuasiSeparatedSpace.of_isOpenEmbedding (D.map j.hom ⁻¹ᵁ U).ι.isOpenEmbedding
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isLimit _ _ (isLimitOpensCone D c hc i U)
    ((c.π.app i ⁻¹ᵁ U).topIso.inv s)
  refine ⟨j.left, j.hom, (D.map j.hom ⁻¹ᵁ U).topIso.hom t,
    (by rw [← Scheme.Hom.comp_preimage, c.w]), ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (c.π.app i ⁻¹ᵁ U).topIso.inv).1
  rw [ht]
  exact (congrArg (fun q => q.hom t) (Scheme.Hom.resLE_app_top (c.π.app j.left)
    (show c.π.app i ⁻¹ᵁ U ≤ c.π.app j.left ⁻¹ᵁ (D.map j.hom ⁻¹ᵁ U) by
      rw [← Scheme.Hom.comp_preimage, c.w]))).symm
end GlobalTheory.GenLimit
