-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.exists_polAV_section_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:27.227259+00:00
-- url     : https://prove2.me/submissions/9e5088f8-cf1f-4e29-95bb-1a918de2a137

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommGrpObjWeierstrassScheme
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OriginLineBundlePolarisation
import Definitions.hex_01.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemCoordOpenTwoIffNotMemRangeZero
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_WeierstrassCurve_mem_coordOpen_two_iff_notMem_range_zero
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_LB_nonzeroLocus_finPowSec
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_WeierstrassCurve_isAbelianScheme_schemeOver
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_WeierstrassCurve_nonzeroLocus_originSec
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_WeierstrassCurve_originLB_polarisation
import Theorems.hex_b0.hex_4d.Thm_GlobalTheory_exists_grpObj_weierstrass
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeierstrassCurve
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) [W.IsElliptic], ∃ (A : PolAV (Spec (CommRingCat.of K))) (e : A.A ≅ GlobalTheory.WeierstrassCurve.schemeOver W) (θ : H0 A.L 1), (η[A.A]).left ≫ e.hom.left = GlobalTheory.WeierstrassCurve.zero W ∧ A.g = 1 ∧ ∀ a : A.A.left, a ∈ nonzeroLocus θ ↔ e.hom.left a ∉ Set.range (GlobalTheory.WeierstrassCurve.zero W) := by
  intro K _ W _
  obtain ⟨G, hc, he, -⟩ := exists_grpObj_weierstrass K W W.isUnit_Δ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := originLB_polarisation K W hc he
  let A : PolAV (Spec (CommRingCat.of K)) :=
    { A := schemeOver W
      grp := G
      isAb := isAbelianScheme_schemeOver K W W.isUnit_Δ hc
      g := 1
      smoothDim := smoothOfRelativeDimension_toSpec W
      L := originLB W
      isLB := originLB_isLB W
      rigid := h₁
      sym := h₂
      ample := h₃
      ktriv := h₄ }
  refine ⟨A, Iso.refl _, LB.finPowSec (originLB_isLB W) (n := 0) (secToPow (originSec W) 1) (𝟙 _),
    (Category.comp_id _).trans he, rfl, fun a => ?_⟩
  have e := LB.nonzeroLocus_finPowSec (originLB_isLB W) (n := 0) (secToPow (originSec W) 1) (𝟙 _)
  rw [nonzeroLocus_secToPow _ le_rfl, nonzeroLocus_originSec] at e
  exact (Iff.of_eq (congrArg (fun U : (scheme W).Opens => (a : scheme W) ∈ U) e)).trans
    (mem_coordOpen_two_iff_notMem_range_zero W a)
end GlobalTheory.WeierstrassCurve
