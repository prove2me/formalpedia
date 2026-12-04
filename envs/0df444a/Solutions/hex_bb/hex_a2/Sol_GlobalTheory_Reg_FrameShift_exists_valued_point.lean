-- Prove2me | solution 1 for GlobalTheory.Reg.FrameShift.exists_valued_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:11:33.524476+00:00
-- url     : https://prove2.me/submissions/a9789222-4b1e-4b53-92e7-a9085664375b

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforwardStatement
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_3d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctionsStatement
import Definitions.hex_3c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_ExistsCompleteDiscreteValuationRingOfIsNormDiscr
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_53.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrameShiftOfValuedPoints
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_Reg_FrameShift_exists_cdvr
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_Reg_FrameShift_exists_place_nonneg
import Theorems.hex_c3.hex_cc.Thm_Formalism_L2_Pj_intFr_of_model
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg
open GlobalTheory.Reg.FrameShift
open ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.FrameShift
theorem _root_.solution (hIF : IntFramesSt Xo c) (hbc : FrBC Xo c) (hM : ∀ la, ModelAt Xo c la)
    (h : GenFrEx Xo c) (Z : Comp Xo c) (v : AddValuation (Om Z) (WithTop ℤ)) (hv : IsNormDiscrete v)
    (ho : (∃ la, IsOver (K := c.F) v la) ∨ IsTrivOn c.F v) :
    ∃ (T : CDVR) (ψ : Om Z →+* T.Fr) (y : IntFr Xo c T (ψ.comp (algebraMap c.F (Om Z)))) (t : Ix Dw → T.Frˣ),
      (∀ a : Om Z, a ≠ 0 → ((vV T.V (ψ a) : ℤ) : WithTop ℤ) = v a) ∧
      letI := (ψ.comp (algebraMap c.F (Om Z))).toAlgebra
      ∃ z : FrPt Xo c T.Fr, FrMap (algOf ψ) (genFr h Z) z ∧ FrBor t z y.1 := by
  haveI : CharZero (Om Z) := charZero_of_injective_algebraMap (algebraMap c.F (Om Z)).injective
  obtain ⟨T, ψ, hmem, hval⟩ := exists_cdvr (Om Z) v hv
  obtain ⟨la, hla⟩ := exists_place_nonneg v ho
  obtain ⟨Y, hY⟩ := hM la
  letI := (ψ.comp (algebraMap c.F (Om Z))).toAlgebra
  obtain ⟨z, hz⟩ := hbc _ _ (algOf ψ) (genFr h Z)
  have hinj := IsFractionRing.injective T.V T.Fr
  let g : (la.valuation c.F).valuationSubring →+* T.Fr :=
    (ψ.comp (algebraMap c.F (Om Z))).comp (la.valuation c.F).valuationSubring.subtype
  have hg : ∀ a, g a ∈ (algebraMap T.V T.Fr).range := fun a => hmem _ (hla a a.2)
  let e : T.V ≃+* (algebraMap T.V T.Fr).range := RingEquiv.ofBijective (algebraMap T.V T.Fr).rangeRestrict
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), (algebraMap T.V T.Fr).rangeRestrict_surjective⟩
  let b : (la.valuation c.F).valuationSubring →+* T.V := e.symm.toRingHom.comp (g.codRestrict _ hg)
  have hb : (algebraMap T.V T.Fr).comp b = g := by
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply (g.codRestrict _ hg a))
  obtain ⟨y, t, hyt⟩ := intFr_of_model hIF T _ Y hY b hb z
  exact ⟨T, ψ, y, t, hval, z, hz, hyt⟩
end GlobalTheory.Reg.FrameShift
