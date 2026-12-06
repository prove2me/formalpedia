-- Prove2me | solution 1 for GlobalTheory.LengthTie.plOver_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:56.535541+00:00
-- url     : https://prove2.me/submissions/1fce309b-44fb-4f4b-9659-ff289bad33f4

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_c6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OpIsDVR
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Definitions.hex_e3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RangeMulStep
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrdersStatement
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthQuotientLeOfOrderBound
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ValuationEqOrdAndEqZero
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_f9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRingHomTensorOmSOfPoint
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSectionMaps
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurve
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d2.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_T0_ValPl_placesOver_iff_loc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.T0 (TVar SVar OmS KTp KTf sImg sHom)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LengthTie
open ReciprocityTheory.ChartRestriction.G.T0 (Data ratio OT)
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra B.KO (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra B.KO (A c)]
  [∀ c, Algebra (𝓞 B.KO) (A c)] {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
namespace GlobalTheory.LengthTie
theorem _root_.solution (d : Data B.KO ι Ω WT A) (hs : d.S1) (la : HeightOneSpectrum (𝓞 B.KO)) (c : ι)
    (w : AddValuation (OmS (Ω c) d.D d.N) (WithTop ℤ)) :
    letI := d.algOp hs la c
    w ∈ ReciprocityTheory.ChartRestriction.G.T0.ValPl.PlacesOver (ReciprocityTheory.ChartRestriction.G.T0.Op d.D d.N la) (OmS (Ω c) d.D d.N) ↔
      w ∈ d.PlOver la c := by
  letI := d.algOp hs la c
  letI : Algebra (OT B.KO d.D d.N) (OmS (Ω c) d.D d.N) := (d.OTtoS c).toAlgebra
  haveI : IsScalarTower (OT B.KO d.D d.N) (ReciprocityTheory.ChartRestriction.G.T0.Op d.D d.N la) (OmS (Ω c) d.D d.N) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show _ = d.KTtoS hs c (ReciprocityTheory.ChartRestriction.G.T0.OpToKT d.D d.N la (algebraMap _ _ x))
      rw [ReciprocityTheory.ChartRestriction.G.T0.OpToKT, IsLocalization.lift_eq]
      exact (IsFractionRing.lift_algebraMap (g := (d.sH c).toRingHom) (hs c)
        (ReciprocityTheory.ChartRestriction.G.T0.OTtoKT B.KO d.D d.N x)).symm
  have h := ReciprocityTheory.ChartRestriction.G.T0.ValPl.placesOver_iff_loc (O := ReciprocityTheory.ChartRestriction.G.T0.Op d.D d.N la)
    (ReciprocityTheory.ChartRestriction.G.T0.laT d.D d.N la) w
  exact ⟨fun hw => ⟨hw.1, h.2 hw.2⟩, fun hw => ⟨hw.1, h.1 hw.2⟩⟩
end GlobalTheory.LengthTie
