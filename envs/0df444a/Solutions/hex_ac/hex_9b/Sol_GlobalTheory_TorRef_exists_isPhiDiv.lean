-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_isPhiDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:41:03.196005+00:00
-- url     : https://prove2.me/submissions/7fd80cb1-45b5-4083-8a79-b9941c06e3b6

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_4c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormNonnegStatement
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBoundStatement
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Definitions.hex_53.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_74.hex_45.Thm_GlobalTheory_Cartier_IsRegularFn_associated_of_germ
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_8b.Thm_GlobalTheory_T_exists_regular_function_trait_order
import Theorems.hex_22.hex_46.Thm_GlobalTheory_T_trait_order_compatible
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_69.hex_6e.Thm_ReciprocityTheory_PGsh_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)) (hC : HasCones Cn Z)
    (hL : HasLinForms Cn φ) : ∃ BD, IsPhiDiv φ Z BD := by
  choose U hz f hreg hord using fun z => GlobalTheory.T.exists_regular_function_trait_order Z Cn φ hC hL z
  have hassoc : ∀ x x' : Z.X, Associated (resG Z.X (inf_le_left : U x ⊓ U x' ≤ U x) (f x))
      (resG Z.X (inf_le_right : U x ⊓ U x' ≤ U x') (f x')) := fun x x' => by
    refine ((hreg x).resG _).associated_of_germ ((hreg x').resG _) fun y hy => ?_
    rw [germ_resG, germ_resG]
    have hy1 : y ∈ U x := (Opens.mem_inf.1 hy).1
    have hy2 : y ∈ U x' := (Opens.mem_inf.1 hy).2
    obtain ⟨u, hu⟩ := GlobalTheory.T.trait_order_compatible Z Cn φ hC _ _ _ _ (hreg x) (hreg x') (hord x) (hord x') y hy1 hy2
    exact (Ideal.span_singleton_mul_right_unit u.isUnit _).symm.trans (congrArg (fun a => Ideal.span {a}) hu)
  let BD : EffCartierData Z.X :=
    { ι := Z.X
      U := U
      f := f
      cover := eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hz x⟩
      regular := hreg
      assoc := hassoc }
  refine ⟨BD, fun W _ _ _ hW ϖ hϖ χ t m P hχ be hbe hmon => ?_⟩
  obtain ⟨n, hn, ha⟩ := hord (χ (closedPoint W)) W hW ϖ hϖ χ t m P hχ be hbe hmon (hz _)
  refine ⟨n, hn, ?_⟩
  have hs : FinalTheorems.stalkId BD.idealSheaf (χ (closedPoint W)) =
      Ideal.span {(Z.X.presheaf.germ _ _ (hz (χ (closedPoint W)))).hom (f (χ (closedPoint W)))} :=
    BD.stalkId_idealSheaf (χ (closedPoint W)) _ (hz _)
  rw [idlAlong, hs, Ideal.map_span, Set.image_singleton]
  obtain ⟨u, hu⟩ := ha
  exact (Ideal.span_singleton_mul_right_unit u.isUnit _).symm.trans (congrArg (fun a => Ideal.span {a}) hu)
end GlobalTheory.TorRef
