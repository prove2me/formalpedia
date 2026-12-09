-- Prove2me | solution 1 for GlobalTheory.GenBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:42:03.553161+00:00
-- url     : https://prove2.me/submissions/6cdc2e2d-e274-4c1c-a80c-c239088448a9

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ScalCompSpecMap
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
import Theorems.hex_1d.hex_aa.Thm_GlobalTheory_GenBasis_expands_resK
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_GenBasis_exists_comb
import Theorems.hex_29.hex_26.Thm_GlobalTheory_GenBasis_comb_inj
import Theorems.hex_38.hex_2f.Thm_P2M_GlobalTheory_GenBasis___inv_hom_dfe35b251552
import Theorems.hex_fc.hex_24.Thm_GlobalTheory_GenBasis_lin_of_eq
import Theorems.hex_d4.hex_9b.Thm_GlobalTheory_GenBasis_eq_of_lin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_UU_ExpExt_comb_inj
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenBasis
namespace GlobalTheory.GenBasis
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G]
      [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif (maximalIdeal R) D A G) (N : ℕ), 1 ≤ N →
    ∀ (n : ℕ) (σ : Fin n → H0 U.LG.L N) (Φ : Fin n → Fam D.toPre (FractionRing R) N)
      (f : Fin n → ∀ α, SecAb D.toPre N α), (∀ i e, U.ExpandsAt e N (σ i) (f i)) →
      (∀ i α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε N) ((Φ i).s α)
        (D.toPre.famφB α) (DegPre.famε N) (f i α) (DegPre.prB D.toPre (FractionRing R)).left 1) →
      LinearIndependent (FractionRing R) Φ → Submodule.span (FractionRing R) (Set.range Φ) = ⊤ →
      BasisAlong G U.LG.L N (toBase (algebraMap R (FractionRing R))) (fun i => upSec G (σ i)) := by
  intro R _ _ _ hR D A G _ _ hG U N hN n σ Φ f hE hf hli hsp
  have hadm : AdmBase R (maximalIdeal R) := ⟨hR.1, inferInstance, hR.2.1, hR.2.2.1⟩
  have : GeometricallyConnected G.hom := hG.geomConnected
  have hb : ∀ i, U.Expands N (resK U.toUnifPre N (σ i)) (Φ i) := fun i =>
    expands_resK U (σ i) (Φ i) (f i) (hE i) (hf i)
  intro s
  obtain ⟨c, hc⟩ := exists_comb hadm U hN _ Φ hb hsp (toK G U s)
  refine ⟨_, lin_of_eq G U σ s c hc, fun c' hc' => ?_⟩
  have e := comb_inj hadm U hN _ Φ hb hli _ _ ((eq_of_lin G U σ s c' hc').symm.trans hc)
  subst e
  funext i
  exact (Γ_inv_hom _ (c' i)).symm
end GlobalTheory.GenBasis
