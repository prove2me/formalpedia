-- Prove2me | solution 1 for GlobalTheory.ChainPts.PrePull.pull_frobA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:52:08.921598+00:00
-- url     : https://prove2.me/submissions/1c2e2655-1790-4452-95d3-3086ac220d92

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullback
import Definitions.hex_e5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSubschemeCounitIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariant
import Definitions.hex_3a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullback
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_MixedLocalChains_FrobQuot_isIso_unit_fibI
import Theorems.hex_d4.hex_60.Thm_GlobalTheory_MixedLocalChains_PullFrob_exists_fib_lift
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_07.hex_4a.Thm_P2M_GlobalTheory_QCoh_ClosedCounit_isIso_counit_subscheme__52ba976a8b27
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PrePull
local notation "pb" => Scheme.Modules.pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  {B B' : Vert.Model O} (g : Vert.Model.Hom B' B) {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts.PrePull
theorem _root_.solution (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) (h' : (p : Γ((fibI p B').subscheme, ⊤)) = 0)
    (M : AM B Λ) [M.V.IsQuasicoherent] :
    Nonempty ((pullA g.f).obj (frobA p h M) ≅ frobA p h' ((pullA g.f).obj M)) := by
  obtain ⟨f₀, hf₀⟩ := PullFrob.exists_fib_lift p g
  let i := (fibI p B).subschemeι
  let i' := (fibI p B').subschemeι
  let Fr := GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out h
  let Fr' := GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out h'
  have hsq : f₀ ≫ Fr ≫ i = (Fr' ≫ i') ≫ g.f := by
    rw [← Category.assoc, ← GlobalTheory.SS.FrobField.absFrob_nat f₀ p 1 Fact.out h' h, Category.assoc, hf₀,
      Category.assoc]
  let σ : frobFun p h ⋙ pb g.f ⟶ pb g.f ⋙ frobFun p h' :=
    bcMap (Scheme.Modules.pullbackPushforwardAdjunction i) (Scheme.Modules.pullbackPushforwardAdjunction i')
      (G₀ := pb f₀) (Scheme.Modules.pullbackComp i' g.f ≪≫ Scheme.Modules.pullbackCongr hf₀.symm ≪≫
        (Scheme.Modules.pullbackComp f₀ i).symm)
      (Scheme.Modules.pullbackComp f₀ (Fr ≫ i) ≪≫ Scheme.Modules.pullbackCongr hsq ≪≫
        (Scheme.Modules.pullbackComp (Fr' ≫ i') g.f).symm)
  let G := (pb (Fr ≫ i)).obj M.V
  have hk : smulHom ((pb g.f).obj ((Scheme.Modules.pushforward i).obj G)) (p : Γ(B'.X, ⊤)) = 0 := by
    have := VB.pullback_map_smulHom (F := (Scheme.Modules.pushforward i).obj G) g.f (p : Γ(B.X, ⊤))
    rw [map_natCast] at this
    rw [← this, smulHom_pushforward, map_natCast, h, smulHom_zero, Functor.map_zero, Functor.map_zero]
  have h₁ := FrobQuot.isIso_unit_fibI p B' _ hk
  have h₂ := ClosedCounit.isIso_counit_subschemeι (fibI p B) G
  have : IsIso (σ.app M.V) := by
    change IsIso (_ ≫ (Scheme.Modules.pushforward i').map (_ ≫ (pb f₀).map _ ≫ _))
    infer_instance
  exact ⟨Action.mkIso (asIso (σ.app M.V)) fun a => σ.naturality (M.ρ a : M.V ⟶ M.V)⟩
end GlobalTheory.ChainPts.PrePull
