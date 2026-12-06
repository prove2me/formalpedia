-- Prove2me | solution 1 for GlobalTheory.MtInType.stdX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:07.704726+00:00
-- url     : https://prove2.me/submissions/a2c4a39f-a205-482d-bdef-f342090484f5

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_d3.hex_c5.Thm_GlobalTheory_MtInType_km_eq
import Theorems.hex_99.hex_ac.Thm_GlobalTheory_MtInType_red_eq
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_MtInType_extension_conj_character_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_9d.hex_df.Thm_Formalism_IndefR_Lev_levFn_withP
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} (hr : D.R.r ≤ V.rank) (Pg Q : Finset (Pl D.host.E)) (chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
variable {G₀ : Type} [Group G₀]
namespace GlobalTheory.MtInType
theorem _root_.solution (hg : V.gram = 1) {P : principalLevelFrame.RowPsi V V.rank} (hU : UnitFr P)
    (red : (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q →* G₀) (eG : G₀ ≃* G0 Pg D.R.r)
    (P₀ : Subgroup G₀) (ψ₀ : P₀ →* D.what₂.LLˣ)
    (hred : ∀ q : (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q, eG (red q) =
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (Formalism.UG.bc (swapAE D) ((q : Bridge.Gf V) : GL _ _)))
    (g : Formalism.AUTREP.GAf D.host.E V.rank) (hJ : g ∈ stdJ (datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi))
    (h : toGf P g ∈ (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q) (hP : red ⟨_, h⟩ ∈ P₀) :
    stdX (datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi) ⟨g, hJ⟩ =
      (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).ch ⟨_, h⟩ *
        ((Units.map D.what₂.embLL.toMonoidHom).comp ψ₀⁻¹) ⟨red ⟨_, h⟩, hP⟩ := by
  have e1 : stdX (datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi) ⟨g, hJ⟩ =
      ext1 (levPOf eG D.what₂.embLL P₀ ψ₀).conj.H (levPOf eG D.what₂.embLL P₀ ψ₀).conj.chi
        (rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (km D V.rank g)) *
      levFn 1 (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)) (km D V.rank g) :=
    levFn_withP (V := V) (L := datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) _ _
  have e2 : (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).ch ⟨_, h⟩ =
      levFn 1 (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)) (km D V.rank g) :=
    congrArg (levFn 1 (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi))) (km_eq P hU g)
  have e3 : ext1 (levPOf eG D.what₂.embLL P₀ ψ₀).conj.H (levPOf eG D.what₂.embLL P₀ ψ₀).conj.chi
        (rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (km D V.rank g)) =
      ((Units.map D.what₂.embLL.toMonoidHom).comp ψ₀⁻¹) ⟨red ⟨_, h⟩, hP⟩ := by
    exact extension_conj_character_eq Pg eG D.what₂.embLL P₀ ψ₀ _ hP _ (red_eq hr Pg Q chi xi hU red eG hred g h)
  exact e1.trans ((mul_comm _ _).trans (congrArg₂ (· * ·) e2.symm e3))
end GlobalTheory.MtInType
