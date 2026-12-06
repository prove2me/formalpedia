-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TypeLev.exists_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:55.73758+00:00
-- url     : https://prove2.me/submissions/ee14da1b-f539-44aa-bacb-ecd6d3092b65

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_c5.hex_14.Thm_GlobalTheory_Mem_Col2_TypeLev_inJSym_map
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {κ κ' K : Type} [Field κ] [Field κ'] [Field K] {n k rS t : ℕ} {zl : Bool}
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution (e : κ ≃+* κ') (emb : K →+* ℂ) (l : Lev κ K n) (g : Matrix (Fin n) (Fin n) κ' → ℂ)
    (hH : ∀ M, M ∈ l.H ↔ M ∈ JSymG κ n k rS t zl) (hl : ∀ M : l.H, emb ((l.lam M : Kˣ) : K) = g (M.1.1.map e)) :
    ∃ lam : JSymG κ' n k rS t zl →* ℂˣ, (∀ M, ((lam M : ℂˣ) : ℂ) = g M.1.1) ∧
      (∀ M, M ∈ l.H ↔ bc e.toRingHom M ∈ JSymG κ' n k rS t zl) ∧
      ∀ M hM hM', ((lam ⟨bc e.toRingHom M, hM'⟩ : ℂˣ) : ℂ) = emb ((l.lam ⟨M, hM⟩ : Kˣ) : K) := by
  have h1 : ∀ M, M ∈ l.H ↔ bc e.toRingHom M ∈ JSymG κ' n k rS t zl := fun M =>
    (hH M).trans (and_congr (inJSym_map e.toRingHom _) (inJSym_map e.toRingHom _)).symm
  have h2 : ∀ M : GL (Fin n) κ', bc e.toRingHom (bc e.symm.toRingHom M) = M := fun M =>
    Units.ext (Matrix.ext fun i j => e.apply_symm_apply _)
  let lam : JSymG κ' n k rS t zl →* ℂˣ := (Units.map emb.toMonoidHom).comp (l.lam.comp
    (((bc e.symm.toRingHom).comp (Subgroup.subtype _)).codRestrict l.H fun M => (h1 _).2 ((h2 M.1).symm ▸ M.2)))
  have h3 : ∀ M, ((lam M : ℂˣ) : ℂ) = g M.1.1 := fun M => (hl _).trans (congrArg g (congrArg Units.val (h2 M.1)))
  exact ⟨lam, h3, h1, fun M hM hM' => (h3 _).trans (hl ⟨M, hM⟩).symm⟩
end GlobalTheory.Mem.Col2.TypeLev
