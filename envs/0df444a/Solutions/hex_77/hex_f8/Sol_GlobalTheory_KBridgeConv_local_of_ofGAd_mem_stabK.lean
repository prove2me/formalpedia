-- Prove2me | solution 1 for GlobalTheory.KBridgeConv.local_of_ofGAd_mem_stabK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:37.373547+00:00
-- url     : https://prove2.me/submissions/e64bce8b-6981-4b7b-8a29-125866586471

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCommutesMajorant
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_KBridgeConv_finT_ofFinT
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_KBridgeConv_infT_ofFinT
import Theorems.hex_d0.hex_74.Thm_GlobalTheory_KBridgeConv_ofFinT_mem_latHat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_AdelicU_mem_latHat_iff
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AdelicU_mem_levelOpen_iff_latHat
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_03.hex_f8.Thm_GlobalTheory_IwLine_mat_ofGAd
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_57.hex_7f.Thm_GlobalTheory_KBridge_mem_latHat_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_LatticeLocalGlobal_mem_latHat_iff
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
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
open GlobalTheory GlobalTheory.KBridgeConv
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.KBridge GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.KBridgeConv
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n : ℕ) (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n), X.L.IsLattice E →
    ∀ g : GAd σ X.Jᵀ, GlobalTheory.IwLine.ofGAd σ X.J g ∈ GlobalTheory.StabHaar.stabK (σ := σ) B X →
      (∀ w, Commute ((matHom w.Completion σ X.Jᵀ (projArch σ X.Jᵀ w g)).1.map (infEmb (B.emb w))) (X.θ w)) ∧
      ∀ v, proj σ X.Jᵀ v g ∈ stabLoc σ X.Jᵀ X.L v := by
  intro F E _ _ _ _ _ σ B n X hL g hK
  obtain ⟨h1, h2⟩ := hK
  refine ⟨fun w => h1 w, ?_⟩
  have hfg : X.L.FG := hL.fg
  have hMM : (matHom (AF F) σ X.Jᵀ g⁻¹).1 * (matHom (AF F) σ X.Jᵀ g).1 = 1 := by
    rw [map_inv]; exact Units.inv_mul _
  have hfin : ∀ z : Fin n → AE F E, (fun i => finT F E (((matHom (AF F) σ X.Jᵀ g).1 *ᵥ z) i)) = Formalism.MainNotions.StandardLattice.finMat σ X.Jᵀ g *ᵥ fun i => finT F E (z i) :=
    fun z => funext fun i => RingHom.map_mulVec (finT F E).toRingHom _ _ i
  have hinf : ∀ z : Fin n → AE F E, (∀ i, infT F E (z i) = 0) → ∀ i, infT F E (((matHom (AF F) σ X.Jᵀ g).1 *ᵥ z) i) = 0 := by
    intro z hz i
    have e : ((infT F E).toRingHom ∘ z) = 0 := funext fun j => hz j
    refine (RingHom.map_mulVec (infT F E).toRingHom (matHom (AF F) σ X.Jᵀ g).1 z i).trans ?_
    rw [e, Matrix.mulVec_zero]
    rfl
  have hg : g ∈ levelOpen σ X.Jᵀ X.L := by
    refine (mem_levelOpen_iff_latHat σ X.Jᵀ hfg g).2 fun y => ?_
    let z : Fin n → AE F E := fun i => ofFinT F E (y i)
    have hzy : (fun i => finT F E (z i)) = y := funext fun i => finT_ofFinT _
    constructor
    · intro hy
      have hzL : z ∈ latHat X := ofFinT_mem_latHat X hy
      have := (h2 z hzL).1
      rw [GlobalTheory.IwLine.mat_ofGAd] at this
      have h := ((KBridge.mem_latHat_iff X _).1 this).2
      rw [hfin, hzy] at h
      exact h
    · intro hy
      have hw : (matHom (AF F) σ X.Jᵀ g).1 *ᵥ z ∈ latHat X := by
        rw [KBridge.mem_latHat_iff]
        refine ⟨hinf z (fun i => infT_ofFinT _), ?_⟩
        rw [hfin, hzy]; exact hy
      have := (h2 _ hw).2
      rw [← map_inv, GlobalTheory.IwLine.mat_ofGAd, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] at this
      have h := ((KBridge.mem_latHat_iff X _).1 this).2
      rw [hzy] at h
      exact h
  exact mem_levelOpen.1 hg
end GlobalTheory.KBridgeConv
