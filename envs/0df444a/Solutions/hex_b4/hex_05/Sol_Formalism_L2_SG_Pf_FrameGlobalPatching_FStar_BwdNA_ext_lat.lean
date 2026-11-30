-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.ext_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:09.354282+00:00
-- url     : https://prove2.me/submissions/0f5b42da-68e5-40d4-a0eb-5d7bf79b0ca5

import Mathlib
import Definitions.hex_f1.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNA
import Definitions.hex_9f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNB
import Theorems.hex_fb.hex_9f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_oSmulW
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
private theorem coe_ne_zero_of_ne_zero (o : 𝓞 E) (h : o ≠ 0) : (o : E) ≠ 0 := by
  intro h'
  apply h
  first
  | exact_mod_cast h'
  | exact RingOfIntegers.ext h'
  | simpa using h'
private theorem inv_smul_apply_smul_eq_of_smul_mem {W : Type*} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
    (P : Submodule (𝓞 E) S.V) (f : P →ₗ[𝓞 E] W) (u : S.V) (a b : 𝓞 E) (ha : a ≠ 0) (hb : b ≠ 0)
    (hau : a • u ∈ P) (hbu : b • u ∈ P) :
    ((a : E))⁻¹ • f ⟨a • u, hau⟩ = ((b : E))⁻¹ • f ⟨b • u, hbu⟩ := by
  have ha' := coe_ne_zero_of_ne_zero a ha
  have hb' := coe_ne_zero_of_ne_zero b hb
  have h1 : (b : E) • f ⟨a • u, hau⟩ = (a : E) • f ⟨b • u, hbu⟩ := by
    rw [← oSmulW, ← oSmulW, ← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    exact smul_comm b a u
  calc ((a : E))⁻¹ • f ⟨a • u, hau⟩ = (((a : E))⁻¹ * ((b : E))⁻¹) • ((b : E) • f ⟨a • u, hau⟩) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hb', mul_one]
    _ = (((a : E))⁻¹ * ((b : E))⁻¹) • ((a : E) • f ⟨b • u, hbu⟩) := by rw [h1]
    _ = ((b : E))⁻¹ • f ⟨b • u, hbu⟩ := by
        rw [smul_smul, mul_comm ((a : E))⁻¹, mul_assoc, inv_mul_cancel₀ ha', mul_one]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
end
end

set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
theorem _root_.solution {W : Type*} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
    (U : Submodule E S.V) (P : Submodule (𝓞 E) S.V) (hPU : ∀ x ∈ P, x ∈ U)
    (hfull : ∀ u ∈ U, ∃ d : 𝓞 E, d ≠ 0 ∧ d • u ∈ P) (f : P →ₗ[𝓞 E] W) :
    ∃ F : U →ₗ[E] W, ∀ (x : S.V) (hx : x ∈ P), F ⟨x, hPU x hx⟩ = f ⟨x, hx⟩ := by
  classical
  choose d hd0 hdP using hfull
  have hmul : ∀ (u : S.V) (a b : 𝓞 E), a • u ∈ P → (b * a) • u ∈ P := by
    intro u a b h
    rw [mul_smul]
    exact P.smul_mem b h
  have hal : ∀ o : 𝓞 E, algebraMap (𝓞 E) E o = (o : E) := fun o => by first | rfl | simp
  refine ⟨{ toFun := fun x => ((d x.1 x.2 : E))⁻¹ • f ⟨d x.1 x.2 • x.1, hdP x.1 x.2⟩,
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    have e0 : d y.1 y.2 * d x.1 x.2 ≠ 0 := mul_ne_zero (hd0 _ _) (hd0 _ _)
    have hex : (d y.1 y.2 * d x.1 x.2) • x.1 ∈ P := hmul _ _ _ (hdP x.1 x.2)
    have hey : (d y.1 y.2 * d x.1 x.2) • y.1 ∈ P := by
      rw [mul_comm]
      exact hmul _ _ _ (hdP y.1 y.2)
    have hexy : (d y.1 y.2 * d x.1 x.2) • (x + y).1 ∈ P := by
      rw [Submodule.coe_add, smul_add]
      exact P.add_mem hex hey
    rw [inv_smul_apply_smul_eq_of_smul_mem S P f (x + y).1 _ _ (hd0 _ _) e0 (hdP _ _) hexy,
      inv_smul_apply_smul_eq_of_smul_mem S P f x.1 _ _ (hd0 _ _) e0 (hdP _ _) hex,
      inv_smul_apply_smul_eq_of_smul_mem S P f y.1 _ _ (hd0 _ _) e0 (hdP _ _) hey, ← smul_add, ← map_add]
    congr 2
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_add, smul_add]
  · intro c x
    simp only [RingHom.id_apply]
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq' := coe_ne_zero_of_ne_zero q hq0
    have ha' := coe_ne_zero_of_ne_zero _ (hd0 x.1 x.2)
    have e0 : q * d x.1 x.2 ≠ 0 := mul_ne_zero hq0 (hd0 _ _)
    have hcq : (q * d x.1 x.2) • ((algebraMap (𝓞 E) E p / algebraMap (𝓞 E) E q) • x.1) =
        p • (d x.1 x.2 • x.1) := by
      rw [oSmulW, oSmulW, oSmulW (o := d x.1 x.2), smul_smul, smul_smul, hal, hal]
      congr 1
      push_cast
      field_simp
    have hmem : (q * d x.1 x.2) • (((algebraMap (𝓞 E) E p / algebraMap (𝓞 E) E q) • x : U) : S.V) ∈ P := by
      rw [Submodule.coe_smul, hcq]
      exact P.smul_mem p (hdP x.1 x.2)
    rw [inv_smul_apply_smul_eq_of_smul_mem S P f _ _ _ (hd0 _ _) e0 (hdP _ _) hmem]
    have hsub : (⟨(q * d x.1 x.2) • (((algebraMap (𝓞 E) E p / algebraMap (𝓞 E) E q) • x : U) : S.V), hmem⟩ : P) =
        p • ⟨d x.1 x.2 • x.1, hdP x.1 x.2⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_smul]
      exact hcq
    rw [hsub, map_smul, oSmulW (o := p), smul_smul, smul_smul, hal, hal]
    congr 1
    push_cast
    field_simp
  · intro x hx
    have h1 : (1 : 𝓞 E) • x ∈ P := by
      rw [one_smul]
      exact hx
    refine (inv_smul_apply_smul_eq_of_smul_mem S P f x _ 1 (hd0 _ _) one_ne_zero (hdP _ _) h1).trans ?_
    have h2 : (⟨(1 : 𝓞 E) • x, h1⟩ : P) = ⟨x, hx⟩ := Subtype.ext (one_smul _ x)
    rw [h2]
    simp
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
