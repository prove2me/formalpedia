-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.genMod_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:19.721441+00:00
-- url     : https://prove2.me/submissions/b9cde279-2ac2-418f-91b2-072cf2e32251

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_sub_gen
import Theorems.hex_57.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_castSucc
import Theorems.hex_1b.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_last
import Theorems.hex_32.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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



set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution (M : ℕ) (hM : M ≠ 0) : ∀ (r : ℕ) (Λ : Submodule (𝓞 E) (Fin r → E)), Λ.FG → GenMod Λ M := by
  intro r
  induction r with
  | zero =>
    intro Λ _
    refine ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun x _ => ⟨0, 0, zero_mem _, ?_⟩⟩
    exact Subsingleton.elim _ _
  | succ r ih =>
    intro Λ hΛ
    haveI : IsNoetherian (𝓞 E) Λ := isNoetherian_of_fg_of_noetherian _ hΛ

    let Λ0 : Submodule (𝓞 E) (Fin r → E) := Λ.comap ((snoc0 r).restrictScalars (𝓞 E))
    let φ : Λ0 →ₗ[𝓞 E] Λ :=
      { toFun := fun x => ⟨snoc0 r (x : Fin r → E), x.2⟩
        map_add' := fun x y => by ext1; simp
        map_smul' := fun a x => by
          ext1
          show snoc0 r (a • (x : Fin r → E)) = a • snoc0 r (x : Fin r → E)
          rw [← algebraMap_smul E a (x : Fin r → E), map_smul, algebraMap_smul] }
    have hφ : Function.Injective φ := by
      intro x y h
      exact Subtype.ext (snoc_zero_injective r (congrArg Subtype.val h))
    haveI : IsNoetherian (𝓞 E) Λ0 := isNoetherian_of_injective φ hφ
    have hΛ0 : Λ0.FG := (Submodule.fg_top _).1 (IsNoetherian.noetherian ⊤)
    obtain ⟨b0, hb0, hgen0⟩ := ih Λ0 hΛ0

    let P : Submodule (𝓞 E) E := Λ.map ((LinearMap.proj (Fin.last r) : (Fin (r + 1) → E) →ₗ[E] E).restrictScalars (𝓞 E))
    obtain ⟨a, ⟨xa, hxa, hxae⟩, hgenP⟩ := sub_gen M hM P (hΛ.map _)
    simp only [LinearMap.coe_restrictScalars, LinearMap.coe_proj, Function.eval] at hxae
    refine ⟨Fin.lastCases xa (fun j => snoc0 r (b0 j)), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]; exact hxa
      · simp only [Fin.lastCases_castSucc]; exact hb0 j
    · obtain ⟨c, p', ⟨xj, hxj, hxje⟩, hce⟩ := hgenP (x (Fin.last r)) ⟨x, hx, rfl⟩
      simp only [LinearMap.coe_restrictScalars, LinearMap.coe_proj, Function.eval] at hxje
      set y : Fin (r + 1) → E := x - c • xa - (M : E) • xj with hy
      have hyΛ : y ∈ Λ := by
        refine sub_mem (sub_mem hx (Submodule.smul_mem _ c hxa)) ?_
        have : (M : E) • xj = ((M : ℕ) : 𝓞 E) • xj := by
          rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        rw [this]
        exact Submodule.smul_mem _ _ hxj
      have hylast : y (Fin.last r) = 0 := by
        rw [hy]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hce, hxae, hxje, Algebra.smul_def, Algebra.smul_def]
        simp
      set y0 : Fin r → E := fun j => y j.castSucc with hy0
      have hyy : snoc0 r y0 = y := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [snoc_zero_last, hylast]
        · rw [snoc_zero_castSucc]
      have hy0Λ : y0 ∈ Λ0 := by
        show snoc0 r y0 ∈ Λ
        rw [hyy]; exact hyΛ
      obtain ⟨c', z0, hz0, hz0e⟩ := hgen0 y0 hy0Λ
      refine ⟨Fin.lastCases c c', xj + snoc0 r z0, add_mem hxj hz0, ?_⟩
      have hx' : x = c • xa + (M : E) • xj + snoc0 r y0 := by
        rw [hyy, hy]; abel
      rw [hx', hz0e, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, map_add, map_sum, smul_add]
      have hs : ∀ j, snoc0 r (c' j • b0 j) = c' j • snoc0 r (b0 j) := by
        intro j
        rw [← algebraMap_smul E (c' j) (b0 j), map_smul, algebraMap_smul]
      simp only [hs, map_smul]
      abel
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
