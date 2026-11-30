-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weight_zero_lowering_kills_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:50:20.972328+00:00
-- url     : https://prove2.me/submissions/11b10b2e-b789-4d07-b664-0d606c89c960

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Theorems.hex_7e.hex_ae.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_eigen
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) {v : V}
    (hv : v ∈ weightSp E 0) (a b : Fin n) (hab : a ≠ b) (he : E a b v = 0) : E b a v = 0 := by
  have hva : E a a v = 0 := by simpa using (mem_weightSpace_iff_diag_eigen.mp hv) a
  have hvb : E b b v = 0 := by simpa using (mem_weightSpace_iff_diag_eigen.mp hv) b
  have rAA : ∀ y, E a a (E b a y) = E b a (E a a y) - E b a y := by
    intro y
    have h := LinearMap.congr_fun (hE.1 a a b a) y
    rw [if_neg hab, if_pos rfl, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      zero_sub] at h
    rw [sub_eq_add_neg]
    exact sub_eq_iff_eq_add'.mp h
  have rBB : ∀ y, E b b (E b a y) = E b a (E b b y) + E b a y := by
    intro y
    have h := LinearMap.congr_fun (hE.1 b b b a) y
    rw [if_pos rfl, if_neg hab, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      sub_zero] at h
    exact sub_eq_iff_eq_add'.mp h
  have rEF : ∀ y, E a b (E b a y) = E b a (E a b y) + (E a a y - E b b y) := by
    intro y
    have h := LinearMap.congr_fun (hE.1 a b b a) y
    rw [if_pos rfl, if_pos rfl, LinearMap.sub_apply, LinearMap.sub_apply] at h
    exact sub_eq_iff_eq_add'.mp h
  have hstep : ∀ j : ℕ, E b a ((⇑(E b a))^[j] v) = (⇑(E b a))^[j+1] v :=
    fun j => (Function.iterate_succ_apply' _ j v).symm
  have hA : ∀ k : ℕ, E a a ((⇑(E b a))^[k] v) = -(k : K) • (⇑(E b a))^[k] v := by
    intro k
    induction k with
    | zero => simp [hva]
    | succ k ih =>
      rw [← hstep k, rAA, ih, map_smul]
      push_cast
      module
  have hB : ∀ k : ℕ, E b b ((⇑(E b a))^[k] v) = (k : K) • (⇑(E b a))^[k] v := by
    intro k
    induction k with
    | zero => simp [hvb]
    | succ k ih =>
      rw [← hstep k, rBB, ih, map_smul]
      push_cast
      module
  have hC : ∀ k : ℕ, E a b ((⇑(E b a))^[k+1] v) = -((k : K) * ((k : K) + 1)) • (⇑(E b a))^[k] v := by
    intro k
    induction k with
    | zero =>
      rw [← hstep 0, rEF]
      simp [he, hva, hvb]
    | succ k ih =>
      rw [← hstep (k+1), rEF, ih, map_smul, hstep k, hA (k+1), hB (k+1)]
      push_cast
      module
  have hex : ∃ k : ℕ, (⇑(E b a))^[k+1] v = 0 := by
    by_contra hne
    push_neg at hne
    have hli : LinearIndependent K (fun k : ℕ => (⇑(E b a))^[k+1] v) := by
      refine Module.End.eigenvectors_linearIndependent' (E a a)
        (fun k : ℕ => -(((k+1 : ℕ) : K))) ?_ _ ?_
      · intro i j hij
        simpa using hij
      · intro k
        rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
        exact ⟨hA (k+1), hne k⟩
    haveI := hli.finite
    exact not_finite ℕ
  have hdown : ∀ j : ℕ, (⇑(E b a))^[j+1] v = 0 → E b a v = 0 := by
    intro j
    induction j with
    | zero => intro h; simpa using h
    | succ j ih =>
      intro h
      apply ih
      have h2 := hC (j+1)
      rw [h, map_zero] at h2
      have hc : -(((j+1 : ℕ) : K) * (((j+1 : ℕ) : K) + 1)) ≠ 0 := by
        rw [neg_ne_zero]
        refine mul_ne_zero ?_ ?_
        · exact_mod_cast Nat.succ_ne_zero j
        · exact_mod_cast Nat.succ_ne_zero (j+1)
      exact (smul_eq_zero.mp h2.symm).resolve_left hc
  obtain ⟨k, hk⟩ := hex
  exact hdown k hk
end Formalism.MainNotions.G.GLWeightTheory
