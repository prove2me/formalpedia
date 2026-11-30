-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.eig_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:52:10.466716+00:00
-- url     : https://prove2.me/submissions/7ffadbcd-aa22-4731-96b8-d14aa5cb16c1

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_eig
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Φ : V →ₗ[ℂ] H)
    (C : Module.End ℂ V) (c : ℝ) (hsym : ∀ x y, ⟪Φ x, Φ (C y)⟫_ℂ = ⟪Φ (C x), Φ y⟫_ℂ) :
    ∀ (n : ℕ) (S : Submodule ℂ V), FiniteDimensional ℂ S → Module.finrank ℂ S = n →
      (∀ x ∈ S, C x ∈ S) → (∀ x ∈ S, Φ x = 0 → x = 0) →
      (∀ (t : ℂ), ∀ v ∈ S, v ≠ 0 → C v = t • v → c ≤ t.re) →
      ∀ y ∈ S, c * ‖Φ y‖ ^ 2 ≤ (⟪Φ y, Φ (C y)⟫_ℂ).re := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hfd hn hst hdef heig y hy
    by_cases hS : S = ⊥
    · subst hS
      rw [Submodule.mem_bot] at hy
      simp [hy]
    obtain ⟨t, v, hv, hv0, hCv⟩ := exists_eig C S hS hst
    have hΦv : Φ v ≠ 0 := fun h => hv0 (hdef v hv h)
    have hvv : ⟪Φ v, Φ v⟫_ℂ ≠ 0 := by rwa [Ne, inner_self_eq_zero]
    set S' : Submodule ℂ V := S ⊓ LinearMap.ker ((innerₛₗ ℂ (Φ v)) ∘ₗ Φ) with hS'
    have hmem : ∀ z, z ∈ S' ↔ z ∈ S ∧ ⟪Φ v, Φ z⟫_ℂ = 0 := by intro z; simp [hS']
    have hlt : S' < S := by
      refine lt_of_le_of_ne inf_le_left fun h => hvv ?_
      rw [← h] at hv
      exact ((hmem v).mp hv).2
    haveI : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hlt.le
    have hst' : ∀ x ∈ S', C x ∈ S' := by
      intro x hx
      rw [hmem] at hx ⊢
      refine ⟨hst x hx.1, ?_⟩
      rw [hsym, hCv, map_smul, inner_smul_left, hx.2, mul_zero]
    have key := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) S' inferInstance rfl hst'
      (fun x hx => hdef x (hlt.le hx)) (fun t v hv => heig t v (hlt.le hv))
    set α : ℂ := ⟪Φ v, Φ y⟫_ℂ / ⟪Φ v, Φ v⟫_ℂ with hα
    have hy' : y - α • v ∈ S' := by
      rw [hmem]
      refine ⟨S.sub_mem hy (S.smul_mem _ hv), ?_⟩
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hα, div_mul_cancel₀ _ hvv, sub_self]
    obtain ⟨z, hz⟩ : ∃ z, z = y - α • v := ⟨_, rfl⟩
    rw [← hz] at hy'
    obtain ⟨w, hw⟩ : ∃ w, w = α • v := ⟨_, rfl⟩
    have hyz : y = w + z := by rw [hz, hw]; abel
    have h1 : ⟪Φ w, Φ z⟫_ℂ = 0 := by rw [hw, map_smul, inner_smul_left, ((hmem z).mp hy').2, mul_zero]
    have h2 : ⟪Φ w, Φ (C z)⟫_ℂ = 0 := by
      rw [hw, map_smul, inner_smul_left, ((hmem _).mp (hst' z hy')).2, mul_zero]
    have h3 : ⟪Φ z, Φ w⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, map_zero]
    have hCw : C w = t • w := by rw [hw, map_smul, hCv, smul_comm]
    have k := key z hy'
    have ht := heig t v hv hv0 hCv
    have e1 : ‖Φ y‖ ^ 2 = ‖Φ w‖ ^ 2 + ‖Φ z‖ ^ 2 := by
      rw [hyz, map_add, @norm_add_sq ℂ, h1]; simp
    have e2 : (⟪Φ y, Φ (C y)⟫_ℂ).re = t.re * ‖Φ w‖ ^ 2 + (⟪Φ z, Φ (C z)⟫_ℂ).re := by
      rw [hyz]
      simp only [map_add, hCw, map_smul, inner_add_left, inner_add_right, inner_smul_right, h2, h3,
        inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [e1, e2]
    nlinarith [sq_nonneg ‖Φ w‖]
end GlobalTheory.FiltrationEquivalenceRelation
