-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:25.340824+00:00
-- url     : https://prove2.me/submissions/e6143e7b-acab-425b-86cd-c3e3e910440d

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}
namespace GlobalTheory.Proof.LatticeNormalFormUnipotent
theorem _root_.solution [FiniteDimensional F Y] {X : Submodule F Y} {a : Fin c → Y}
    (p : Y →ₗ[F] X) (φ : Fin c → Y →ₗ[F] F)
    (hX : ∀ i, ∀ x ∈ X, φ i x = 0) (ha : ∀ i j, φ i (a j) = if j = i then 1 else 0)
    (hy : ∀ y, y = p y + ∑ i, φ i y • a i)
    (u : Fin c → Y) (hu1 : ∀ i, φ i (u i) = 1) (hu0 : ∀ i j, i < j → φ j (u i) = 0) :
    ∃ n : Y ≃ₗ[F] Y, (∀ x ∈ X, n x = x) ∧ (∀ i, n (u i) = a i) ∧ ∀ i, n (a i) - a i ∈ flag X a i := by
  let m : Y →ₗ[F] Y := LinearMap.id + ∑ i, (φ i).smulRight (u i - a i)
  have hm : ∀ y, m y = y + ∑ i, φ i y • (u i - a i) := fun y => by simp [m]
  have hmX : ∀ x ∈ X, m x = x := fun x hx => by simp [hm, fun i => hX i x hx]
  have hma : ∀ i, m (a i) = u i := fun i => by simp [hm, ha]
  have key : ∀ k : ℕ, ∀ y, (∀ j : Fin c, k ≤ j.1 → φ j y = 0) →
      ∃ x, (∀ j : Fin c, k ≤ j.1 → φ j x = 0) ∧ m x = y := by
    intro k
    induction k with
    | zero =>
      intro y h
      refine ⟨y, h, ?_⟩
      simp [hm, fun j => h j (Nat.zero_le _)]
    | succ k ih =>
      intro y h
      by_cases hk : k < c
      · obtain ⟨x, hx, hxy⟩ := ih (y - φ ⟨k, hk⟩ y • u ⟨k, hk⟩) (fun j hj => by
          rcases hj.eq_or_lt with hj | hj
          · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj.symm
            simp [hu1]
          · simp [h j hj, hu0 ⟨k, hk⟩ j hj])
        refine ⟨x + φ ⟨k, hk⟩ y • a ⟨k, hk⟩, fun j hj => ?_, ?_⟩
        · have : (⟨k, hk⟩ : Fin c) ≠ j := fun h => by rw [← h] at hj; simp at hj
          simp [hx j (by omega), ha, this]
        · rw [map_add, map_smul, hxy, hma, sub_add_cancel]
      · obtain ⟨x, hx, hxy⟩ := ih y (fun j hj => by have := j.2; omega)
        exact ⟨x, fun j hj => hx j (by omega), hxy⟩
  have hsurj : Function.Surjective m := fun y => by
    obtain ⟨x, -, hx⟩ := key c y (fun j hj => by have := j.2; omega)
    exact ⟨x, hx⟩
  let m' : Y ≃ₗ[F] Y := LinearEquiv.ofBijective m ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  have hn : ∀ x, m'.symm (m x) = x := fun x => m'.symm_apply_apply x
  refine ⟨m'.symm, fun x hx => ?_, fun i => ?_, fun i => ?_⟩
  · conv_lhs => rw [← hmX x hx]
    exact hn x
  · rw [← hma, hn]
  · obtain ⟨x, hx, hxy⟩ := key i.1 (a i - u i) (fun j hj => by
      rcases hj.eq_or_lt with hj | hj
      · obtain rfl : j = i := Fin.ext hj.symm
        simp [hu1, ha]
      · have hij : i < j := hj
        simp [hu0 i j hij, ha, hij.ne])
    have h1 : m'.symm (a i) - a i = x := by
      rw [← hn x, hxy, map_sub, ← hma, hn]
    rw [h1, hy x]
    refine add_mem (Submodule.mem_sup_left (p x).2) (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => ?_))
    by_cases hj : j < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hx j (not_lt.1 hj), zero_smul]
      exact zero_mem _
end GlobalTheory.Proof.LatticeNormalFormUnipotent
