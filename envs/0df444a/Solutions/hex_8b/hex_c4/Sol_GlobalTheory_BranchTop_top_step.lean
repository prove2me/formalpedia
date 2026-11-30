-- Prove2me | solution 1 for GlobalTheory.BranchTop.top_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:11.141381+00:00
-- url     : https://prove2.me/submissions/be3ba4cc-bc14-4347-bca0-7cee61ee4ba2

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_BranchTop_supp_kc
import Theorems.hex_19.hex_a5.Thm_GlobalTheory_BranchTop_supp_single
import Theorems.hex_a9.hex_f3.Thm_GlobalTheory_BranchTop_low_block
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_BranchTop_levi_block
import Theorems.hex_a1.hex_a4.Thm_GlobalTheory_BranchTop_diag_comm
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
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.BranchTop
theorem _root_.solution (act : ι → Mat R S →ₗ[ℂ] Module.End ℂ V)
    (hLie : ∀ w X Y, IsKC X → IsKC Y → act w (X * Y - Y * X) = act w X * act w Y - act w Y * act w X)
    (hComm : ∀ w w', w ≠ w' → ∀ X Y, IsKC X → IsKC Y → act w X * act w' Y = act w' Y * act w X)
    (c c' : ι → ℂ) (T N M : Submodule ℂ V)
    (hT : ∀ v ∈ T, ∀ w, act w (Eab (.inl r₀) (.inl r₀)) v = c w • v ∧
      act w (Eab (.inr s₀) (.inr s₀)) v = c' w • v)
    (hNT : N ≤ T)
    (hmin : ∀ P : Submodule ℂ V, N ≤ P →
      (∀ w L, Supp (lowP r₀ s₀) L → ∀ v ∈ P, act w L v ∈ P) → M ≤ P)
    (hTM : T ≤ M) : T ≤ N := by
  classical
  set D : Mat R S := Eab (.inl r₀) (.inl r₀) + Eab (.inr s₀) (.inr s₀) with hD
  have hDkc : IsKC D := by
    intro a b hab
    have h1 : IsKC (Eab (.inl r₀) (.inl r₀) : Mat R S) :=
      supp_kc (levi_block r₀ s₀) (supp_single (P := leviP r₀ s₀) (by simp [leviP]))
    have h2 : IsKC (Eab (.inr s₀) (.inr s₀) : Mat R S) :=
      supp_kc (levi_block r₀ s₀) (supp_single (P := leviP r₀ s₀) (by simp [leviP]))
    simp [hD, Matrix.add_apply, h1 a b hab, h2 a b hab]
  set h : Module.End ℂ V := ∑ w, act w D with hh
  set C : ℂ := ∑ w, (c w + c' w) with hC
  have happ : ∀ x, h x = ∑ w, act w D x := by
    intro x; simp [hh, LinearMap.sum_apply]
  have hcomm : ∀ w L, Supp (lowP r₀ s₀) L → ∀ x (μ : ℂ), h x = μ • x →
      h (act w L x) = (μ - 1) • act w L x := by
    intro w L hL x μ hx
    have hLkc : IsKC L := supp_kc (low_block r₀ s₀) hL
    have hterm : ∀ w', act w' D (act w L x) =
        act w L (act w' D x) - (if w' = w then act w L x else 0) := by
      intro w'
      by_cases hw : w' = w
      · subst hw
        have e := hLie w' D L hDkc hLkc
        rw [diag_comm r₀ s₀ hL, map_neg] at e
        have e2 := congrArg (fun F : Module.End ℂ V => F x) e
        simp only [LinearMap.neg_apply, LinearMap.sub_apply, Module.End.mul_apply] at e2
        simp only [if_true]
        rw [eq_sub_iff_add_eq] at e2 ⊢
        rw [← e2]; abel
      · have e := hComm w' w hw D L hDkc hLkc
        simp only [hw, if_false, sub_zero]
        rw [← Module.End.mul_apply, e, Module.End.mul_apply]
    rw [happ, Finset.sum_congr rfl (fun w' _ => hterm w'), Finset.sum_sub_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← map_sum, ← happ, hx, map_smul, sub_smul,
      one_smul]
  have hTe : ∀ v ∈ T, h v = C • v := by
    intro v hv
    rw [happ, hC, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hD, map_add, LinearMap.add_apply, (hT v hv w).1, (hT v hv w).2, add_smul]
  set E : ℕ → Submodule ℂ V := fun k => Module.End.eigenspace h (C - ((k : ℂ) + 1)) with hE
  set Elow : Submodule ℂ V := ⨆ k, E k with hElow
  have hP : N ⊔ Elow = N ⊔ Elow := rfl
  have hstab : ∀ w L, Supp (lowP r₀ s₀) L → ∀ v ∈ N ⊔ Elow, act w L v ∈ N ⊔ Elow := by
    intro w L hL v hv
    obtain ⟨n, hn, e, he, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right ?_)
    · refine (le_iSup E 0) ?_
      rw [hE, Module.End.mem_eigenspace_iff, hcomm w L hL n C (hTe n (hNT hn))]
      congr 1; push_cast; ring
    · refine Submodule.iSup_induction E (motive := fun x => act w L x ∈ Elow) he ?_ ?_ ?_
      · intro k x hx
        refine (le_iSup E (k + 1)) ?_
        rw [hE, Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hcomm w L hL x _ hx]
        congr 1; push_cast; ring
      · simp
      · intro x y hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
  have hsub : Elow ≤ ⨆ μ, ⨆ (_ : μ ≠ C), Module.End.eigenspace h μ := by
    refine iSup_le fun k => ?_
    refine le_iSup₂_of_le (f := fun μ (_ : μ ≠ C) => Module.End.eigenspace h μ)
      (C - ((k : ℂ) + 1)) ?_ le_rfl
    intro heq
    have : ((k : ℂ) + 1) = 0 := by linear_combination -heq
    exact absurd this (by exact_mod_cast Nat.succ_ne_zero k)
  have hdis := (Module.End.eigenspaces_iSupIndep h) C
  intro v hv
  obtain ⟨n, hn, e, he, hne⟩ := Submodule.mem_sup.1 (hmin _ le_sup_left hstab (hTM hv))
  have he' : e ∈ Module.End.eigenspace h C := by
    have : e = v - n := by rw [← hne]; abel
    rw [this, Module.End.mem_eigenspace_iff, map_sub, hTe v hv, hTe n (hNT hn), smul_sub]
  have h0 : e = 0 := (Submodule.disjoint_def.1 hdis) e he' (hsub he)
  rw [← hne, h0, add_zero]
  exact hn
end GlobalTheory.BranchTop
