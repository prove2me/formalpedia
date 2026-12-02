-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.card_le_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:55.034156+00:00
-- url     : https://prove2.me/submissions/2322e71f-31d6-4c47-9cf3-899e4aa86c39

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Theorems.hex_b6.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dual_map_of_isom
import Theorems.hex_ea.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isom_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (M n : ℕ) {ι : Type} [Fintype ι]
    (L : ι → Submodule (𝓞 E) S.V) (e : ι → Fin n → S.V)
    (he : ∀ c a, e c a ∈ dualSub S (L c))
    (hsep : ∀ c c', SameCls S M (L c) (L c') (e c) (e c') → c = c')
    (R : Finset ι) (hR : ∀ c, ∃ r ∈ R, IsoLat S (L c) (L r)) (Q : ℕ)
    (hQ : ∀ r ∈ R, (mulDual S M (L r)).relIndex (dualSub S (L r)) ≠ 0 ∧
      (mulDual S M (L r)).relIndex (dualSub S (L r)) ≤ Q) :
    Fintype.card ι ≤ R.card * Q ^ n := by
  classical
  choose ρ hρR hρ using hR
  choose γ hγi hγL using hρ
  have hfib : ∀ r ∈ R, (Finset.univ.filter (fun c => ρ c = r)).card ≤ Q ^ n := by
    intro r hr
    obtain ⟨h0, hle⟩ := hQ r hr
    set K := dualSub S (L r) with hK
    set H := (mulDual S M (L r)).addSubgroupOf K with hH
    have : H.FiniteIndex := ⟨h0⟩
    have : Finite (K ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
    have hm : ∀ (c : {c // ρ c = r}) (a : Fin n), γ c.1 (e c.1 a) ∈ K := fun c a => by
      have := dual_map_of_isom S (γ c.1) (hγi c.1) (hγL c.1) (he c.1 a)
      rw [c.2] at this
      exact this
    let g : {c // ρ c = r} → (Fin n → K ⧸ H) := fun c a => ((⟨γ c.1 (e c.1 a), hm c a⟩ : K) : K ⧸ H)
    have hg : Function.Injective g := by
      intro c c' hcc
      apply Subtype.ext
      apply hsep c.1 c'.1
      refine ⟨(γ c.1).trans (γ c'.1).symm, fun x y => ?_, fun x => ?_, fun a => ?_⟩
      · simp only [LinearEquiv.trans_apply]
        rw [isom_symm S _ (hγi c'.1), hγi c.1]
      · rw [hγL c.1 x, hγL c'.1 (((γ c.1).trans (γ c'.1).symm) x), LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, c.2, c'.2]
      · have h1 := congrFun hcc a
        simp only [g] at h1
        rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
        obtain ⟨z0, hz0, hz⟩ := AddSubgroup.mem_map.1 h1
        simp only [DistribSMul.toAddMonoidHom_apply, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hz
        have hLs : ∀ x, x ∈ L r ↔ (γ c'.1).symm x ∈ L c'.1 := fun x => by
          rw [hγL c'.1 ((γ c'.1).symm x), LinearEquiv.apply_symm_apply, c'.2]
        refine ⟨(γ c'.1).symm (-z0), dual_map_of_isom S (γ c'.1).symm (isom_symm S _ (hγi c'.1)) hLs
          (neg_mem hz0), ?_⟩
        have h2 : (M : E) • (-z0) = γ c.1 (e c.1 a) - γ c'.1 (e c'.1 a) := by
          rw [smul_neg, hz]
          abel
        rw [← LinearEquiv.map_smul, h2, map_sub, LinearEquiv.symm_apply_apply,
          LinearEquiv.trans_apply]
    have hc := Nat.card_le_card_of_injective g hg
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hc
    have hKH : Nat.card (K ⧸ H) ≤ Q := hle
    have hpow : Nat.card (K ⧸ H) ^ n ≤ Q ^ n := Nat.pow_le_pow_left hKH n
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc.trans hpow
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = ∑ r ∈ R, (Finset.univ.filter (fun c => ρ c = r)).card :=
        Finset.card_eq_sum_card_fiberwise (fun c _ => hρR c)
    _ ≤ ∑ _r ∈ R, Q ^ n := Finset.sum_le_sum hfib
    _ = R.card * Q ^ n := by rw [Finset.sum_const, smul_eq_mul]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
