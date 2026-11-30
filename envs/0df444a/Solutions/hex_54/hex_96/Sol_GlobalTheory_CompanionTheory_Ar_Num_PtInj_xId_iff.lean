-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.xId_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:51:21.280126+00:00
-- url     : https://prove2.me/submissions/6e58c1cd-48a0-4dc3-a92b-7b5da1b73021

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_flagSub
import Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xIdeal_res
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xId
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
    {F : Type} [Field F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s)
    (hle : ∀ g ∈ D.M, ∀ x, g x ∈ RC) (M : Submodule RC ((Fin n → F) → C))
    (hMD : ∀ g, g ∈ D.M ↔ g ∈ M) (i : Fin n) (σ₁ : MulChar F RC) (χ₁ : F → C)
    (hχ₁ : ∀ a, χ₁ a = (σ₁ a : RC)) (c₁ : RC)
    (hX : xIdeal (stepOrderRes M (flagSub (Pi.basisFun F (Fin n)) i)
      (Pi.basisFun F (Fin n) i)) σ₁ = Ideal.span {c₁}) (t : C) :
    t ∈ D.xId χ₁ i ↔ ∃ r : RC, t = r * c₁ := by
  rw [mem_xId]
  constructor
  · rintro ⟨g, hg, h⟩
    have hi : Pi.basisFun F (Fin n) i ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) := by
      refine mem_flagSub.2 fun k hk => ?_
      have : k ≠ i := fun e => by subst e; omega
      simp [Pi.single_eq_of_ne this]
    have h1 := h _ hi
    have h2 : χ₁ 1 = 1 := by rw [hχ₁]; simp
    simp only [Pi.basisFun_apply, Pi.single_eq_same, h2, mul_one] at h1
    have ht : t ∈ RC := by
      rw [← h1]
      exact hle g hg _
    have h3 : (⟨t, ht⟩ : RC) ∈ Ideal.span {c₁} := by
      rw [← hX, mem_xIdeal_res]
      refine ⟨g, (hMD g).1 hg, fun x hx => ?_⟩
      rw [h x hx, hχ₁]
      rfl
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h3
    exact ⟨a, by simpa using (congrArg Subtype.val ha).symm⟩
  · rintro ⟨a, rfl⟩
    have h3 : c₁ ∈ xIdeal (stepOrderRes M (flagSub (Pi.basisFun F (Fin n)) i)
        (Pi.basisFun F (Fin n) i)) σ₁ := by
      rw [hX]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨g, hg, h⟩ := (mem_xIdeal_res M i σ₁ c₁).1 h3
    refine ⟨a • g, (hMD _).2 (M.smul_mem a hg), fun x hx => ?_⟩
    have h4 : (a • g) x = (a : C) * g x := rfl
    rw [h4, h x hx, hχ₁]
    simp only [mul_assoc]
    rfl
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
