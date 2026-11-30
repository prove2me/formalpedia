-- Prove2me | solution 1 for GlobalTheory.InducedPBW.Injective.symmetrisation_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:34.110535+00:00
-- url     : https://prove2.me/submissions/8cebcbbc-897a-420c-98a0-f3e40d20ef2d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Theorems.hex_f9.hex_fb.Thm_GlobalTheory_InducedPBW_Injective_exists_list
import Theorems.hex_ac.hex_b9.Thm_GlobalTheory_InducedPBW_Injective_prod_tmul_mem
import Theorems.hex_79.hex_4d.Thm_GlobalTheory_InducedPBW_Injective_exists_symbol
import Theorems.hex_1e.hex_75.Thm_GlobalTheory_InducedPBW_Injective_eq_zero_of_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.InducedPBW.Injective
theorem _root_.solution (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (h : IsKLieAct act)
    (hs : SymbolCongr act) (k : ℕ) (z) (hz : z ∈ symTens p q V k)
    (hz' : (indRel act).mkQ (LinearMap.rTensor V (symU p q) z) ∈ indFlt act k) : z = 0 := by
  obtain ⟨φ, hφ⟩ := exists_symbol act h
  have hF : ∀ j < k, indF act j ≤ (degLt ℂ (PIx p q) V k).comap φ := by
    intro j hj
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, rfl⟩
    let Lv : Ug p q →ₗ[ℂ] (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V) :=
      φ ∘ₗ (indRel act).mkQ ∘ₗ (TensorProduct.mk ℂ (Ug p q) V).flip v
    have hU : UgF p q j ≤ (degLt ℂ (PIx p q) V k).comap Lv := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      have h4 := Submodule.add_mem _ (degLt_mono (show l.length ≤ k by omega) (hφ l v))
        (degLt_mono (show l.length + 1 ≤ k by omega) (prod_tmul_mem l v))
      rw [sub_add_cancel] at h4
      exact h4
    exact hU hu
  have hlow : indFlt act k ≤ (degLt ℂ (PIx p q) V k).comap φ := by
    unfold indFlt
    exact iSup_le fun j => iSup_le fun hj => hF j hj
  have hsym : ∀ P : MvPolynomial (PIx p q) ℂ, P.IsHomogeneous k → ∀ v : V,
      φ ((indRel act).mkQ (symU p q P ⊗ₜ[ℂ] v)) - P ⊗ₜ[ℂ] v ∈ degLt ℂ (PIx p q) V k := by
    intro P hP v
    let M : MvPolynomial (PIx p q) ℂ →ₗ[ℂ] (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V) :=
      φ ∘ₗ (indRel act).mkQ ∘ₗ (TensorProduct.mk ℂ (Ug p q) V).flip v ∘ₗ symU p q -
        (TensorProduct.mk ℂ (MvPolynomial (PIx p q) ℂ) V).flip v
    have hM : ∀ Q, M Q = φ ((indRel act).mkQ (symU p q Q ⊗ₜ[ℂ] v)) - Q ⊗ₜ[ℂ] v := fun Q => rfl
    rw [← hM, P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hdeg : α.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hα)
    have hmon : monomial α (coeff α P) = coeff α P • monomial α (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [hM]
    obtain ⟨l, hl, hprod⟩ := exists_list α
    have hc := hs l v
    have h1 := hφ l v
    rw [hprod, hl, hdeg] at hc h1
    have h8 : φ ((indRel act).mkQ ((l.map (ugι p q)).prod ⊗ₜ[ℂ] v) -
        (indRel act).mkQ (symU p q (monomial α 1) ⊗ₜ[ℂ] v)) ∈ degLt ℂ (PIx p q) V k := hlow hc
    have key := Submodule.sub_mem _ h1 h8
    rw [map_sub, sub_sub_sub_cancel_left] at key
    exact key
  have hzsym : φ ((indRel act).mkQ (LinearMap.rTensor V (symU p q) z)) - z ∈
      degLt ℂ (PIx p q) V k := by
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    clear hz hz'
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul P v =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype]
      exact hsym P.1 P.2 v
    | add w w' hw hw' =>
      have h5 := Submodule.add_mem _ hw hw'
      simp only [map_add]
      rw [add_sub_add_comm]
      exact h5
  have hz0 : z ∈ degLt ℂ (PIx p q) V k := by
    have h7 : φ ((indRel act).mkQ (LinearMap.rTensor V (symU p q) z)) ∈ degLt ℂ (PIx p q) V k :=
      hlow hz'
    have h6 := Submodule.sub_mem _ h7 hzsym
    rwa [sub_sub_cancel] at h6
  exact eq_zero_of_mem hz hz0
end GlobalTheory.InducedPBW.Injective
