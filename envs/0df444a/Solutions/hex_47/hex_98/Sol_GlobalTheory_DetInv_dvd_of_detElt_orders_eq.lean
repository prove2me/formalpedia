-- Prove2me | solution 1 for GlobalTheory.DetInv.dvd_of_detElt_orders_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:53:04.089232+00:00
-- url     : https://prove2.me/submissions/98e86636-73b5-4e78-ab9a-7ee3a111c918

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiPropertyStatement
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatible
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfLeadOrdersEq
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfTwistedEq
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantOrdersProperty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_AinfXi_ainf_local_xi_order
import Theorems.hex_07.hex_63.Thm_GlobalTheory_DetInv_dvd_of_lead_orders_eq
import Theorems.hex_c9.hex_bd.Thm_GlobalTheory_DetInv_dvd_of_twisted_eq
import Theorems.hex_78.hex_bd.Thm_GlobalTheory_DetInv_inA_mem_nonZeroDivisors
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_DetInv_mu_coeff_zero_ne_zero
import Theorems.hex_e6.hex_7e.Thm_GlobalTheory_T_ainf_coefficient_psi_property
import Theorems.hex_c2.hex_3a.Thm_GlobalTheory_T_relative_lattice_element_property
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
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ (N : ℕ) (Δ Δ' : RL p O Λ) (a : (Λ →+* O) → ℕ) (c : (Λ →+* O) → C) (c' : (Λ →+* O) → C), IsDetElt ε ψ N Δ → IsDetElt ε ψ N Δ' → HasOrders C ε N Δ a c → HasOrders C ε N Δ' a c' → Δ ∣ Δ' := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ ψ hψ N Δ Δ' a c c' hD hD' hO hO'
  obtain ⟨hAdom, -, hker, -, hnu, hxi, -⟩ := GlobalTheory.AinfXi.ainf_local_xi_order p C v O hv ε hε
  obtain ⟨hmu0, hmu, -⟩ := GlobalTheory.DetInv.mu_coeff_zero_ne_zero p C v O hv ε hε
  have hinj : Function.Injective (algebraMap O C) := hv.hom_inj
  have hinA : ∀ x : Ainf p O, (inA x : RL p O Λ) = x ⊗ₜ[ℤ_[p]] (1 : Λ) := fun x => by
    first | rfl | simp [inA, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self]
  have hθ : ∀ (σ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta σ f → ∀ x, f (inA x) = WittVector.fontaineTheta O p x := by
    intro σ f hf x; rw [hinA, hf, map_one, mul_one]
  have hθxi : WittVector.fontaineTheta O p (xi ε) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  have hψmu : ψ (inA (mu ε)) = inA (nu ε) := by
    rw [hinA, hψ, hinA, phiInv_mu]

  have hu' : ∀ (σ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta σ f → algebraMap O C (f (ψ Δ')) ≠ 0 := by
    intro σ f hf h0
    obtain ⟨k, hk⟩ := hD'.1
    have h1 := congrArg (fun x => algebraMap O C (f (ψ x))) hk
    simp only [map_pow, map_mul, hψmu, hθ σ f hf, h0, zero_mul] at h1
    exact pow_ne_zero N ((map_ne_zero_iff _ hinj).mpr hnu) h1
  obtain ⟨g, hΔg, g₁, hgg⟩ := hD.2
  obtain ⟨g', hΔg', -⟩ := hD'.2
  let ι := {q : (Λ →+* O) × (RL p O Λ →+* O) // IsTheta q.1 q.2}
  have hξ : (inA (xi ε) : RL p O Λ) ∈ nonZeroDivisors (RL p O Λ) :=
    GlobalTheory.DetInv.inA_mem_nonZeroDivisors p C v O hv ε hε Λ (xi ε) hxi
  obtain ⟨b, hb⟩ := GlobalTheory.DetInv.dvd_of_lead_orders_eq (RL p O Λ) C ι
    (fun i => (algebraMap O C).comp i.1.2) (inA (xi ε)) N (fun i => a i.1.1)
    (fun i => c i.1.1) (fun i => c' i.1.1) Δ Δ' (ψ Δ) (ψ Δ') g g' g₁ hξ
    (fun i => by
      show algebraMap O C (i.1.2 (inA (xi ε))) = 0
      rw [hθ _ _ i.2, hθxi, map_zero])
    (fun r hr => GlobalTheory.T.relative_lattice_element_property p C v O hv ε hε Λ r (fun σ f hf => hinj (by
      simpa using hr ⟨(σ, f), hf⟩)))
    (fun i => (hO i.1.1 i.1.2 i.2).1) (fun i => (hO i.1.1 i.1.2 i.2).2.1)
    (fun i => (hO i.1.1 i.1.2 i.2).2.2) (fun i => (hO' i.1.1 i.1.2 i.2).2.2)
    hΔg hΔg' (fun i => by simpa using hu' i.1.1 i.1.2 i.2) hgg.symm
  haveI := hAdom
  obtain ⟨Δs, hΔs⟩ := hD.1
  have hcoeff : (mu ε ^ N).coeff 0 ≠ 0 := by
    haveI : IsDomain (PreTilt O p) := PreTilt.isDomain C v O hv p
    have : ∀ n : ℕ, (mu ε ^ n).coeff 0 = (mu ε).coeff 0 ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
    rw [this]; exact pow_ne_zero N hmu0
  refine GlobalTheory.DetInv.dvd_of_twisted_eq (RL p O Λ) ψ (inA (mu ε ^ N)) Δ Δs Δ' g b
    (GlobalTheory.DetInv.inA_mem_nonZeroDivisors p C v O hv ε hε Λ _ (pow_ne_zero N hmu))
    (by
      show Δ * Δs = algebraMap (Ainf p O) (RL p O Λ) (mu ε ^ N)
      rw [map_pow]; exact hΔs.symm) hΔg (by rw [hb] at hΔg'; exact hΔg') ?_
  exact GlobalTheory.T.ainf_coefficient_psi_property p C v O hv Λ ψ hψ (mu ε ^ N) hcoeff
end GlobalTheory.DetInv
