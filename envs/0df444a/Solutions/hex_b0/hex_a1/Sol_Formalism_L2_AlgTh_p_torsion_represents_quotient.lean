-- Prove2me | solution 1 for Formalism.L2.AlgTh.p_torsion_represents_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:35.095983+00:00
-- url     : https://prove2.me/submissions/b7f0298b-f352-4340-8b63-c36b3316ac04

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerHalf
import Theorems.hex_04.hex_b7.Thm_Formalism_L2_AlgTh_KH_embH_smul
import Theorems.hex_5a.hex_32.Thm_Formalism_L2_AlgTh_KH_embH_nat
import Theorems.hex_1a.hex_c0.Thm_Formalism_L2_AlgTh_KH_smul_mem_of
import Theorems.hex_57.hex_3b.Thm_Formalism_L2_AlgTh_KH_trace_coprime
import Theorems.hex_8c.hex_89.Thm_Formalism_L2_AlgTh_KH_ring_facts
import Theorems.hex_74.hex_1f.Thm_Formalism_L2_AlgTh_KH_prod_E
import Theorems.hex_73.hex_ae.Thm_Formalism_L2_AlgTh_KH_ne_zero_E
import Theorems.hex_5a.hex_a3.Thm_Formalism_L2_AlgTh_KH_half_to
import Theorems.hex_24.hex_78.Thm_Formalism_L2_AlgTh_KH_half_of
import Theorems.hex_4e.hex_c2.Thm_Formalism_L2_AlgTh_KH_mem_killIn
import Theorems.hex_7f.hex_d1.Thm_P2M_Formalism_L2_AlgTh_KH_mem_cLat__f6b6951e8525
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_36.hex_0b.Thm_Formalism_L2_Ker_embH_inj
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_e4.hex_a9.Thm_Formalism_L2_Ker_expS_eq_one
import Theorems.hex_27.hex_2c.Thm_Formalism_L2_Ker_homAt_le_locP_perO
import Theorems.hex_04.hex_22.Thm_Formalism_L2_Ker_lf_mulLat
import Theorems.hex_2f.hex_5a.Thm_Formalism_L2_Ker_mem_of_forall_locP
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_67.hex_9d.Thm_Formalism_L2_Ker_ti_exists_lift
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
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps)
open Formalism.L2.Col (Fields Sp HomE homAt divLat mulLat IsSdLat conjPrime₂ cO algebraMap_cO mem_conjP)
open Formalism.L2.Ker (Amb VCx LamC BC embH perO halfAO halfBO twist₂ expS mem_twO nat_smul_mem mem_of_forall_locP
  expS_cases expS_eq_one embH_inj homAt_le_locP_perO lf_mulLat ti_exists_lift)
open Formalism.HermitianLatticesTheory (localization₂)
namespace Formalism.L2.AlgTh
theorem _root_.solution : HalfP := by
  intro X A a b S N N' p hp hp2 hpd hN hN' hLa π pE hq hpp hsplit c' hc' hpc' S₂ hR
  obtain ⟨hδ, hTau, -, -, -, -⟩ := hLa
  obtain ⟨h1, h2, hS⟩ := hsplit
  obtain ⟨r1, r2, r3⟩ := hR
  obtain ⟨T, hT, hTc⟩ := KH.trace_coprime A.d p hp hp2 hpd π hq hpp
  obtain ⟨hprod, hsum⟩ := KH.ring_facts A.σ₀ π pE p T hTau h1 h2 hpp hT
  have hcop : ∃ α β : 𝓞 X.E, α * (pE + cO X.E pE) + β * (p : 𝓞 X.E) = 1 := by
    obtain ⟨u, v, huv⟩ := hTc
    refine ⟨u, v, ?_⟩
    rw [hsum]
    have := congrArg (Int.cast : ℤ → 𝓞 X.E) huv
    push_cast at this
    exact this
  obtain ⟨ha0, hb0⟩ := KH.ne_zero_E p pE hp.pos hprod
  have hab : (algebraMap (𝓞 X.E) X.E pE) * (algebraMap (𝓞 X.E) X.E (cO X.E pE)) = (p : X.E) := KH.prod_E p pE hprod
  have hainv : (algebraMap (𝓞 X.E) X.E pE) * (algebraMap (𝓞 X.E) X.E pE)⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hbinv : (algebraMap (𝓞 X.E) X.E (cO X.E pE)) * (algebraMap (𝓞 X.E) X.E (cO X.E pE))⁻¹ = 1 := mul_inv_cancel₀ hb0
  have ha : ∀ τ, X.embC A.σ₀ τ (algebraMap (𝓞 X.E) X.E pE) = π := h1
  have hb : ∀ τ, X.embC A.σ₀ τ (algebraMap (𝓞 X.E) X.E (cO X.E pE)) = conj π := h2
  have hΛ : ∀ y, y ∈ LamC (X.embC A.σ₀) A.δ A.AA N N' ↔ ∃ w ∈ perO A.AA N N', embH (X.embC A.σ₀) A.δ w = y := fun y => AddSubgroup.mem_map
  have hB : ∀ y, y ∈ BC (X.embC A.σ₀) A.δ A.AA S N N' (p * c') ↔ ∃ w ∈ twist₂ (perO A.AA N N') (p * c') (expS S), embH (X.embC A.σ₀) A.δ w = y :=
    fun y => AddSubgroup.mem_map
  have hsa : ∀ x : HomE X.E a b, embH (X.embC A.σ₀) A.δ ((algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE) • x) = (conj π / π) • embH (X.embC A.σ₀) A.δ x :=
    fun (x : HomE X.E a b) => KH.embH_smul _ _ _ _ (fun τ => by rw [map_div₀, ha, hb]) x
  have hsb : ∀ x : HomE X.E a b, embH (X.embC A.σ₀) A.δ (algebraMap (𝓞 X.E) X.E (cO X.E pE) • x) = conj π • embH (X.embC A.σ₀) A.δ x :=
    fun (x : HomE X.E a b) => KH.embH_smul _ _ _ _ hb x
  have hinj : ∀ w w' : HomE X.E a b, embH (X.embC A.σ₀) A.δ w = embH (X.embC A.σ₀) A.δ w' → w = w' := by
    intro w w' h
    obtain ⟨τ⟩ := hTau
    apply (Pi.basisFun X.E (Fin a)).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    have hij : A.δ * X.embC A.σ₀ τ (w (Pi.single j 1) i) = A.δ * X.embC A.σ₀ τ (w' (Pi.single j 1) i) :=
      congr_fun (congr_fun (congr_fun h τ) i) j
    exact (X.embC A.σ₀ τ).injective (mul_left_cancel₀ hδ hij)
  have K1 : ∀ x ∈ S₂, ∃ w ∈ twist₂ (perO A.AA N N') (p * c') (expS S), embH (X.embC A.σ₀) A.δ w = x ∧ (algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) • w ∈ perO A.AA N N' := by
    intro x hx
    obtain ⟨hxB, hxp⟩ := (KH.mem_killIn _ _ _ x).mp (r1 x hx)
    obtain ⟨w, hw, rfl⟩ := (hB _).mp hxB
    obtain ⟨w', hw', he⟩ := (hΛ _).mp hxp
    have hww : w' = (p : X.E) • w := hinj _ _ (by rw [he, KH.embH_nat])
    have hpw : (p : X.E) • w ∈ perO A.AA N N' := by rw [← hww]; exact hw'
    exact ⟨w, hw, rfl, KH.half_to S p pE hS hprod hcop (perO A.AA N N') hp.pos c' hc' hw hpw⟩
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw, rfl, haw⟩ := K1 x hx
    rw [KH.mem_cLat']
    refine ⟨embH (X.embC A.σ₀) A.δ ((algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) • w), (hΛ _).mpr ⟨_, haw, rfl⟩, ?_⟩
    rw [← hsa, smul_smul, div_mul_div_comm, mul_comm (algebraMap (𝓞 X.E) X.E (cO X.E pE)) (algebraMap (𝓞 X.E) X.E pE), div_self (mul_ne_zero ha0 hb0), one_smul]
  · refine r2 x hx y hy ?_
    obtain ⟨z, hz, hze⟩ := (KH.mem_cLat' _ _ _).mp hxy
    obtain ⟨m, hm, rfl⟩ := (hΛ z).mp hz
    rw [← hze, ← hsb]
    exact (hΛ _).mpr ⟨_, KH.smul_mem_of _ hm (cO X.E pE) rfl, rfl⟩
  · obtain ⟨z0, hz0, rfl⟩ := (KH.mem_cLat' _ _ y).mp hy
    obtain ⟨m, hm, rfl⟩ := (hΛ z0).mp hz0
    have hcp : IsCoprime (c' : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc'))
    obtain ⟨u, k, hu⟩ := hcp
    have huE : ((u * c' : ℤ) : X.E) + (k : X.E) * (p : X.E) = 1 := by
      have := congrArg (Int.cast : ℤ → X.E) hu
      push_cast at this ⊢
      linear_combination this
    obtain ⟨hz1, hz2⟩ := KH.half_of S p pE hS hprod hcop (perO A.AA N N') hp.pos c' hc' u hm
    have ht : embH (X.embC A.σ₀) A.δ (((u * c' : ℤ) : X.E) • (algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE) • m) ∈ killIn (p : ℂ) (BC (X.embC A.σ₀) A.δ A.AA S N N' (p * c')) (LamC (X.embC A.σ₀) A.δ A.AA N N') :=
      (KH.mem_killIn _ _ _ _).mpr ⟨(hB _).mpr ⟨_, hz1, rfl⟩, (hΛ _).mpr ⟨_, hz2, KH.embH_nat _ _ p _⟩⟩
    obtain ⟨x, hxS, htx⟩ := r3 _ ht
    obtain ⟨w, hw, rfl, haw⟩ := K1 x hxS
    obtain ⟨m₁, hm₁, he₁⟩ := (hΛ _).mp htx
    have hm₁w : m₁ = ((u * c' : ℤ) : X.E) • (algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE) • m - w := hinj _ _ (by rw [he₁, map_sub])
    have hm₀ : (algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) • m₁ ∈ perO A.AA N N' := by
      rw [hm₁w, smul_sub]
      refine sub_mem ?_ haw
      rw [smul_smul, smul_smul,
        show algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE) * ((u * c' : ℤ) : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE) = ((u * c' : ℤ) : X.E) from by
          linear_combination (((u * c' : ℤ) : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE)) * (algebraMap (𝓞 X.E) X.E (cO X.E pE))⁻¹) * hainv + ((u * c' : ℤ) : X.E) * hbinv]
      exact KH.smul_mem_of _ hm ((u * c' : ℤ) : 𝓞 X.E) (map_intCast _ _)
    have hw₁ : w = (((u * c' : ℤ) : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE)) • m - m₁ := by
      rw [hm₁w, smul_smul]
      abel
    obtain ⟨α, β, hαβ⟩ := id hcop
    have h𝓞 : α * pE + (α + β * pE) * cO X.E pE = 1 := by linear_combination hαβ + β * hprod
    have hcopE : algebraMap (𝓞 X.E) X.E α * (algebraMap (𝓞 X.E) X.E pE) + (algebraMap (𝓞 X.E) X.E α + algebraMap (𝓞 X.E) X.E β * (algebraMap (𝓞 X.E) X.E pE)) * (algebraMap (𝓞 X.E) X.E (cO X.E pE)) = 1 := by
      have := congrArg (algebraMap (𝓞 X.E) X.E) h𝓞
      simp only [map_add, map_mul, map_one] at this
      exact this
    have hm₃ : ((k : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE))) • m + (algebraMap (𝓞 X.E) X.E α * (algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) +
        (algebraMap (𝓞 X.E) X.E α + algebraMap (𝓞 X.E) X.E β * (algebraMap (𝓞 X.E) X.E pE))) • m₁ ∈ perO A.AA N N' := by
      refine add_mem (KH.smul_mem_of _ hm ((k : 𝓞 X.E) * cO X.E pE) (by simp only [map_mul, map_intCast])) ?_
      rw [add_smul, ← smul_smul]
      exact add_mem (KH.smul_mem_of _ hm₀ α rfl) (KH.smul_mem_of _ hm₁ (α + β * pE) (by simp only [map_add, map_mul]))
    refine ⟨embH (X.embC A.σ₀) A.δ w, hxS, ?_⟩
    rw [KH.mem_cLat']
    refine ⟨embH (X.embC A.σ₀) A.δ (((k : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE))) • m + (algebraMap (𝓞 X.E) X.E α * (algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) +
        (algebraMap (𝓞 X.E) X.E α + algebraMap (𝓞 X.E) X.E β * (algebraMap (𝓞 X.E) X.E pE))) • m₁), (hΛ _).mpr ⟨_, hm₃, rfl⟩, ?_⟩
    rw [← hsb, ← hsa, ← map_sub]
    congr 1
    rw [hw₁, smul_add, smul_smul, smul_smul,
      show algebraMap (𝓞 X.E) X.E (cO X.E pE) * ((k : X.E) * algebraMap (𝓞 X.E) X.E (cO X.E pE)) = algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE - ((u * c' : ℤ) : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE) / algebraMap (𝓞 X.E) X.E pE) from by
        linear_combination ((algebraMap (𝓞 X.E) X.E (cO X.E pE)) * (algebraMap (𝓞 X.E) X.E pE)⁻¹) * huE + ((algebraMap (𝓞 X.E) X.E (cO X.E pE)) * (algebraMap (𝓞 X.E) X.E pE)⁻¹ * (k : X.E)) * hab - ((k : X.E) * (algebraMap (𝓞 X.E) X.E (cO X.E pE)) ^ 2) * hainv,
      show algebraMap (𝓞 X.E) X.E (cO X.E pE) * (algebraMap (𝓞 X.E) X.E α * (algebraMap (𝓞 X.E) X.E pE / algebraMap (𝓞 X.E) X.E (cO X.E pE)) + (algebraMap (𝓞 X.E) X.E α + algebraMap (𝓞 X.E) X.E β * (algebraMap (𝓞 X.E) X.E pE))) = 1 from by
        linear_combination hcopE + (algebraMap (𝓞 X.E) X.E α * (algebraMap (𝓞 X.E) X.E pE)) * hbinv,
      one_smul, sub_smul]
    abel
end Formalism.L2.AlgTh
