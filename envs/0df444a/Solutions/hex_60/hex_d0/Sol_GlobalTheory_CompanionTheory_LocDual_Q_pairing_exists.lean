-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.pairing_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:52:12.297131+00:00
-- url     : https://prove2.me/submissions/cdf23894-da5e-4245-98c1-314f4092b81d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Theorems.hex_af.hex_04.Thm_GlobalTheory_CompanionTheory_LocDual_Q_mem_smul_top
import Theorems.hex_ec.hex_96.Thm_GlobalTheory_CompanionTheory_LocDual_Q_divisible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution : ∀ (LL O V V' : Type) [Field LL] [CommRing O] [IsDomain O] [Algebra O LL] [IsFractionRing O LL]
    [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    (T : Submodule O V) (T' : Submodule O V') (P : V →ₗ[LL] V' →ₗ[LL] LL) (ϖ : O), ϖ ≠ 0 → ∀ r : ℕ,
    (∀ y, y ∈ T' ↔ ∀ x ∈ T, ∃ a : O, P x y = algebraMap O LL a) →
    (∀ x, x ∈ T ↔ ∀ y ∈ T', ∃ a : O, P x y = algebraMap O LL a) →
    ∃ pm : (↥T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥T)) →ₗ[O]
        (↥T' ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥T')) →ₗ[O] (O ⧸ Ideal.span {ϖ ^ r}),
      (∀ (x : ↥T) (y : ↥T') (a : O), P x y = algebraMap O LL a →
        pm (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Ideal.Quotient.mk _ a) ∧
      (∀ w, (∀ w', pm w w' = 0) → w = 0) ∧ (∀ w', (∀ w, pm w w' = 0) → w' = 0) := by
  intro LL O V V' _ _ _ _ _ _ _ _ _ _ _ _ _ T T' P ϖ hϖ r hy hx
  have inj := IsFractionRing.injective O LL
  have hex : ∀ (x : ↥T) (y : ↥T'), ∃ a : O, P x y = algebraMap O LL a := fun x y => (hy y).1 y.2 x x.2
  choose pa hpa using hex
  have hsm : ∀ (c : O) (v : V), c • v = algebraMap O LL c • v := fun c v => (algebraMap_smul LL c v).symm
  have hsm' : ∀ (c : O) (v : V'), c • v = algebraMap O LL c • v := fun c v => (algebraMap_smul LL c v).symm
  let B : ↥T →ₗ[O] ↥T' →ₗ[O] O := LinearMap.mk₂ O pa
    (fun x x' y => inj (by simp only [map_add, ← hpa, Submodule.coe_add, LinearMap.add_apply]))
    (fun c x y => inj (by
      simp only [map_mul, ← hpa, Submodule.coe_smul, smul_eq_mul, hsm, map_smul, LinearMap.smul_apply]))
    (fun x y y' => inj (by simp only [map_add, ← hpa, Submodule.coe_add]))
    (fun c x y => inj (by
      simp only [map_mul, ← hpa, Submodule.coe_smul, smul_eq_mul, hsm', map_smul]))
  have hB : ∀ x y, B x y = pa x y := fun _ _ => rfl
  let C : ↥T →ₗ[O] ↥T' →ₗ[O] (O ⧸ Ideal.span {ϖ ^ r}) := B.compr₂ (Submodule.mkQ (Ideal.span {ϖ ^ r}))
  have hC : ∀ x y, C x y = Ideal.Quotient.mk _ (pa x y) := fun _ _ => rfl
  have hk1 : (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥T) ≤ LinearMap.ker C := by
    intro x hxm
    obtain ⟨t, rfl⟩ := (mem_smul_top _ _).1 hxm
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    have h1 : C (ϖ ^ r • t) y = Ideal.Quotient.mk _ (ϖ ^ r * pa t y) := by
      rw [hC, ← hB, map_smul, LinearMap.smul_apply, hB, smul_eq_mul]
    rw [h1, LinearMap.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let D := Submodule.liftQ _ C hk1
  have hk2 : (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥T') ≤ LinearMap.ker D.flip := by
    intro y hym
    obtain ⟨t, rfl⟩ := (mem_smul_top _ _).1 hym
    rw [LinearMap.mem_ker]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have h1 : C x (ϖ ^ r • t) = Ideal.Quotient.mk _ (ϖ ^ r * pa x t) := by
      rw [hC, ← hB, map_smul, hB, smul_eq_mul]
    change C x (ϖ ^ r • t) = 0
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let F := Submodule.liftQ _ D.flip hk2
  have hF : ∀ (x : ↥T) (y : ↥T'), F.flip (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Ideal.Quotient.mk _ (pa x y) := fun _ _ => rfl
  have hy' : ∀ y, y ∈ T' ↔ ∀ x ∈ T, ∃ b : O, P.flip y x = algebraMap O LL b := fun y => by
    simpa using hy y
  have hx' : ∀ x, x ∈ T ↔ ∀ y ∈ T', ∃ b : O, P.flip.flip x y = algebraMap O LL b := fun x => by
    simpa using hx x
  refine ⟨F.flip, ?_, ?_, ?_⟩
  · intro x y a ha
    rw [hF]
    congr 1
    apply inj
    rw [← hpa, ha]
  · intro w hw
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨t, ht⟩ := divisible T T' P (ϖ ^ r) (pow_ne_zero _ hϖ) hx x (fun y hym => by
      have h1 := hw (Submodule.Quotient.mk ⟨y, hym⟩)
      rw [hF] at h1
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      exact ⟨b, by rw [← hb]; exact hpa x ⟨y, hym⟩⟩)
    rw [Submodule.Quotient.mk_eq_zero, mem_smul_top]
    exact ⟨t, Subtype.ext ht⟩
  · intro w hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨t, ht⟩ := divisible T' T P.flip (ϖ ^ r) (pow_ne_zero _ hϖ) hy' y (fun x hxm => by
      have h1 := hw (Submodule.Quotient.mk ⟨x, hxm⟩)
      rw [hF] at h1
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      exact ⟨b, by rw [← hb]; exact hpa ⟨x, hxm⟩ y⟩)
    rw [Submodule.Quotient.mk_eq_zero, mem_smul_top]
    exact ⟨t, Subtype.ext ht⟩
end GlobalTheory.CompanionTheory.LocDual.Q
