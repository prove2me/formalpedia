-- Prove2me | solution 1 for GlobalTheory.PrimeToInertia.vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:54.789851+00:00
-- url     : https://prove2.me/submissions/f5a9d7da-cd84-4ab3-b244-84580e1333a0

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_e6.hex_e6.Thm_GlobalTheory_PrimeToInertia_isClosed_primeTo
import Theorems.hex_58.hex_64.Thm_GlobalTheory_PrimeToInertia_normal_primeTo
import Theorems.hex_4e.hex_1f.Thm_GlobalTheory_PrimeToInertia_exists_coprime_pow_mem
import Theorems.hex_ff.hex_dd.Thm_GlobalTheory_PrimeToInertia_exists_limit
import Theorems.hex_a6.hex_09.Thm_GlobalTheory_PrimeToInertia_isUnit_det_pow_sub_one
import Theorems.hex_cc.hex_78.Thm_GlobalTheory_PrimeToInertia_exists_pow_kill
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_PrimeToInertia_map_mem_pow
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_PrimeToInertia_contAction_repOn
import Theorems.hex_b8.hex_83.Thm_GlobalTheory_PrimeToInertia_eq_zero_of_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_7c.Thm_GlobalTheory_T_continuousCohomology_vanishes_of_primeToL_normal_no_invariants
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
open IsLocalRing
namespace GlobalTheory.PrimeToInertia
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} (hA : IsPlaceOver A v)
    {l : ℕ} (hl : l.Prime) (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal)
    {O Λ B : Type} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
    [IsLocalHom (algebraMap O Λ)] [AddCommGroup B] [Module Λ B] {r : ℕ}
    [TopologicalSpace O] [IsTopologicalRing O] [TopologicalSpace B] [DiscreteTopology B]
    (hO : IsAdic (maximalIdeal O)) (hlO : (l : O) ∈ maximalIdeal O)
    (ρ : G E Ω →* GL (Fin r) O) (hρ : Continuous fun g => ((ρ g : GL (Fin r) O) : Matrix (Fin r) (Fin r) O))
    (κ : G E Ω →* Λˣ) (hκ : IsOpen (κ.ker : Set (G E Ω))) (hκl : ∀ g, ∃ n, κ g ^ (l ^ n) = 1)
    (hB : ∀ b : B, ∃ n, ∀ x ∈ maximalIdeal Λ ^ n, x • b = 0)
    {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A)
    (hu : IsUnit (((ρ σ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) - 1).det) :
    H0 ((repOn ρ κ B).comp (Dec (F := E) A).subtype) = ⊥ ∧
      Subsingleton (H1 ((repOn ρ κ B).comp (Dec (F := E) A).subtype)) ∧
      Subsingleton (H2 ((repOn ρ κ B).comp (Dec (F := E) A).subtype)) := by
  have : IsGalois E Ω := {}
  have : CompactSpace (Dec (F := E) A) := isCompact_iff_compactSpace.1 (isClosed_Dec A).isCompact
  refine GlobalTheory.T.continuousCohomology_vanishes_of_primeToL_normal_no_invariants (Dec (F := E) A) Λ (Fin r → B) _ l ((primeTo E A l).subgroupOf (Dec (F := E) A)) hl
    (normal_primeTo A l) ((isClosed_primeTo A l).preimage continuous_subtype_val)
    (fun U _ ho j hj => exists_coprime_pow_mem hA hl hv U ho j hj) ?_ ?_ ?_
  · exact (contAction_repOn hO ρ hρ κ hκ hB).comp
      (f := fun p : Dec (F := E) A × (Fin r → B) => ((p.1 : G E Ω), p.2)) (by fun_prop)
  · intro m
    obtain ⟨n, hn⟩ := exists_pow_kill hB m
    refine ⟨n, funext fun a => ?_⟩
    have := hn _ (map_mem_pow (Λ := Λ) (Ideal.pow_mem_pow hlO n)) a
    rw [map_pow, map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
    exact this
  · intro m hm
    obtain ⟨j, hj, hC⟩ := exists_limit A hl hσ
    have h1 : κ j = 1 := by
      refine hC _ (κ.ker.isClosed_of_isOpen hκ) ?_
      obtain ⟨a, ha⟩ := hκl σ
      filter_upwards [Filter.eventually_ge_atTop a] with n hn
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
      change κ _ = 1
      rw [map_pow, pow_add, pow_mul, ha, one_pow]
    have hopen : IsOpen ((maximalIdeal O : Ideal O) : Set O) := by
      simpa using (isAdic_iff.1 hO).1 1
    have h2 : j ∈ (fun g => (((ρ g : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) - 1).det) ⁻¹'
        ((maximalIdeal O : Ideal O) : Set O)ᶜ := by
      refine hC _ (hopen.isClosed_compl.preimage (hρ.sub continuous_const).matrix_det)
        (Filter.Eventually.of_forall fun n => ?_)
      have := isUnit_det_pow_sub_one hl hlO _ hu n
      rw [← notMem_maximalIdeal] at this
      simpa using this
    exact eq_zero_of_fixed ρ κ h1 (notMem_maximalIdeal.1 h2) m (hm ⟨j, Ine_le_Dec A hj.1⟩ hj)
end GlobalTheory.PrimeToInertia
