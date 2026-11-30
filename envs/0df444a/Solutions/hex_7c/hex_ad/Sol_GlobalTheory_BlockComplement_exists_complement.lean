-- Prove2me | solution 1 for GlobalTheory.BlockComplement.exists_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:57:33.334532+00:00
-- url     : https://prove2.me/submissions/1aeef722-081e-4f3f-8e4e-c0401c4d7cad

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_c9.hex_63.Thm_GlobalTheory_BlockComplement_semisimple_iff
import Theorems.hex_57.hex_9b.Thm_GlobalTheory_BlockComplement_semisimple_of_injective
import Theorems.hex_b1.hex_52.Thm_GlobalTheory_BlockComplement_exists_eigenvectors
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3f.hex_4e.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_charSum
import Theorems.hex_79.hex_49.Thm_GlobalTheory_StableLattice_exists_integral_model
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable {O Γ : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [TopologicalSpace O]
  [IsTopologicalRing O] [Group Γ] [TopologicalSpace Γ]
namespace GlobalTheory.BlockComplement
theorem _root_.solution {L : Type} [Field L] [CharZero L] (φ : FractionRing O →+* L) {n a t : ℕ}
    (hn : n = a + t) (r : Γ →* GL (Fin n) O) (χ : ℕ → (Γ →* Oˣ)) (hc : LatticeContinuous r)
    (hs : IsSSRep (mapRep (algebraMap O (FractionRing O)) r)) {T : Γ → L} (hT : IsChar T)
    (h : ∀ g, φ (algebraMap O _ ((r g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O).trace) =
      T g + ∑ c : Fin t, φ (algebraMap O _ ((χ (c.1 + 1) g : Oˣ) : O))) :
    ∃ ρ : Γ →* GL (Fin a) O, IsoBlock r ρ χ t ∧ BlockSemisimple ρ χ t ∧ LatticeContinuous ρ := by
  have hs' : (fracRep r).IsSemisimpleRepresentation := (semisimple_iff _).2 hs
  obtain ⟨v, hv, he⟩ := exists_eigenvectors φ hT t
    (fun c => (Units.map (algebraMap O (FractionRing O)).toMonoidHom).comp (χ (c.1 + 1))) _ (fracRep r) hs'
    fun g => by
      refine Eq.trans ?_ (h g)
      congr 1
      rw [AddMonoidHom.map_trace]
      exact Matrix.trace_toLin'_eq _
  let j := Fintype.linearCombination (FractionRing O) v
  have hj : Function.Injective j := hv.fintypeLinearCombination_injective
  have hje : ∀ g y, fracRep r g (j y) = j (charSum χ t g y) := by
    intro g y
    simp only [j, Fintype.linearCombination_apply, map_sum, map_smul, he, smul_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    rfl
  obtain ⟨W, hW, hcW⟩ := (semisimple_iff _).1 hs' (LinearMap.range j) (by
    rintro g _ ⟨y, rfl⟩
    exact ⟨_, (hje g y).symm⟩)
  have hrk : Module.finrank (FractionRing O) W = a := by
    have := Submodule.finrank_add_eq_of_isCompl hcW
    rw [LinearMap.finrank_range_of_inj hj] at this
    simp only [Module.finrank_fin_fun] at this
    omega
  obtain ⟨ρ, k, hρ, hk, hkW, hke⟩ := GlobalTheory.StableLattice.exists_integral_model O Γ n a r hc W hW hrk
  have hb : Function.Bijective (k.coprod j) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ (hkW ▸ hcW.disjoint.symm),
        LinearMap.ker_eq_bot.2 hk, LinearMap.ker_eq_bot.2 hj, Submodule.prod_bot]
    · rw [← LinearMap.range_eq_top, LinearMap.range_coprod, hkW, hcW.symm.sup_eq_top]
  have hee : ∀ g x, k.coprod j (blockRep ρ χ t g x) = fracRep r g (k.coprod j x) := by
    intro g x
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply, map_add, hke, hje]
    rfl
  refine ⟨ρ, ⟨(LinearEquiv.ofBijective _ hb).symm, fun g x => ?_⟩,
    semisimple_of_injective hs' _ hb.1 hee, hρ⟩
  obtain ⟨y, rfl⟩ := hb.2 x
  rw [← hee]
  exact ((LinearEquiv.ofBijective _ hb).symm_apply_apply _).trans
    (congrArg _ ((LinearEquiv.ofBijective _ hb).symm_apply_apply _).symm)
end GlobalTheory.BlockComplement
