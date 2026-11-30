-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.exists_comp_kog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:19:32.370712+00:00
-- url     : https://prove2.me/submissions/d7fb4d82-f007-49c3-896f-d90874923d24

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_22.hex_63.Thm_GlobalTheory_SelmerFlat_nonempty_comp
import Theorems.hex_1b.hex_4b.Thm_GlobalTheory_SelmerFlat_kog_tors
import Theorems.hex_2e.hex_ec.Thm_GlobalTheory_SelmerFlat_pushKO_mk
import Theorems.hex_e4.hex_46.Thm_GlobalTheory_SelmerFlat_exists_denom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
variable [IsDiscreteValuationRing O] [IsDiscreteValuationRing O'] [Algebra O O']
  [IsLocalHom (algebraMap O O')] (hg : Function.Injective (algebraMap O O'))
namespace GlobalTheory.SelmerFlat
theorem _root_.solution {ι : Type} {b : ι → O'} (hb : Gen O b) (hb' : Ind O b) (k : ℕ) :
    ∃ S : Comp O b (KOG O k) (KOG O' k), S.inc = (pushKO (algebraMap O O') hg k).toAddMonoidHom := by
  classical
  refine nonempty_comp _ (fun o x => map_smulₛₗ (pushKO (algebraMap O O') hg k) o x) kog_tors
    {x | ∃ j y, x = Submodule.Quotient.mk (Pi.single j y)} ?_ ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← Finset.univ_sum_single v, map_sum]
    exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨j, _, rfl⟩
  · rintro _ ⟨j, y, rfl⟩
    obtain ⟨d, hd, c, hc⟩ := exists_denom (O := O) y
    obtain ⟨s, r, c', rfl⟩ := hb d hd c
    refine ⟨s, fun a => Submodule.Quotient.mk
      (Pi.single j (algebraMap O (FractionRing O) (r a) / algebraMap O (FractionRing O) d)), ?_⟩
    simp only [LinearMap.toAddMonoidHom_coe, pushKO_mk, ← Submodule.Quotient.mk_smul]
    simp only [← Submodule.mkQ_apply, ← map_sum]
    refine (Submodule.Quotient.eq _).2 ⟨Pi.single j c', funext fun i => ?_⟩
    have h0 : algebraMap O' (FractionRing O') (algebraMap O O' d) ≠ 0 := by
      simpa [map_eq_zero_iff _ hg] using hd
    by_cases h : i = j
    · subst h
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.single_eq_same, Algebra.linearMap_apply,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_div₀, fracMap_alg]
      simp only [Algebra.smul_def]
      refine mul_left_cancel₀ h0 ?_
      rw [mul_sub, hc, map_add, map_mul, map_sum, Finset.mul_sum, eq_sub_iff_add_eq, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]
      field_simp
    · simp [h]
  · intro s m hm a ha
    obtain ⟨d, hd, hdm⟩ := tors_of_finite (O := O) kog_tors (Set.finite_range fun a : s => m a)
    choose v hv using fun a => Submodule.Quotient.mk_surjective _ (m a)
    have : ∀ a ∈ s, ∃ r : Fin k → O, ∀ j, algebraMap O (FractionRing O) (r j) =
        algebraMap O (FractionRing O) d * v a j := fun a ha => by
      have h := hdm ⟨a, ha⟩
      simp only [← hv, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r, fun j => (congrFun hr j).trans (Algebra.smul_def d (v a j))⟩
    choose! r hr using this
    simp only [← hv, LinearMap.toAddMonoidHom_coe, pushKO_mk, ← Submodule.Quotient.mk_smul] at hm
    simp only [← Submodule.mkQ_apply, ← map_sum] at hm
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 hm
    have h1 : ∀ j, d ∣ r a j := fun j => by
      refine hb' d hd s (fun a => r a j) ⟨u j, IsFractionRing.injective O' (FractionRing O') ?_⟩ a ha
      have h2 := congrFun hu j
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
        Finset.sum_apply, Pi.smul_apply] at h2
      simp only [Algebra.smul_def] at h2
      rw [map_mul, h2, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_mul, ← fracMap_alg _ hg, hr a ha, map_mul, fracMap_alg]
      ring
    choose w hw using h1
    rw [← hv, Submodule.Quotient.mk_eq_zero]
    refine ⟨w, funext fun j => ?_⟩
    have h0 : algebraMap O (FractionRing O) d ≠ 0 := by simpa using hd
    refine mul_left_cancel₀ h0 ?_
    rw [← hr a ha, hw, map_mul]
    rfl
end GlobalTheory.SelmerFlat
