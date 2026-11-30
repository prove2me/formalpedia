-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_range_rl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:45.898384+00:00
-- url     : https://prove2.me/submissions/56cccaf4-ae09-4e7c-8cde-0f8436a38011

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_a7.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_natCast_mem_Ml
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution (y : K) :
    y ∈ (algebraMap (Rl l K) K).range ↔ ∃ s : ℕ, ¬ l ∣ s ∧ (s : K) * y ∈ (algebraMap (𝓞 K) K).range := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a, ⟨m, hm⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Ml l K) r
    obtain ⟨z, hz, rfl⟩ := (mem_Ml_iff _).1 hm
    have key : (z : K) * algebraMap (Rl l K) K (IsLocalization.mk' (Rl l K) a ⟨_, hm⟩) = algebraMap (𝓞 K) K a := by
      have h1 := IsLocalization.mk'_spec (Rl l K) a ⟨_, hm⟩
      have h2 := congrArg (algebraMap (Rl l K) K) h1
      rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) (Rl l K) K a,
        ← IsScalarTower.algebraMap_apply (𝓞 K) (Rl l K) K] at h2
      have h5 : algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) z) = (z : K) := by simp
      rw [← h2, mul_comm]
      congr 1
    refine ⟨z.natAbs, fun h => hz (Int.natCast_dvd.2 h), ?_⟩
    rcases Int.natAbs_eq z with h | h
    · have e : ((z.natAbs : ℕ) : K) = (z : K) := by
        have e' : ((z.natAbs : ℕ) : ℤ) = z := by omega
        rw [← Int.cast_natCast, e']
      rw [e, key]
      exact ⟨a, rfl⟩
    · have e : ((z.natAbs : ℕ) : K) = -(z : K) := by
        have e' : ((z.natAbs : ℕ) : ℤ) = -z := by omega
        rw [← Int.cast_natCast, e', Int.cast_neg]
      rw [e, neg_mul, key]
      exact ⟨-a, by simp⟩
  · rintro ⟨s, hs, a, ha⟩
    have hs0 : (s : K) ≠ 0 := by
      have : s ≠ 0 := fun h => hs (h ▸ dvd_zero l)
      exact_mod_cast this
    refine ⟨IsLocalization.mk' (Rl l K) a ⟨(s : 𝓞 K), natCast_mem_Ml hs⟩, ?_⟩
    have h1 := IsLocalization.mk'_spec (Rl l K) a ⟨(s : 𝓞 K), natCast_mem_Ml hs⟩
    have h2 := congrArg (algebraMap (Rl l K) K) h1
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ha] at h2
    simp only [map_natCast] at h2
    apply mul_left_cancel₀ hs0
    rw [← h2, mul_comm]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
