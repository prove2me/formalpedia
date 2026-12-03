-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiFix.phi_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:25.638855+00:00
-- url     : https://prove2.me/submissions/7eda0c62-3047-4a84-ba6c-d3ad13c8df46

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_ee.hex_2e.Thm_GlobalTheory_MemLoc_PhiFix_exists_pow_pred_div_factorial
import Theorems.hex_13.hex_7e.Thm_GlobalTheory_MemLoc_PhiFix_pow_eq_mul
import Theorems.hex_56.hex_f8.Thm_CrisZeroDividedPowersLe_Bridge_Acris0_le_of_dividedPowers
import Theorems.hex_2a.hex_88.Thm_GlobalTheory_RingBasics_frob_lift
import Theorems.hex_6e.hex_0a.Thm_GlobalTheory_RingBasics_isUnit_nat
import Theorems.hex_49.hex_04.Thm_GlobalTheory_RingIface_Acris0_le_of_dividedPowers
import Theorems.hex_b9.hex_36.Thm_NatIsUnit_Bridge_RingBasics_isUnit_nat
import Theorems.hex_9a.hex_71.Thm_P2M_ExtensionAlgebra_Bridge_RingBasics_awayMap_algebraMap__a1e7f1bd96bd
import Theorems.hex_6c.hex_bc.Thm_P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_d3.hex_42.Thm_WittFrobeniusLift_Bridge_RingBasics_frob_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.PhiFix
private theorem mem_adjoin_of_mem (l : ℕ) [Fact l.Prime] (s : Per.AinfP l) (hs : s ∈ Per.Acris0 l) :
    s ∈ Algebra.adjoin (Per.Ainf l) {y : Per.AinfP l | ∃ x : Per.Ainf l, Per.θ l x = 0 ∧ ∃ n : ℕ,
      ((n.factorial : ℕ) : Per.AinfP l) * y = algebraMap (Per.Ainf l) (Per.AinfP l) x ^ n} :=
  GlobalTheory.RingIface.Acris0_le_of_dividedPowers l _
    (fun x n y hx hn => Algebra.subset_adjoin (s := {y : Per.AinfP l | ∃ x : Per.Ainf l, Per.θ l x = 0 ∧ ∃ n : ℕ,
      ((n.factorial : ℕ) : Per.AinfP l) * y = algebraMap (Per.Ainf l) (Per.AinfP l) x ^ n}) (a := y) ⟨x, hx, n, hn⟩) hs
variable (l : ℕ) [Fact l.Prime]
end GlobalTheory.MemLoc.PhiFix
namespace GlobalTheory.MemLoc
end GlobalTheory.MemLoc
end

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiFix
theorem _root_.solution (s : Per.AinfP l) (hs : s ∈ Per.Acris0 l) :
    ∃ a : Per.Ainf l, ∃ t ∈ Per.Acris0 l,
      Per.extP (Per.φA l) s = algebraMap (Per.Ainf l) (Per.AinfP l) a + (l : Per.AinfP l) * t := by
  replace hs := mem_adjoin_of_mem l s hs
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, n, hn⟩ := hy
    rcases n with _ | n
    · refine ⟨1, 0, zero_mem _, ?_⟩
      have : y = 1 := by simpa using hn
      simp [this]
    · obtain ⟨z, hz⟩ := GlobalTheory.RingBasics.frob_lift l x
      obtain ⟨t, ht, e⟩ := pow_eq_mul l x hx
      obtain ⟨c, hc⟩ := exists_pow_pred_div_factorial l n
      have hc' := congrArg ((algebraMap (Per.Ainf l) (Per.AinfP l)).comp (Per.zA l)) hc
      rw [map_mul, map_natCast, map_pow, map_natCast] at hc'
      have e1 := congrArg (Per.extP (Per.φA l)) hn
      rw [map_mul, map_natCast, map_pow, GlobalTheory.RingBasics.awayMap_algebraMap₂, hz, map_add, map_pow, e, map_mul, map_natCast,
        ← mul_add, mul_pow, pow_succ (l : Per.AinfP l), ← hc'] at e1
      refine ⟨0, ((algebraMap (Per.Ainf l) (Per.AinfP l)).comp (Per.zA l)) c * (t + algebraMap (Per.Ainf l) (Per.AinfP l) z) ^ (n + 1),
        mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (add_mem ht (Subalgebra.algebraMap_mem _ _)) _), ?_⟩
      apply (GlobalTheory.RingBasics.isUnit_nat l (n + 1).factorial (n + 1).factorial_ne_zero).mul_left_cancel
      rw [e1, map_zero]
      ring
  | algebraMap r => exact ⟨Per.φA l r, 0, zero_mem _, by rw [GlobalTheory.RingBasics.awayMap_algebraMap₂]; simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, t, ht, e⟩ := a
    obtain ⟨b, u, hu, e'⟩ := b
    exact ⟨a + b, t + u, add_mem ht hu, by rw [map_add, map_add, e, e']; ring⟩
  | mul x y _ _ a b =>
    obtain ⟨a, t, ht, e⟩ := a
    obtain ⟨b, u, hu, e'⟩ := b
    refine ⟨a * b, algebraMap _ _ a * u + t * algebraMap _ _ b + l * t * u,
      add_mem (add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hu) (mul_mem ht (Subalgebra.algebraMap_mem _ _)))
        (mul_mem (mul_mem (natCast_mem _ _) ht) hu), ?_⟩
    rw [map_mul, map_mul, e, e']
    ring
end GlobalTheory.MemLoc.PhiFix
