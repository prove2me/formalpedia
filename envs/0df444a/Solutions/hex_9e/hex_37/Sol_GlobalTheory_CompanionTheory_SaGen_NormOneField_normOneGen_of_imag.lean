-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NormOneField.normOneGen_of_imag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:58:59.544977+00:00
-- url     : https://prove2.me/submissions/ebfd93fc-3b0f-47a3-866e-863d0e95d823

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneField
open Polynomial
namespace GlobalTheory.CompanionTheory.SaGen.NormOneField
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) (c : R →+* R) (θ : R) (hθ : θ ≠ 0) (hc : c θ = -θ) :
    NormOneGen c := by
  have hU : ∀ a : R, a ≠ 0 → IsUnit a := fun a ha => by
    obtain ⟨b, hb⟩ := hinv a ha
    exact isUnit_iff_exists_inv.2 ⟨b, hb⟩
  intro α p hα _
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, by simp, by simpa using hα, ?_⟩
    simpa using (hU 2 two_ne_zero).mul hα
  have hne : ∀ n : ℕ, (n : R) - θ ≠ 0 := by
    intro n h
    have e : θ = n := (sub_eq_zero.1 h).symm
    have h1 : c θ = θ := by
      rw [e, map_natCast]
    have h2 : (2 : R) * θ = 0 := by linear_combination hc - h1
    exact hθ ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  choose i hi using fun n : ℕ => hinv _ (hne n)
  set m : ℕ → R := fun n => ((n : R) + θ) * i n with hm
  have hnorm : ∀ n, m n * c (m n) = 1 := by
    intro n
    have h1 : c (((n : R) - θ) * i n) = 1 := by rw [hi, map_one]
    rw [map_mul, map_sub, map_natCast, hc] at h1
    simp only [hm, map_mul, map_add, map_natCast, hc]
    linear_combination (((n : R) - -θ) * c (i n)) * hi n + h1
  have hminj : Function.Injective m := by
    intro a b h
    have h' : ((a : R) + θ) * i a = ((b : R) + θ) * i b := h
    have h1 : ((a : R) + θ) * ((b : R) - θ) = ((b : R) + θ) * ((a : R) - θ) := by
      linear_combination ((a : R) - θ) * ((b : R) - θ) * h' - ((a : R) + θ) * ((b : R) - θ) * hi a +
        ((b : R) + θ) * ((a : R) - θ) * hi b
    have h2 : ((2 : R) * ((b : R) - a)) * θ = 0 := by linear_combination h1
    have h3 : (b : R) - a = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hθ)).resolve_left two_ne_zero
    exact (Nat.cast_injective (R := R) (sub_eq_zero.1 h3)).symm
  set q : R[X] := X ^ 2 - C (2 * α) * X + C (p * c p) with hq
  have hq0 : q ≠ 0 := by
    intro h
    have h2 := congrArg (fun r => r.coeff 2) h
    simp [hq, coeff_X, coeff_C] at h2
  have hY : ({α} ∪ {y | q.IsRoot y} : Set R).Finite :=
    (Set.finite_singleton α).union (Polynomial.finite_setOf_isRoot hq0)
  have hg : Function.Injective (fun n => m n * p) := fun a b h =>
    hminj (mul_right_cancel₀ hp h)
  obtain ⟨n, hn⟩ := (hY.preimage hg.injOn).exists_notMem
  refine ⟨m n, hnorm n, hU _ fun h => hn (Or.inl (sub_eq_zero.1 h).symm), hU _ fun h => hn (Or.inr ?_)⟩
  rw [map_mul] at h
  have h4 := hnorm n
  change q.IsRoot (m n * p)
  simp only [hq, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination (-(m n * p)) * h - (p * c p) * h4
end GlobalTheory.CompanionTheory.SaGen.NormOneField
