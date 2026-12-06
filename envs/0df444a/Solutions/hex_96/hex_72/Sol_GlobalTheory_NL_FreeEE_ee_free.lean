-- Prove2me | solution 1 for GlobalTheory.NL.FreeEE.ee_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:12.82649+00:00
-- url     : https://prove2.me/submissions/53397f5d-6472-4e5a-a1b0-2e18c0ae1687

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_63.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImage
import Theorems.hex_d7.hex_56.Thm_GlobalTheory_NL_FreeEE_free
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_15.hex_4e.Thm_GlobalTheory_Cyc_phi_free
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FreeEE
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.FreeEE
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ x : W.EE, ∃! c : Fin l → W.EE, x = ∑ j : Fin l, algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE ((1 : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) + (letπ : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))))) ^ (j : ℕ) * W.φE (c j) := by
  intro D HW F l _ K s LL h W
  obtain ⟨hdvr, hcomp, hl0, hlu, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hφ : W.φ₀ = GlobalTheory.Cyc.phi l ↥(OL LL) :=
    (GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h).choose_spec.2.1
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  haveI := W.EE_complete
  have hl0' : ((l : ℕ) : PowerSeries ↥(OL LL)) ≠ 0 := by
    intro h0
    apply hl0
    have := congrArg PowerSeries.constantCoeff h0
    simpa using this
  have hA : ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)),
      (((D.loc l).PD K).p : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) * a = 0 → a = 0 := by
    intro a ha
    funext i
    have := congrFun ha i
    simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply, hp] at this ⊢
    exact (mul_eq_zero.1 this).resolve_left hl0'
  have hQ : letφ W.φ₀ (letπ : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) =
      letπ * fun _ => W.q₀ := by
    funext i
    simp only [letφ, AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, letπ, Pi.mul_apply]
    exact W.φ₀_X
  have key : ∀ (c : Fin l → LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))
      (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))),
      (∑ j : Fin l, ((1 + letπ) ^ (j : ℕ) * letφ W.φ₀ (c j) :
        LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) i =
        ∑ j : Fin l, (1 + PowerSeries.X) ^ (j : ℕ) * GlobalTheory.Cyc.phi l ↥(OL LL) (c j (i - 1)) := by
    intro c i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, letπ, letφ, AlgHom.pi_apply,
      AlgHom.comp_apply, Pi.evalAlgHom_apply, hφ]
  have hb : ∀ y : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), ∃! c : Fin l → LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)),
      y = ∑ j : Fin l, (1 + letπ) ^ (j : ℕ) * letφ W.φ₀ (c j) := by
    intro y
    choose z hz using fun i => (GlobalTheory.Cyc.phi_free l ↥(OL LL) hl0 hlu (y i)).exists
    refine ⟨fun j i => z (i + 1) j, ?_, fun c hc => ?_⟩
    · funext i
      rw [key]
      simp only [sub_add_cancel]
      exact hz i
    · funext j i
      have h2 := congrFun hc (i + 1)
      rw [key] at h2
      have h3 := (GlobalTheory.Cyc.phi_free l ↥(OL LL) hl0 hlu (y (i + 1))).unique
        (y₁ := fun j => c j (i + 1 - 1)) h2 (hz (i + 1))
      simpa using congrFun h3 j
  intro x
  have hfree := free (algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE) W.φE.toRingHom
    (fun j : Fin l => (1 + letπ) ^ (j : ℕ)) ((D.loc l).PD K).p letπ
    (letφ W.φ₀).toRingHom
    W.EE_π (fun a => W.φE_ext a) (fun _ => W.q₀) hQ W.EE_dense W.EE_sat hA hb x
  simp only [map_pow] at hfree
  exact hfree
end GlobalTheory.NL.FreeEE
