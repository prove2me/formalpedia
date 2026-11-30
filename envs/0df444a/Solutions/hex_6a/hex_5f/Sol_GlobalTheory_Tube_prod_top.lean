-- Prove2me | solution 1 for GlobalTheory.Tube.prod_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:12:51.521678+00:00
-- url     : https://prove2.me/submissions/8915234a-99fa-4479-86e4-e8d54c8b9610

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_5b.hex_a9.Thm_GlobalTheory_Tube_kap_mem_iff
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_Tube_ph_kap
import Theorems.hex_1e.hex_50.Thm_GlobalTheory_Tube_top_kap
import Theorems.hex_91.hex_d5.Thm_GlobalTheory_Tube_decomp
import Theorems.hex_74.hex_f0.Thm_GlobalTheory_Tube_meas_ph
import Theorems.hex_5c.hex_80.Thm_GlobalTheory_Tube_meas_top
import Theorems.hex_b5.hex_06.Thm_GlobalTheory_Tube_meas_tube
import Theorems.hex_f4.hex_37.Thm_GlobalTheory_Tube_tube_fin
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_Tube_meas_lmul
import Theorems.hex_06.hex_31.Thm_GlobalTheory_Tube_kap_tube
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_GramExp_isMatGroup_UH
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_MatHaar_haar_unique_locFinite_openPos
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.Tube.blk_cc
attribute [local simp] GlobalTheory.Tube.blk_cl
attribute [local simp] GlobalTheory.Tube.blk_lc
attribute [local simp] GlobalTheory.Tube.blk_ll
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) {μ : Measure (PI.MtM (k + 1))} (hμ : PI.IsHaarOnM (UH (Hd k η)) μ)
    {μ₀ : Measure (PI.MtM k)} (hμ₀ : PI.IsHaarOnM (UH (1 : Matrix (Fin k) (Fin k) ℂ)) μ₀) (h1 : μ₀ Set.univ = 1)
    {t : ℝ} (ht : t ≤ 1) {A : Set (PI.MtM k)} (hA : MeasurableSet A) {B : Set ℂ} (hB : MeasurableSet B) :
    μ ((fun g => Matrix.of.symm (top η (Matrix.of g))) ⁻¹' A ∩ ((fun g => ph (Matrix.of g)) ⁻¹' B ∩ tubeO k η t)) =
      μ₀ A * μ ((fun g => ph (Matrix.of g)) ⁻¹' B ∩ tubeO k η t) := by
  set S := (fun g : PI.MtM (k + 1) => ph (Matrix.of g)) ⁻¹' B ∩ tubeO k η t with hS
  have hSm : MeasurableSet S := (meas_ph hB).inter (meas_tube hη t)
  have hSf : μ S < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) (tube_fin hη hμ ht)
  set ν : Measure (PI.MtM k) := (μ.restrict S).map fun g => Matrix.of.symm (top η (Matrix.of g)) with hν
  have hap : ∀ C, MeasurableSet C → ν C = μ ((fun g => Matrix.of.symm (top η (Matrix.of g))) ⁻¹' C ∩ S) :=
    fun C hC => by rw [hν, Measure.map_apply meas_top hC, Measure.restrict_apply (meas_top hC)]
  have hu : ν Set.univ = μ S := by rw [hap _ MeasurableSet.univ]; simp
  rw [← hap A hA, ← hu]
  by_cases h0 : ν = 0
  · simp [h0]
  have hU := GlobalTheory.GramExp.isMatGroup_UH (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.one_mul _)
  haveI : IsFiniteMeasure ν := ⟨hu ▸ hSf⟩
  have hH : PI.IsHaarOnM (UH (1 : Matrix (Fin k) (Fin k) ℂ)) ν := by
    refine ⟨inferInstance, h0, ?_, fun s hs => ?_⟩
    · have hc : IsClosed {x : PI.MtM k | Matrix.of x ∈ UH (1 : Matrix (Fin k) (Fin k) ℂ)} := hU.1
      refine (hap _ hc.measurableSet.compl).trans ?_
      convert measure_empty (μ := μ)
      refine Set.eq_empty_of_forall_notMem fun g hg => hg.1 ?_
      exact (decomp hη hg.2.2.1 (hg.2.2.2.trans_le ht)).1
    · ext C hC
      rw [Measure.map_apply (meas_lmul s) hC, hap _ (meas_lmul s hC), hap _ hC]
      conv_rhs => rw [← hμ.2.2.2 _ ((kap_mem_iff hη s (u := 1) norm_one).2 hs)]
      rw [Measure.map_apply (meas_lmul _) ((meas_top hC).inter hSm)]
      congr 1
      ext g
      have e1 : top η (Matrix.of (PI.lmulQ (kap s 1) g)) = s * top η (Matrix.of g) := top_kap s norm_one _
      have e2 : ph (Matrix.of (PI.lmulQ (kap s 1) g)) = ph (Matrix.of g) := (ph_kap s norm_one _).trans (one_mul _)
      simp only [hS, Set.mem_inter_iff, Set.mem_preimage, e1, e2, kap_tube hη hs norm_one]
      rfl
  obtain ⟨c, -, -, hc⟩ := (GlobalTheory.MatHaar.haar_unique_locFinite_openPos _ _ μ₀ hU hμ₀).1 ν hH
  rw [hc]
  simp [h1, mul_comm]
end GlobalTheory.Tube
