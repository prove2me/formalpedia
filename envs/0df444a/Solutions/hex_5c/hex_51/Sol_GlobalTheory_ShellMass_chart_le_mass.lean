-- Prove2me | solution 1 for GlobalTheory.ShellMass.chart_le_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:03.948119+00:00
-- url     : https://prove2.me/submissions/b565bd96-0e51-400d-a120-02595f39c011

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_7d.hex_8c.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg_of_psh
import Theorems.hex_cf.hex_09.Thm_ReciprocityTheory_AnForm_M_mIntLocalize
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X]
namespace GlobalTheory.ShellMass
theorem _root_.solution (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (hp : ∀ i, IsPsh A (Φ i))
    (j : Fin A.n) {S : Set (Fin e → ℂ)} (hS : S ⊆ (A.chart j).target) (hSc : IsCompact S) :
    ∫⁻ y in S, ENNReal.ofReal (locDens A Φ j y) ≤ ENNReal.ofReal (mInt A Φ fun _ => 1) := by
  have hne : Nonempty (ChartPartition A) := existsPartition A
  have hTm := (A.chart j).open_target.measurableSet
  have hI : IsCompact ((A.chart j).symm '' S) :=
    hSc.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hS)
  have hIs : (A.chart j).symm '' S ⊆ (A.chart j).source :=
    Set.image_subset_iff.mpr fun y hy => (A.chart j).map_target (hS hy)
  obtain ⟨hf, hi⟩ := maMeasure_thm A Φ hΦ hp
  set g : X → ℝ := ((A.chart j).symm '' S).indicator fun _ => 1 with hg
  have hgm : Measurable g := measurable_const.indicator hI.measurableSet
  have hgi : Integrable g (maMeasure A Φ) := (integrable_const _).indicator hI.measurableSet
  have hgM := (hi g hgm).1.2 hgi
  have hts : tsupport g ⊆ (A.chart j).source :=
    (closure_minimal Set.support_indicator_subset hI.isClosed).trans hIs
  have h1 : mInt A Φ g ≤ mInt A Φ fun _ => 1 := by
    rw [(hi g hgm).2 hgM, (hi _ measurable_const).2 (mIntegrableCont A Φ hΦ _ continuous_const)]
    exact integral_mono hgi (integrable_const _) fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have h2 : mInt A Φ g = ∫ y in S, locDens A Φ j y := by
    rw [mInt_eq_integralWith A Φ hne, mIntLocalize A hne.some Φ hΦ j g hts hgM,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hS]
    · refine setIntegral_congr_fun hSc.measurableSet fun y hy => ?_
      simp only [hg]
      rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hy), one_mul]
    · rintro y ⟨hy, hyS⟩
      have : (A.chart j).symm y ∉ (A.chart j).symm '' S := by
        rintro ⟨z, hz, h⟩
        exact hyS ((A.chart j).symm.injOn (hS hz) hy h ▸ hz)
      simp only [hg]
      rw [Set.indicator_of_notMem this, zero_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (((locDensCont A Φ hΦ j).mono hS).integrableOn_compact hSc)
    (ae_restrict_of_forall_mem hSc.measurableSet fun y hy => locDens_nonneg_of_psh A Φ hΦ hp j (hS hy))]
  exact ENNReal.ofReal_le_ofReal (h2 ▸ h1)
end GlobalTheory.ShellMass
