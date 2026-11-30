-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveSymm.hasDerivAt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:11:15.963291+00:00
-- url     : https://prove2.me/submissions/4814c54d-8f07-481a-9da0-fe780a8bf951

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
import Theorems.hex_13.hex_ff.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_val_mem_GLs
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_continuous_val
import Theorems.hex_a8.hex_88.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_integrable_of_vanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveSymm
theorem _root_.solution (hL : LgFacts) (c c' : ℝ → Mat n → ℂ)
    (hc : ContinuousOn (Function.uncurry c) (Set.univ ×ˢ GLs n))
    (hc' : ContinuousOn (Function.uncurry c') (Set.univ ×ˢ GLs n))
    (hd : ∀ r, ∀ y ∈ GLs n, HasDerivAt (fun r => c r y) (c' r y) r)
    (hs : ∀ B : ℝ, ∃ R : ℝ, ∀ r, |r| ≤ B → ∀ y ∈ GLs n, R < lg y → c r y = 0 ∧ c' r y = 0) (r : ℝ) :
    HasDerivAt (fun r => ∫ y : G n, c r y.val ∂μ) (∫ y : G n, c' r y.val ∂μ) r := by
  obtain ⟨R, hR⟩ := hs (|r| + 1)
  have hK : IsCompact {y : G n | lg y.val ≤ R} := ((hL n).2.2.2.2.1 R)
  have cont2 : ∀ {f : ℝ → Mat n → ℂ}, ContinuousOn (Function.uncurry f) (Set.univ ×ˢ GLs n) →
      Continuous (fun p : ℝ × G n => f p.1 p.2.val) := by
    intro f hf
    exact hf.comp_continuous (continuous_fst.prodMk (continuous_val.comp continuous_snd))
      fun p => ⟨Set.mem_univ _, val_mem_GLs p.2⟩
  have contc := cont2 hc
  have contc' := cont2 hc'
  have cont1 : ∀ {f : ℝ → Mat n → ℂ}, Continuous (fun p : ℝ × G n => f p.1 p.2.val) → ∀ x,
      Continuous (fun y : G n => f x y.val) := by
    intro f hf x
    exact hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := r - 1) (b := r + 1)).prod hK).exists_bound_of_continuousOn
    contc'.continuousOn
  have hball : ∀ x ∈ Metric.ball r 1, |x| ≤ |r| + 1 ∧ x ∈ Set.Icc (r - 1) (r + 1) := by
    intro x hx
    have hx' : |x - r| < 1 := by simpa [Real.dist_eq] using hx
    have := abs_lt.mp hx'
    refine ⟨?_, by constructor <;> linarith [this.1, this.2]⟩
    calc |x| = |(x - r) + r| := by ring_nf
      _ ≤ |x - r| + |r| := abs_add_le _ _
      _ ≤ |r| + 1 := by linarith
  have hfar : ∀ y : G n, R < lg y.val → ∀ x, |x| ≤ |r| + 1 → c x y.val = 0 ∧ c' x y.val = 0 :=
    fun y hy x hx => hR x hx _ (val_mem_GLs y) hy
  have hr0 : |r| ≤ |r| + 1 := by linarith
  have hbound : Integrable ({y : G n | lg y.val ≤ R}.indicator fun _ => C) μ := by
    refine IntegrableOn.integrable_indicator ?_ hK.measurableSet
    exact integrableOn_const hK.measure_lt_top.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun r (y : G n) => c r y.val)
    (F' := fun r (y : G n) => c' r y.val) (s := Metric.ball r 1) (bound := {y : G n | lg y.val ≤ R}.indicator fun _ => C)
    (Metric.ball_mem_nhds r one_pos)
    (Filter.Eventually.of_forall fun x => (cont1 contc x).aestronglyMeasurable)
    (integrable_of_vanish μ hL _ (cont1 contc r) R fun y hy => (hfar y hy r hr0).1)
    (cont1 contc' r).aestronglyMeasurable ?_ hbound ?_).2
  · refine Filter.Eventually.of_forall fun y x hx => ?_
    by_cases hy : lg y.val ≤ R
    · rw [Set.indicator_of_mem (by exact hy)]
      exact hC (x, y) ⟨(hball x hx).2, hy⟩
    · rw [Set.indicator_of_notMem (by exact hy), (hfar y (not_le.mp hy) x (hball x hx).1).2]
      simp
  · exact Filter.Eventually.of_forall fun y x _ => hd x _ (val_mem_GLs y)
end GlobalTheory.CompanionTheory.WaveMult.WaveSymm
