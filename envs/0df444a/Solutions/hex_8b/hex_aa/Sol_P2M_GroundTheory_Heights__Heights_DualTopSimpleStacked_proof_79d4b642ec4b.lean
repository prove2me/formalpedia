-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualTopSimpleStacked_proof_79d4b642ec4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:09:57.710385+00:00
-- url     : https://prove2.me/submissions/1e809cf4-7aaa-48e2-8a40-b32355c3be19

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_8a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_linForm_stackedDiag_4d9d249cf914
import Theorems.hex_39.hex_92.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc
import Theorems.hex_f8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_isMultiHomog_X_int_8e863592d3d5
import Theorems.hex_ce.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_isMultiHomog_C_mul_4b872b3818b8
import Theorems.hex_85.hex_66.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_step_b36ee63d0547
import Theorems.hex_ed.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_mix_mem_20381f338919
import Theorems.hex_e1.hex_88.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_telescope_0be9cda5cae1
import Theorems.hex_8f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_geomDeg_proj_eq_one_ccce28bc991e
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_66.hex_91.Thm_P2M_GroundTheory_Heights__Heights_DualArithVar_proof_4a52428ded73
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_ed.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_DualLineSemipositive_proof_e177cbc37e01
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_6b.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_GrassArithVar_proof_8ad13730cde1
import Theorems.hex_73.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfModel_proof_a3d5592fe336
import Theorems.hex_04.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsomInvariance_proof_abfd41f7b4c0
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_f1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionCycle_proof_66fb8ab5357f
import Theorems.hex_1f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFifth_proof_593927831470
import Theorems.hex_fb.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_proof_f9409fa74240
import Theorems.hex_1d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionSecond_proof_8115ad68639e
import Theorems.hex_b0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_proof_64ddc3fb2a9b
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_49.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_InductiveIntersectionFormula_proof_1eabbcf8aa5d
import Theorems.hex_38.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_isSmoothHerm_6e095cc736f9
import Theorems.hex_92.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_proof_f5a8d74a2887
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_f8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatR_proof_123a7cd2d031
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_4c.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_proof_69885316002f
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_5d.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumRatSection_proof_1f2dabfb1efd
import Theorems.hex_be.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Numbers_proof_2e980415e0ce
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabDivCycle_proof_3cb2a32c78c1
import Theorems.hex_89.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomogIdeal_proof_6afd59a7e16a
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomog_proof_8751c6dffe37
import Theorems.hex_30.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Targets_existsUniqueAll_03bcd7f93b08
import Theorems.hex_99.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Targets_genFibreExists_e637f7e552f2
import Theorems.hex_af.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inl
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open TopDualSimpleStacked IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights
namespace DualTopSimpleStacked
theorem _root_.solution (hAI3 : Inter.PushforwardArithIntersection.Statement) (hGr : GraphStatement)
    (hImg : DualStackedGraphImage.Statement) (hHor : DualStackedGraphHorizontal.Statement)
    (hFib : DualStackedGraphFibre.Statement) (hGF : GrassFibreDegree.Statement) :
    DualTopSimpleStacked.Statement := by
  intro K _ _ i F F' T _ _ b hb b' hb' a II hi hII hlt hcov hab
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hP' : IsArithVar (dualIdeal b') (n + 1) :=
    DualArithVar.proof (CoordConeArithVar.proof IntDomainDim.proof) K (n + 1) F' T b' hi
  have hP : IsArithVar (dualIdeal b) (n + 1) :=
    DualArithVar.proof (CoordConeArithVar.proof IntDomainDim.proof) K (n + 1) F T b hi
  have hprime : (dualIdeal b').IsPrime := hP'.2.1.1
  have ha : ∀ t, a t ≠ 0 := by
    intro t h0
    apply b.ne_zero t
    apply Subtype.ext
    rw [hab t, h0, zero_smul]
    rfl
  obtain ⟨t₀, ht₀⟩ := hP'.2.1.2.2 ()
  have hlin : (C (a t₀) * X ⟨(), t₀⟩ : MRing (dualBlocks T)) ∉ dualIdeal b' :=
    C_mul_X_not_mem hprime hP'.2.2.1 (ha t₀) ht₀
  have hv1 : IsBlockMap Sum.inl (inlV (ι := dualBlocks T) (ι₂ := dualBlocks T)) := isBlockMap_inl
  have hv2 : IsBlockMap Sum.inr (inrV (ι := dualBlocks T) (ι₂ := dualBlocks T)) := isBlockMap_inr
  have hsm' := (DualLineSemipositive.proof K (n + 1) F'.withStdMetric T b' hb').1
  have hsm := (DualLineSemipositive.proof K (n + 1) F.withStdMetric T b hb).1
  have hMs := Inter.IsPullHerm.isSmoothHerm hv1 (isPullHerm_pullHerm hv1 (dualLine F'.withStdMetric b' hb')) hsm'
  have hNs := Inter.IsPullHerm.isSmoothHerm hv2 (isPullHerm_pullHerm hv2 (dualLine F.withStdMetric b hb)) hsm

  have hform : ∀ q : Σ _ : Unit, T,
      IsMultiHomog (linForm (stackedDiag a) q) ((fun _ _ => 1 : Unit → Unit → ℕ) q.1) := by
    rintro ⟨u, t⟩
    cases u
    rw [linForm_stackedDiag]
    have h := isMultiHomog_C_mul (isMultiHomog_X_int (ι := dualBlocks T) () t) (a t)
    have he : (Pi.single () 1 : Unit → ℕ) = fun _ => 1 := by
      funext u
      cases u
      simp
    rwa [he] at h
  obtain ⟨hΓ, himg, hdeg⟩ := hGr Unit (dualBlocks T) Unit (dualBlocks T) (dualIdeal b') (n + 1)
    (linForm (stackedDiag a)) (fun _ _ => 1) hP' hform
    (fun _ => ⟨t₀, by rw [linForm_stackedDiag]; exact hlin⟩)
  obtain ⟨G'⟩ := Targets.genFibreExists Unit (dualBlocks T) (Unit ⊕ Unit) (stackedBlocks T) Sum.inl inlV _
    (n + 1) isBlockMap_inl hΓ
  obtain ⟨J', hJ', -⟩ := Targets.existsUniqueAll G'.Φ _ (fibreIdx (stackedBlocks T) (Sum.inl : Unit → Unit ⊕ Unit))
  have e1 := hAI3 II hII Unit (dualBlocks T) (Unit ⊕ Unit) (stackedBlocks T) Sum.inl inlV _ (n + 1) G' J'
    (fun _ => dualLine F'.withStdMetric b' hb') (fun _ => pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
    hv1 hΓ (by rw [himg]; exact hP') hJ' (fun _ => hsm') (fun _ => isPullHerm_pullHerm _ _)
  rw [hdeg G' J' hJ', himg] at e1

  obtain ⟨himg2, hdeg2⟩ := hImg K (n + 1) F F' T b b' a hi hab
  obtain ⟨G⟩ := Targets.genFibreExists Unit (dualBlocks T) (Unit ⊕ Unit) (stackedBlocks T) Sum.inr inrV _
    (n + 1) isBlockMap_inr hΓ
  obtain ⟨J, hJ, -⟩ := Targets.existsUniqueAll G.Φ _ (fibreIdx (stackedBlocks T) (Sum.inr : Unit → Unit ⊕ Unit))
  have e2 := hAI3 II hII Unit (dualBlocks T) (Unit ⊕ Unit) (stackedBlocks T) Sum.inr inrV _ (n + 1) G J
    (fun _ => dualLine F.withStdMetric b hb) (fun _ => pullHerm hv2 (dualLine F.withStdMetric b hb))
    hv2 hΓ (by rw [stackedGraph] at himg2; rw [himg2]; exact hP) hJ (fun _ => hsm) (fun _ => isPullHerm_pullHerm _ _)
  rw [stackedGraph] at hdeg2 himg2
  rw [hdeg2 G J hJ, himg2] at e2

  have htel := telescope (hII (Unit ⊕ Unit) (stackedBlocks T)) hΓ hMs hNs
  have hstep : ∀ k : Fin (n + 1),
      II (Unit ⊕ Unit) (stackedBlocks T) (graphIdeal (dualIdeal b') (linForm (stackedDiag a))) (n + 1)
          (Fin.snoc (rest (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
            (pullHerm hv2 (dualLine F.withStdMetric b hb)) k) (pullHerm hv2 (dualLine F.withStdMetric b hb))) -
        II (Unit ⊕ Unit) (stackedBlocks T) (graphIdeal (dualIdeal b') (linForm (stackedDiag a))) (n + 1)
          (Fin.snoc (rest (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
            (pullHerm hv2 (dualLine F.withStdMetric b hb)) k) (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))) =
        if k = Fin.last n then -∑ s, Real.log |(a s : ℝ)| else 0 := by
    intro k
    have hL : ∀ m, (rest (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
        (pullHerm hv2 (dualLine F.withStdMetric b hb)) k m).a = degFirst ∨
        (rest (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
          (pullHerm hv2 (dualLine F.withStdMetric b hb)) k m).a = degSecond := by
      intro m
      rcases mix_mem (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
        (pullHerm hv2 (dualLine F.withStdMetric b hb)) n k
          (Equiv.swap k (Fin.last n) (Fin.castSucc m)) with h | h
      · left; simp only [rest, h]; rfl
      · right; simp only [rest, h]; rfl
    have hLs : ∀ m, IsSmoothHerm (rest (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
        (pullHerm hv2 (dualLine F.withStdMetric b hb)) k m) := by
      intro m
      rcases mix_mem (pullHerm hv1 (dualLine F'.withStdMetric b' hb'))
        (pullHerm hv2 (dualLine F.withStdMetric b hb)) n k
          (Equiv.swap k (Fin.last n) (Fin.castSucc m)) with h | h
      · simp only [rest, h]; exact hMs
      · simp only [rest, h]; exact hNs
    refine (step hHor hb hb' hi hab ha hII hΓ hprime hlin _ hLs).trans ?_
    obtain ⟨hall, hone⟩ := hFib K (n + 1) F F' T b b' a hi hlt hcov hab t₀ _ hL
    split_ifs with hk
    · apply hall
      intro m
      subst hk
      simp only [rest, Equiv.swap_self, Equiv.refl_apply, mix, Fin.coe_castSucc, Fin.val_last]
      have hm : (m : ℕ) < n := by have := m.isLt; omega
      rw [if_pos hm]
      rfl
    · apply hone
      have hkn : (k : ℕ) < n := Fin.val_lt_last hk
      refine ⟨⟨k, hkn⟩, ?_⟩
      have hcs : Fin.castSucc (⟨k, hkn⟩ : Fin n) = k := Fin.ext rfl
      simp only [rest, hcs, Equiv.swap_apply_left, mix, Fin.val_last, lt_irrefl, if_false]
      have : ¬ (n < (k : ℕ)) := by omega
      rw [if_neg this]
      rfl
  rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_ite_eq' Finset.univ (Fin.last n),
    if_pos (Finset.mem_univ _)] at htel
  have hg : geomDeg (grassIdeal 1 1 (n + 1 - 1)) (fsMulti (plBlocks 1 1 (n + 1 - 1))) (1 * 1 * (n + 1 - 1)) = 1 := by
    have h := geomDeg_proj_eq_one hGF hII (n + 1 - 1)
    rwa [show 1 * 1 * (n + 1 - 1) = n + 1 - 1 by ring]
  rw [hg, mul_one]
  push_cast at e1 e2
  linarith
end DualTopSimpleStacked
end GroundTheory.Heights₂.Heights
