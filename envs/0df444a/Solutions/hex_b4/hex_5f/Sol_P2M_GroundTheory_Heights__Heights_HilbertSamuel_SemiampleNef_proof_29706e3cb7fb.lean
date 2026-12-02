-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNef_proof_29706e3cb7fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:42:35.530036+00:00
-- url     : https://prove2.me/submissions/bfc402ad-c44b-47fb-bf13-012b1fd1b693

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Theorems.hex_91.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_charOf_prime_07a7935f986f
import Theorems.hex_2d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb
import Theorems.hex_bf.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_nonneg_d31068c40a0e
import Theorems.hex_fe.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_125aa767f25e
import Theorems.hex_13.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39
import Theorems.hex_5a.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_congr_59e7eb5ac7a6
import Theorems.hex_24.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_sup_span_eq_of_sub_mem_415ae5154d45
import Theorems.hex_42.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_geoNum_one_add_08eb8f41daa5
import Theorems.hex_13.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_geoNum_zero_nonneg_27ddcc73c4ff
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_80.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_full_64bc600c0fcb
import Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_proof_b67838553dfb
import Theorems.hex_d8.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_full_60ea41a2fb5f
import Theorems.hex_b1.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_proof_db68670721ab
import Theorems.hex_96.hex_de.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_full_b58578559381
import Theorems.hex_5a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_proof_8be33862c49f
import Theorems.hex_67.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_full_b1b0daa3d3ac
import Theorems.hex_e0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_proof_729208691835
import Theorems.hex_17.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_full_9c04e9e23504
import Theorems.hex_a6.hex_10.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_proof_2714b0b78746
import Theorems.hex_5b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_full_af60cf78564d
import Theorems.hex_31.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_proof_3d1e0087f289
import Theorems.hex_05.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_full_d49fc5331a4e
import Theorems.hex_e1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_proof_450b3575adbd
import Theorems.hex_6c.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_full_40a68d4346d6
import Theorems.hex_09.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_proof_367ed48aece5
import Theorems.hex_10.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_full_81da007b9cba
import Theorems.hex_33.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_proof_6e24825ca27c
import Theorems.hex_50.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_full_b883b41ba00b
import Theorems.hex_c9.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_proof_6fa8d3591794
import Theorems.hex_29.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_full_a0ab0aceb3d1
import Theorems.hex_33.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_proof_7870fd4f335f
import Theorems.hex_22.hex_73.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_full_20d62130b9a3
import Theorems.hex_2a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_proof_ff182e738d32
import Theorems.hex_ad.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_full_761043e8c98b
import Theorems.hex_cc.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_proof_5b1dd4e5fcc4
import Theorems.hex_2d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_full_3c9413446baf
import Theorems.hex_c7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_proof_06b1ae541b9d
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a0.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_isMultiHomog_X_2a0dea5247d9
import Theorems.hex_21.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_GeoNumCut_full_a95c6114503d
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabDivCycle_proof_3cb2a32c78c1
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo SemiampleNefAlt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SemiampleNef
theorem _root_.solution : SemiampleNef.Statement := by
  intro K _ ι _ P a hsa W hW hPW hch hdim
  classical
  have : W.IsPrime := hW.1
  have hp : (charOf W).Prime := charOf_prime hch
  obtain ⟨j, hj, hsec⟩ := hsa W hW hPW hch
  by_cases hex : ∃ Q, GroundTheory.Heights₂.Heights.Inter.IsClosedPt Q ∧ W ≤ Q
  swap
  ·
    refine le_of_eq ?_
    simp only [geoNum]
    split_ifs with hrel
    · refine (Finset.sum_eq_zero fun k _ => ?_).symm
      have hemp : divSupp W (X ⟨k, (hrel k).choose⟩) = ∅ := by
        ext U
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hU
        exact hex ⟨U, isClosedPt_of_mem_divSupp hW hp hdim (isMultiHomog_X _) (hrel k).choose_spec hU,
          le_sup_left.trans hU.1.1.2⟩
      rw [hemp, finsum_mem_empty, mul_zero]
    · rfl
  obtain ⟨Q, hQ, hWQ⟩ := hex
  obtain ⟨g, h, dg, dh, hg, hh, hdeg, hhW, hgQ, -, hglue⟩ := hsec Q hQ hWQ
  have hgW : g ∉ W := fun hm => hgQ (hWQ hm)
  have he0 : ∀ U : Ideal (MRing ι), 0 ≤ geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ) := fun U => geoNum_zero_nonneg U _

  have hD : ∀ (d : K → ℕ) (s : MRing ι), IsMultiHomog s d → s ∉ W →
      geoNum 1 W (fun _ => fun k => (d k : ℤ)) =
        ∑ᶠ U, NumbersDVR.divCycle W s U * geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ) := by
    intro d s hs hsW
    have hcut := GroundTheory.Heights₂.Heights.Inter.GeoNumCut.full K ι W 0 Fin.elim0 d s hW hp
      (by rw [hdim]) hs hsW
    have hsn : (Fin.snoc (Fin.elim0 : Fin 0 → K → ℤ) (fun k => (d k : ℤ)) : Fin 1 → K → ℤ) =
        fun _ => fun k => (d k : ℤ) := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp [Fin.snoc]
    rw [hsn] at hcut
    rw [hcut, finsum_mem_def]
    refine finsum_congr fun U => ?_
    by_cases hU : U ∈ divSupp W s
    · rw [Set.indicator_of_mem hU, ← NumbersDVR.VocabDivCycle.proof ℤ K ι W s U]
      simp only [ReciprocityTheory.ChartRestriction.G.Geo.divCycle, Finsupp.ofSupportFinite_coe, if_pos hU]
    · rw [Set.indicator_of_notMem hU, divCycle_eq_zero_of_not_mem_divSupp hU, zero_mul]
  have hfin : ∀ s : MRing ι, (Function.support fun U =>
      NumbersDVR.divCycle W s U * geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ)).Finite := fun s =>
    (divSupp_finite W s).subset fun U hU => by
      by_contra hn
      exact hU (by simp only [divCycle_eq_zero_of_not_mem_divSupp hn, zero_mul])

  have hle : ∀ U, NumbersDVR.divCycle W h U * geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ) ≤
      NumbersDVR.divCycle W g U * geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ) := by
    intro U
    by_cases hU : U ∈ divSupp W h
    · have hUc := isClosedPt_of_mem_divSupp hW hp hdim hh hhW hU
      have hWU : W ≤ U := le_sup_left.trans hU.1.1.2
      obtain ⟨g', h', dg', dh', -, -, -, hh'U, hmem⟩ := hglue U hUc hWU
      have hh'W : h' ∉ W := fun hm => hh'U (hWU hm)
      have hg'W : g' ∉ W := by
        intro hm
        have hgh : g * h' ∈ W := by
          have := W.add_mem hmem (W.mul_mem_right h hm)
          rwa [sub_add_cancel] at this
        rcases Ideal.IsPrime.mem_or_mem ‹_› hgh with h1 | h1
        exacts [hgW h1, hh'W h1]
      have hcyc := divCycle_congr (sup_span_eq_of_sub_mem hmem)
      rw [NumbersDVR.DivCycleMul.proof ℤ K ι W g h' ‹_› hgW hh'W,
        NumbersDVR.DivCycleMul.proof ℤ K ι W g' h ‹_› hg'W hhW] at hcyc
      have hU' := congrFun hcyc U
      simp only [Pi.add_apply] at hU'
      have hz : NumbersDVR.divCycle W h' U = 0 := divCycle_eq_zero_of_not_mem hh'U
      have hnn : 0 ≤ NumbersDVR.divCycle W g' U := divCycle_nonneg W g' U
      exact mul_le_mul_of_nonneg_right (by linarith) (he0 U)
    · rw [divCycle_eq_zero_of_not_mem_divSupp hU, zero_mul]
      exact mul_nonneg (divCycle_nonneg W g U) (he0 U)
  have hsum := finsum_le_finsum' (hfin h) (hfin g) hle
  have hv : (fun k => (dg k : ℤ)) = (j : ℤ) • a + fun k => (dh k : ℤ) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdeg k]
    ring
  have hlin := geoNum_one_add W a (fun k => (dh k : ℤ)) (j : ℤ)
  rw [← hv, hD dg g hg hgW, hD dh h hh hhW] at hlin
  have hjpos : (0 : ℤ) < j := by exact_mod_cast hj
  by_contra hneg
  have hlt := lt_of_not_ge hneg
  nlinarith
end SemiampleNef
end GroundTheory.Heights₂.Heights.HilbertSamuel
