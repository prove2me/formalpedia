-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.SchDH.bound_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:58:11.940483+00:00
-- url     : https://prove2.me/submissions/39a02ca4-c5aa-4f5d-9107-87f8aff80352

import Definitions.hex_08.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayFact
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_24.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtEvalCurveOfDerivation
import Definitions.hex_bf.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_NormIterFstComp
import Theorems.hex_d0.hex_3e.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_norm_iter_snd
import Theorems.hex_12.hex_39.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_norm_iter_fst_comp
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MvPolynomial Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.SchDH
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace PositivityTheory.Rg.Sw.Glob.SchDH
theorem _root_.solution (φ : SchwartzMap E ℂ) (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (hinv : ∀ t y, A (-t) (A t y) = y) (k N : ℕ) :
    ∃ C, ∀ p : ℝ, ‖p - 0‖ ≤ 1 → ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ N (fun q : ℝ × E => φ (A q.1 q.2)) (p, x)‖ ≤ C := by
  obtain ⟨KA, hKA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s => ∑ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j A s‖)
    (continuous_finsetSum _ (fun j _ => (hA.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)).continuousOn
  have hj : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ j ≤ N, ‖iteratedFDeriv ℝ j A s‖ ≤ KA := by
    intro s hs j hjN
    have h1 := hKA s hs
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j A s‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hjN))).trans h1
  have hKA0 : 0 ≤ KA := (norm_nonneg _).trans (hj 0 (by norm_num) 0 (Nat.zero_le _))
  have hAn : ∀ s ∈ Icc (-1 : ℝ) 1, ‖A s‖ ≤ KA := fun s hs => by
    have := hj s hs 0 (Nat.zero_le _); rwa [norm_iteratedFDeriv_zero] at this
  set f : ℝ × E → E := fun q => A q.1 q.2 with hfdef
  have hf : ContDiff ℝ ∞ f := (hA.comp contDiff_fst).clm_apply contDiff_snd
  have hDf : ∀ q : ℝ × E, q.1 ∈ Icc (-1 : ℝ) 1 → ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i f q‖ ≤ 2 ^ i * KA * (1 + ‖q.2‖) := by
    intro q hq i hi
    have hb := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_iteratedFDeriv_le_of_bilinear
      (f := fun q : ℝ × E => A q.1) (g := fun q : ℝ × E => q.2) (hA.comp contDiff_fst) contDiff_snd q
      (n := i) (by exact_mod_cast le_top)
    have e : (fun y : ℝ × E => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (A y.1) y.2) = f := rfl
    rw [e] at hb
    refine hb.trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q : ℝ × E => A q.1) q‖ *
        ‖iteratedFDeriv ℝ (i - j) (fun q : ℝ × E => q.2) q‖ ≤ (i.choose j : ℝ) * (KA * (1 + ‖q.2‖)) := by
      intro j hjm
      have hjN : j ≤ N := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hjm)).trans hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((norm_iter_fst_comp hA q j).trans (hj q.1 hq j hjN))
        (norm_iter_snd q _) (norm_nonneg _) hKA0) (by positivity)
    calc ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun q : ℝ × E => A q.1) q‖ * ‖iteratedFDeriv ℝ (i - j) (fun q : ℝ × E => q.2) q‖
        ≤ 1 * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (KA * (1 + ‖q.2‖)) :=
          mul_le_mul ContinuousLinearMap.norm_id_le (Finset.sum_le_sum hterm)
            (Finset.sum_nonneg fun j _ => by positivity) zero_le_one
      _ = 2 ^ i * KA * (1 + ‖q.2‖) := by
          rw [one_mul, ← Finset.sum_mul]
          have := Nat.sum_range_choose i
          have h2 : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i := by exact_mod_cast this
          rw [h2]; ring
  set S := 2 ^ (k + N) * ((Finset.Iic (k + N, N)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) φ with hSdef
  have hS : ∀ y, ∀ i ≤ N, (1 + ‖y‖) ^ (k + N) * ‖iteratedFDeriv ℝ i φ y‖ ≤ S := fun y i hi =>
    SchwartzMap.one_add_le_sup_seminorm_apply (m := (k + N, N)) le_rfl hi φ y
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0 0 (Nat.zero_le _))
  set KD := max 1 (2 ^ N * KA) with hKD
  set K' := max 1 KA with hK'
  have hKD1 : 1 ≤ KD := le_max_left _ _
  have hK'1 : 1 ≤ K' := le_max_left _ _
  refine ⟨N.factorial * S * KD ^ N * K' ^ (k + N), fun p hp x => ?_⟩
  have hp' : p ∈ Icc (-1 : ℝ) 1 := by
    rw [sub_zero, Real.norm_eq_abs] at hp; exact ⟨by linarith [neg_abs_le p], (le_abs_self p).trans hp⟩
  have hmp : -p ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp'.2], by linarith [hp'.1]⟩
  set y := f (p, x) with hy
  have hxy : ‖x‖ ≤ KA * ‖y‖ := by
    have e1 : x = A (-p) y := (hinv p x).symm
    calc ‖x‖ = ‖A (-p) y‖ := by rw [← e1]
      _ ≤ ‖A (-p)‖ * ‖y‖ := (A (-p)).le_opNorm y
      _ ≤ KA * ‖y‖ := by gcongr; exact hAn _ hmp
  have h1x : 1 + ‖x‖ ≤ K' * (1 + ‖y‖) := by
    have h2 : KA * ‖y‖ ≤ K' * ‖y‖ := by gcongr; exact le_max_right _ _
    nlinarith [norm_nonneg y]
  have hyp : 0 < (1 + ‖y‖) ^ (k + N) := by positivity
  have hC : ∀ i ≤ N, ‖iteratedFDeriv ℝ i φ (f (p, x))‖ ≤ S / (1 + ‖y‖) ^ (k + N) := by
    intro i hi
    rw [le_div_iff₀ hyp, mul_comm]
    exact hS y i hi
  have hD : ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i f (p, x)‖ ≤ (KD * (1 + ‖x‖)) ^ i := by
    intro i hi1 hiN
    have hb1 : 1 ≤ KD * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
    refine (hDf (p, x) hp' i hiN).trans ?_
    have h3 : 2 ^ i * KA ≤ KD := by
      refine le_trans ?_ (le_max_right _ _)
      gcongr
      · norm_num
    calc 2 ^ i * KA * (1 + ‖(p, x).2‖) ≤ KD * (1 + ‖x‖) := by gcongr
      _ ≤ (KD * (1 + ‖x‖)) ^ i := le_self_pow₀ hb1 (by omega)
  have hcomp := norm_iteratedFDeriv_comp_le (g := ⇑φ) (f := f) (φ.smooth ⊤) hf (n := N)
    (by exact_mod_cast le_top) (p, x) hC hD
  have e2 : (fun q : ℝ × E => φ (A q.1 q.2)) = ⇑φ ∘ f := rfl
  rw [e2]
  have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; linarith
  have hpow : (1 + ‖x‖) ^ (k + N) ≤ K' ^ (k + N) * (1 + ‖y‖) ^ (k + N) := by
    rw [← mul_pow]; gcongr
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ N (⇑φ ∘ f) (p, x)‖
      ≤ (1 + ‖x‖) ^ k * (N.factorial * (S / (1 + ‖y‖) ^ (k + N)) * (KD * (1 + ‖x‖)) ^ N) := by
        gcongr
    _ = N.factorial * S * KD ^ N * ((1 + ‖x‖) ^ (k + N) / (1 + ‖y‖) ^ (k + N)) := by
        rw [mul_pow, pow_add]; field_simp; ring
    _ ≤ N.factorial * S * KD ^ N * K' ^ (k + N) := by
        gcongr
        rw [div_le_iff₀ hyp]; exact hpow
end PositivityTheory.Rg.Sw.Glob.SchDH
