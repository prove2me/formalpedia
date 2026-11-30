-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_of_numerical_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:15:20.48778+00:00
-- url     : https://prove2.me/submissions/49c787b0-3234-40ed-920d-a30db75536a2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_e0.hex_f0.Thm_Formalism_MainNotions_BridgeLemma_hilbert_schmidt_add_le
import Theorems.hex_a7.hex_18.Thm_Formalism_MainNotions_BridgeLemma_kernel_matrix_decomposition
import Theorems.hex_42.hex_ff.Thm_Formalism_MainNotions_BridgeLemma_one_le_typed_factor
import Theorems.hex_b6.hex_1d.Thm_Formalism_MainNotions_BridgeLemma_generic_part_hilbert_schmidt_le
import Theorems.hex_ab.hex_79.Thm_Formalism_MainNotions_BridgeLemma_generic_scalar_eq
import Theorems.hex_f0.hex_94.Thm_Formalism_MainNotions_BridgeLemma_shifted_parameter_succ
import Theorems.hex_ae.hex_81.Thm_Formalism_MainNotions_BridgeLemma_separating_interval_real
import Theorems.hex_95.hex_19.Thm_Formalism_MainNotions_BridgeLemma_shifted_parameters_of_differing_letters
import Theorems.hex_40.hex_e8.Thm_Formalism_MainNotions_BridgeLemma_separating_interval
import Theorems.hex_ff.hex_77.Thm_Formalism_MainNotions_BridgeLemma_local_condition_holds
import Theorems.hex_9e.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_lattice_global_holds
import Theorems.hex_66.hex_24.Thm_Formalism_MainNotions_BridgeLemma_error_sum_nonneg
import Theorems.hex_21.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_twenty_le_count
import Theorems.hex_5c.hex_9f.Thm_Formalism_MainNotions_BridgeLemma_dstar_pos_generic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9b.hex_dd.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_Hyp_of
import Theorems.hex_82.hex_73.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_Hyp_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_a9.Thm_Formalism_MainNotions_count_hypotheses_of_sizes
import Theorems.hex_7a.hex_da.Thm_Formalism_MainNotions_sc_one_lt_b
import Theorems.hex_4c.hex_29.Thm_Formalism_MainNotions_vand_ratio_of
import Theorems.hex_37.hex_d0.Thm_Formalism_MainNotions_vand_uS_pos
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C0 C' Cl Cg cb Cu cT CT : ℝ) (ca : AdmissibleBoundsFromSource.AdmC) (hOk : ca.Ok Cg) (hC' : 1 ≤ C') (hCl : 2 < Cl)
    (hH : AdmissibleBoundsFromSource.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (hA : AdmissibleBoundsFromSource.Adm1 D large₂ C0 C' Cl Cg cb Cu cT CT ca)
    (hN : AdmissibleConstantInequalities D large₂ ca) : AdmissibleBoundsFromSource.Conclusion1 D large₂ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, a13, a14, a15⟩ := hA
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, -⟩ := hOk
  have hD := hH.1
  have hS := hH.2.1
  have h0 := hH.2.2
  have p6 : AdmissibleBoundsFromSource.DiagonalKernelBoundParameters D large₂ Cl Cg CT := (NonGenericAndKTwoTheorems.Hyp_of D large₂ C' Cl Cg cb Cu cT CT C0 hD hS h0 hC').2
  have e1 := a1 hH
  have e2 := a2 hH
  have e3 := a3 hH p6
  have e4 := a4 hH
  have e5 := a5 hH p6
  have e7 := a7 hH
  have e8 := a8 hH
  have e9 := a9 hH
  have e13 := a13 hH
  have e14 := a14 hH
  have e15 := a15 hH
  have hsz : Sizes3b D ca.A5 := by
    refine ⟨fun u u' => (e13.2.2.1 u u').trans o3, fun u u' τ => ?_⟩
    have hC1 : 0 ≤ ca.C1 := by
      refine le_trans ?_ (e13.2.1 u u τ)
      by_cases hz : Tcrit D u τ = 0
      · simp [hz]
      · rw [div_self hz]; exact zero_le_one
    exact (vand_ratio_of D ca.C1 e13.2.1 u u' τ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC1 o2 _) (vand_uS_pos D u τ).le)
  have p5 : ∀ u u' : D.what₂.Word, AdmissibleBoundsFromSource.WordPairParameters D large₂ u u' Cl ca.A5 := fun u u' =>
    (count_hypotheses_of_sizes D large₂ C' Cl Cg cb Cu cT CT C0 ca.A5 hD hS h0 hCl hC' o1 hsz u u').2
  have e6 := fun u u' => a6 hH u u' (p5 u u')
  have hDst := dstar_pos_generic D
  have hf3 : 0 ≤ f3 D := le_trans zero_le_one (one_le_typed_factor D)
  have c1 : ∀ u u' : D.what₂.Word, u ≠ u' → Kpp D u u' = 0 := by
    intro u u' hne
    unfold Kpp KOf
    rw [tsum_congr (fun t : ↥{t : D.s.Term u u' | D.s.Gterm t = 0 ∧ ¬ D.s.isId t} => e3 u u' hne t.1 t.2.1), tsum_zero]
  refine ⟨c1, e5, ?_, ?_⟩
  · intro u u' hne
    have hid : ∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0 := (e14 u u').2.1
    have hsplit := kernel_matrix_decomposition D u u' (e1 u u').1 hid
    have hId : KOf D.s u u' {t | D.s.isId t} = 0 := by
      unfold KOf
      rw [tsum_congr (fun t : ↥{t : D.s.Term u u' | D.s.isId t} => e3 u u' hne t.1 (hid t.1 t.2)), tsum_zero]
    have hK : Kmat D.s u u' - Kpp D u u' = Kng D u u' + KOf D.s u u' (famG D.s) := by
      rw [hsplit, hId]; abel
    obtain ⟨t, ht, hoff⟩ := hN.off
    have hadd := hilbert_schmidt_add_le (Kng D u u') (KOf D.s u u' (famG D.s)) ht
    have hng := e7 u u'
    have hgen := generic_part_hilbert_schmidt_le D u u' ca.cL e4 (e6 u u') (e15 u u') (e14 u u').2.2
    rw [← generic_scalar_eq D u u' hid] at hgen
    obtain ⟨l, hl⟩ : ∃ l : Fin (D.R.k - 2), D.s.letter u l ≠ D.s.letter u' l := by
      by_contra hcon
      push_neg at hcon
      exact hne (D.s.letter_inj (funext hcon))
    have hl2 := l.2
    have hNA := twenty_le_count D
    have hNA3 : (5 : ℝ) ≤ NA D ^ 3 := by nlinarith [sq_nonneg (NA D)]
    have hcutpos : 0 ≤ ca.CA * ((D.R.k : ℝ) * NA D * ((D.R.rS : ℝ) + 1) ^ 2 + NA D ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2 +
        NA D ^ 3) := by
      have : (0 : ℝ) ≤ NA D := by linarith
      positivity
    have hDel : 5 ≤ (D.s.Del : ℝ) := by linarith [hN.cut]
    have hth := e13.2.2.2 u u' (l.1 + 1) (by omega) (by omega)
      (fun τ => by
        rw [shifted_parameter_succ D u τ (l.1 + 1) (by omega), shifted_parameter_succ D u' τ (l.1 + 1) (by omega)]
        exact (separating_interval_real _ _ _ _ hDel (shifted_parameters_of_differing_letters D u u' τ l.1 l.2 hl)).1)
      (s76x D u u' (l.1 + 1)) (s76L D) (local_condition_holds D u u' _) (lattice_global_holds D)
    have hb7 : large₂.sc.b ^ (-7 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (sc_one_lt_b large₂).le (by norm_num)
    have h9 := e9 u u' hne (s76x D u u' (l.1 + 1)) (s76L D) (local_condition_holds D u u' _).1 (lattice_global_holds D)
      (fun τ => ⟨separating_interval D u u' τ l.1 l.2 hl hDel, by
          show _ ≤ ((D.s.Del : ℝ) / 2 - vOne D τ (l.1 + 1)) - (5 / 2 - vOne D τ (l.1 + 1))
          linarith [hN.cut], le_rfl, by
          show NA D ^ 3 - vOne D τ (l.1 + 1) ≤ (D.s.Del : ℝ) / 2 - vOne D τ (l.1 + 1)
          linarith [hN.cut2], by
          show _ ≤ (NA D ^ 3 - vOne D τ (l.1 + 1)) - (5 / 2 - vOne D τ (l.1 + 1))
          linarith⟩)
      (le_trans hth.2 hb7) (le_trans hN.th hth.1)
    set Th := ThA D ca.CA u u' (s76x D u u' (l.1 + 1)) (s76L D) with hTh
    set X : ℝ := (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar with hX
    have hX0 : 0 ≤ X := by positivity
    have he0 := error_sum_nonneg D ca.Ce o10
    have g1 : genScal D u u' ≤ (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * (1 + eSum D ca.Ce) * f3 D * X := by
      refine le_trans h9 ?_
      have q1 : ca.CA * ((D.R.rS : ℝ) + 1) * (ca.CA / Th) ^ (D.R.f : ℝ) ≤ ca.CA * large₂.sc.b ^ (-7 : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hth.2 o8.le
      have q2 : (1 + ca.CA * ((D.R.rS : ℝ) + 1) * (ca.CA / Th) ^ (D.R.f : ℝ)) * (1 + eSum D ca.Ce) * f3 D * AdmissibleBoundsFromSource.du D u *
          AdmissibleBoundsFromSource.du D u' / AdmissibleBoundsFromSource.Dst D =
          (1 + ca.CA * ((D.R.rS : ℝ) + 1) * (ca.CA / Th) ^ (D.R.f : ℝ)) * ((1 + eSum D ca.Ce) * f3 D * X) := by
        rw [hX]; unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.Dst; ring
      rw [q2]
      have q3 : (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * (1 + eSum D ca.Ce) * f3 D * X =
          (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * ((1 + eSum D ca.Ce) * f3 D * X) := by ring
      rw [q3]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have g2 : hsNormSq (KOf D.s u u' (famG D.s)) ≤
        (f3 D * loopFactor D ca.cL + (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * (1 + eSum D ca.Ce) * f3 D) * X := by
      refine le_trans hgen ?_
      have : f3 D * (Real.exp (-(ca.cL * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
          ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar) = f3 D * loopFactor D ca.cL * X := by
        rw [hX]; unfold loopFactor; ring
      rw [this]
      linarith
    have g3 : hsNormSq (Kng D u u') ≤ nongenericFactor D large₂ ca.cN ca.CN * X := by
      refine le_trans hng (le_of_eq ?_)
      rw [hX]; unfold nongenericFactor; ring
    rw [hK]
    have ht1 : 0 ≤ 1 + t := by linarith
    have ht2 : 0 ≤ 1 + 1 / t := by positivity
    calc hsNormSq (Kng D u u' + KOf D.s u u' (famG D.s))
        ≤ (1 + t) * hsNormSq (KOf D.s u u' (famG D.s)) + (1 + 1 / t) * hsNormSq (Kng D u u') := hadd
      _ ≤ (1 + t) * ((f3 D * loopFactor D ca.cL + (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * (1 + eSum D ca.Ce) * f3 D) * X) +
          (1 + 1 / t) * (nongenericFactor D large₂ ca.cN ca.CN * X) :=
        add_le_add (mul_le_mul_of_nonneg_left g2 ht1) (mul_le_mul_of_nonneg_left g3 ht2)
      _ = ((1 + t) * (f3 D * loopFactor D ca.cL + (1 + ca.CA * large₂.sc.b ^ (-7 : ℝ)) * (1 + eSum D ca.Ce) * f3 D) +
          (1 + 1 / t) * nongenericFactor D large₂ ca.cN ca.CN) * X := by ring
      _ ≤ (1 + AdmissibleBoundsFromSource.eta0 D large₂) * X := mul_le_mul_of_nonneg_right hoff hX0
      _ = (1 + AdmissibleBoundsFromSource.eta0 D large₂) * AdmissibleBoundsFromSource.du D u * AdmissibleBoundsFromSource.du D u' / AdmissibleBoundsFromSource.Dst D := by
        rw [hX]; unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.Dst; ring
  · intro u
    have hid : ∀ t : D.s.Term u u, D.s.isId t → D.s.Gterm t = 0 := (e14 u u).2.1
    have hsplit := kernel_matrix_decomposition D u u (e1 u u).1 hid
    have hId : KOf D.s u u {t | D.s.isId t} = ContinuousLinearMap.id ℂ (D.s.Cu u) := (e2 u).tsum_eq
    have hK : Kmat D.s u u - Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u) =
        Kng D u u + KOf D.s u u (famG D.s) := by
      rw [hsplit, hId]; abel
    obtain ⟨t, ht, hdg⟩ := hN.diag
    have hadd := hilbert_schmidt_add_le (Kng D u u) (KOf D.s u u (famG D.s)) ht
    have hng := e7 u u
    have hgen := generic_part_hilbert_schmidt_le D u u ca.cL e4 (e6 u u) (e15 u u) (e14 u u).2.2
    set X : ℝ := (D.duS u : ℝ) * (D.duS u : ℝ) / D.what₂.Dstar with hX
    have hX0 : 0 ≤ X := by positivity
    have g1 : f3 D * gaG D * (∑' p : scalG D u u, D.s.pval p.1).re ≤
        f3 D * Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * X := by
      have q1 : gaG D * (∑' p : scalG D u u, D.s.pval p.1).re =
          ((gaG D : ℂ) * ∑' p : scalG D u u, D.s.pval p.1).re := by
        rw [Complex.re_ofReal_mul]
      have q2 := le_trans (Complex.re_le_norm _) (e8 u).2
      rw [← q1] at q2
      have q3 : Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * (D.duS u : ℝ) ^ 2 / D.what₂.Dstar =
          Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * X := by rw [hX]; ring
      rw [q3] at q2
      calc _ = f3 D * (gaG D * (∑' p : scalG D u u, D.s.pval p.1).re) := by ring
        _ ≤ f3 D * (Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * X) :=
          mul_le_mul_of_nonneg_left q2 hf3
        _ = _ := by ring
    have g2 : hsNormSq (KOf D.s u u (famG D.s)) ≤
        (f3 D * loopFactor D ca.cL + f3 D * Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L)) * X := by
      refine le_trans hgen ?_
      have : f3 D * (Real.exp (-(ca.cL * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
          ((D.duS u : ℝ) * (D.duS u : ℝ)) / D.what₂.Dstar) = f3 D * loopFactor D ca.cL * X := by
        rw [hX]; unfold loopFactor; ring
      rw [this]
      linarith
    have g3 : hsNormSq (Kng D u u) ≤ nongenericFactor D large₂ ca.cN ca.CN * X := by
      refine le_trans hng (le_of_eq ?_)
      rw [hX]; unfold nongenericFactor; ring
    rw [hK]
    have ht1 : 0 ≤ 1 + t := by linarith
    have ht2 : 0 ≤ 1 + 1 / t := by positivity
    calc hsNormSq (Kng D u u + KOf D.s u u (famG D.s))
        ≤ (1 + t) * hsNormSq (KOf D.s u u (famG D.s)) + (1 + 1 / t) * hsNormSq (Kng D u u) := hadd
      _ ≤ (1 + t) * ((f3 D * loopFactor D ca.cL + f3 D * Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L)) * X) +
          (1 + 1 / t) * (nongenericFactor D large₂ ca.cN ca.CN * X) :=
        add_le_add (mul_le_mul_of_nonneg_left g2 ht1) (mul_le_mul_of_nonneg_left g3 ht2)
      _ = ((1 + t) * (f3 D * loopFactor D ca.cL + f3 D * Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L)) +
          (1 + 1 / t) * nongenericFactor D large₂ ca.cN ca.CN) * X := by ring
      _ ≤ AdmissibleBoundsFromSource.Gam D * X := mul_le_mul_of_nonneg_right hdg hX0
      _ = AdmissibleBoundsFromSource.Gam D * AdmissibleBoundsFromSource.du D u ^ 2 / AdmissibleBoundsFromSource.Dst D := by
        rw [hX]; unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.Dst; ring
end Formalism.MainNotions.BridgeLemma
