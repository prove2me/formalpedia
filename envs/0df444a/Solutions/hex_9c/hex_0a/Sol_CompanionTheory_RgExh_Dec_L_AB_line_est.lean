-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.line_est
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:33.713198+00:00
-- url     : https://prove2.me/submissions/74c859f4-880d-4ad6-af36-a2e900a7b8e5

import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Theorems.hex_b1.hex_e8.Thm_CompanionTheory_RgExh_Dec_L_AB_ode_line
import Theorems.hex_eb.hex_6e.Thm_CompanionTheory_RgExh_Dec_L_AB_src_line
import Theorems.hex_7e.hex_3d.Thm_CompanionTheory_RgExh_Dec_L_AB_unit_line
import Theorems.hex_1d.hex_d4.Thm_CompanionTheory_RgExh_Dec_L_AB_back_line
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_15.hex_4a.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_inv
import Theorems.hex_9f.hex_09.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_lint
import Theorems.hex_6f.hex_e2.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_meas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (hLC : LineChain) (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (hn : 0 < n) (s : ℝ) (hs : s ≤ 0) (hL : ∀ f ∈ S, LevelF ε f s)
    (c'' : ℝ) (hc0 : 0 < c'') (hc1 : c'' ≤ 1) (j : Fin m) (hz : ∀ z ∈ Z j, z.re ≠ -(r j + s + c''))
    (h : Matrix (Fin n) (Fin n) ℂ → ℂ) (hh : h ∈ S) :
    ∃ (Ψ : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞) (K : ℝ≥0∞), K ≠ ⊤ ∧ Measurable (fun g : S7.UJ ε => Ψ (S7.toM g)) ∧
      (∀ (g : S7.UJ ε) (k : S7.KG ε), Ψ (S7.toM g * S7.toMK k) = Ψ (S7.toM g)) ∧
      ∫⁻ g : S7.UJ ε, Ψ (S7.toM g) ∂Measure.haar < ⊤ ∧
      ∀ᵐ (x : PSub ε (A j)) ∂(ν j), τ j x ∈ Set.Ico 0 1 →
        ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)) ≤
        K * ∫⁻ t : ℝ, Ψ (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) := by
  classical
  obtain ⟨f₀, T, ⟨mm, z, F, hzZ, hFS, hlast, h0, hder⟩, hTS, hsrc⟩ := H.chain h hh j
  have hR : r j + s + c'' ≤ r j + 1 := by linarith
  have hzR : ∀ k, (z k).re ≠ -(r j + s + c'') := fun k => hz (z k) (hzZ k)
  obtain ⟨C₀, hC₀, hode⟩ := ode_line hLC H j h z F hFS hlast hder (r j + s + c'') hR hzR
  set Q : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ) := Finset.univ.image F ∪ T with hQ
  have hQS : ∀ q ∈ Q, q ∈ S := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      exact hFS k
    · exact hTS q hq
  have hFQ : ∀ k, F k ∈ Q := fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem F (Finset.mem_univ k))
  have hTQ : ∀ q ∈ T, q ∈ Q := fun q hq => Finset.mem_union_right _ hq
  set Ψ : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := fun X => ∑ q ∈ Q, PsiK ε q s X with hΨ
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * |r j + s|)) with hE
  set Cs : ℝ≥0∞ := ENNReal.ofReal (C ^ (-s)) with hCs
  set cT : ℝ≥0∞ := (T.card : ℝ≥0∞) with hcT
  refine ⟨Ψ, ENNReal.ofReal C₀ * (((mm + 1 : ℕ) : ℝ≥0∞) * (E * Cs + cT * (cT * Cs))), ?_, ?_, ?_, ?_, ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
  · exact Finset.measurable_sum Q (fun q hq => psiK_meas q s (H.cont q (hQS q hq)))
  · intro g k
    exact Finset.sum_congr rfl (fun q _ => psiK_inv q s g k)
  · rw [lintegral_finsetSum Q (fun q hq => psiK_meas q s (H.cont q (hQS q hq)))]
    refine ENNReal.sum_lt_top.2 (fun q hq => ?_)
    obtain ⟨T', Cf, hT'S, hd⟩ := H.dom q (hQS q hq)
    exact psiK_lint q s T' Cf hd (fun h' hh' => hL h' (hT'S h' hh')) (fun h' hh' => H.cont h' (hT'S h' hh'))
  · have hq_ae : ∀ᵐ (x : PSub ε (A j)) ∂(ν j), ∀ k, (∫⁻ t in Set.Ioi (0 : ℝ),
        ‖F k (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (r j + 1) * t))) < ⊤ :=
      ae_all_iff.2 (fun k => H.qual (F k) (hFS k) j)
    filter_upwards [hq_ae] with x hx hτ
    have hx0 : 0 ≤ τ j x := hτ.1
    set a : ℝ≥0∞ := ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) with ha
    set Pall : ℝ≥0∞ := ∫⁻ t : ℝ, Ψ (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) with hPall
    set L : (Matrix (Fin n) (Fin n) ℂ → ℂ) → ℝ≥0∞ := fun q => ∫⁻ t in Set.Ioi (0 : ℝ),
      ‖q (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (r j + s) * t)) with hLdef
    have hback : ∀ q ∈ Q, a * L q ≤ Cs * Pall := by
      intro q hq
      refine (back_line H hn j x hx0 q s hs).trans ?_
      refine mul_le_mul_right (lintegral_mono fun t => ?_) _
      refine mul_le_mul_left ?_ _
      exact Finset.single_le_sum (f := fun q => PsiK ε q s (S7.toM (x : S7.UJ ε) * aT (A j) t))
        (fun _ _ => zero_le) hq
    have hunit : ∀ k, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F k (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 ≤ E * L (F k) :=
      fun k => unit_line (fun t => F k (S7.toM (x : S7.UJ ε) * aT (A j) t)) (r j + s)
    have hsrc' : ∫⁻ t in Set.Ioi (0 : ℝ), ‖F 0 (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)) ≤ cT * ∑ h' ∈ T, L h' := by
      rw [h0]
      exact src_line H j f₀ T hTS hsrc x hx0 (r j + s + c'') (r j + s) (by linarith)
    calc a * ∫⁻ t in Set.Ioi (0 : ℝ), ‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t))
        ≤ a * (ENNReal.ofReal C₀ * (∑ k, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F k (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 +
          ∫⁻ t in Set.Ioi (0 : ℝ), ‖F 0 (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)))) := mul_le_mul_right (hode x hx) a
      _ ≤ a * (ENNReal.ofReal C₀ * ∑ k : Fin (mm + 1), (E * L (F k) + cT * ∑ h' ∈ T, L h')) := by
          refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _) _
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_one, mul_one]
          exact add_le_add (hunit k) hsrc'
      _ = ENNReal.ofReal C₀ * ∑ k : Fin (mm + 1), (E * (a * L (F k)) + cT * ∑ h' ∈ T, a * L h') := by
          rw [mul_left_comm, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
          rw [← Finset.mul_sum]
          ring
      _ ≤ ENNReal.ofReal C₀ * ∑ _k : Fin (mm + 1), (E * (Cs * Pall) + cT * ∑ _h' ∈ T, Cs * Pall) :=
          mul_le_mul_right (Finset.sum_le_sum fun k _ => add_le_add (mul_le_mul_right (hback _ (hFQ k)) _)
            (mul_le_mul_right (Finset.sum_le_sum fun h' hh' => hback _ (hTQ h' hh')) _)) _
      _ = ENNReal.ofReal C₀ * (((mm + 1 : ℕ) : ℝ≥0∞) * (E * Cs + cT * (cT * Cs))) * Pall := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcT]
          ring
end CompanionTheory.RgExh.Dec.L.AB
