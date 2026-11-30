-- Prove2me | solution 1 for GlobalTheory.Jet.Anal.analytic_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:17:42.226353+00:00
-- url     : https://prove2.me/submissions/f6d636ce-32ca-44c2-a5f2-5734d8e2736a

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_73.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalytic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.Anal
private theorem hasDerivAt_taylor_remainder {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (f : ℕ → ℝ → H)
    (hd : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (s : ℝ) (N : ℕ) (z : ℝ) :
    HasDerivAt (fun w : ℝ => f 0 (s + w) - ∑ k ∈ range (N + 1 + 1), (w ^ k / (k.factorial : ℝ)) • f k s)
      (f 1 (s + z) - ∑ k ∈ range (N + 1), (z ^ k / (k.factorial : ℝ)) • f (k + 1) s) z := by
  have e : ∀ w : ℝ, ∑ k ∈ range (N + 1 + 1), (w ^ k / (k.factorial : ℝ)) • f k s =
      ∑ k ∈ range (N + 1), (w ^ (k + 1) / ((k + 1).factorial : ℝ)) • f (k + 1) s + f 0 s := by
    intro w
    rw [Finset.sum_range_succ']
    simp
  have h1 : HasDerivAt (fun w : ℝ => f 0 (s + w)) (f 1 (s + z)) z := (hd 0 (s + z)).comp_const_add s z
  have h2 : HasDerivAt (fun w : ℝ => ∑ k ∈ range (N + 1), (w ^ (k + 1) / ((k + 1).factorial : ℝ)) • f (k + 1) s)
      (∑ k ∈ range (N + 1), (z ^ k / (k.factorial : ℝ)) • f (k + 1) s) z := by
    apply HasDerivAt.fun_sum
    intro k _
    have hp := ((hasDerivAt_pow (k + 1) z).div_const ((k + 1).factorial : ℝ)).smul_const (f (k + 1) s)
    convert hp using 2
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := h1.sub (h2.add_const (f 0 s))
  convert h3 using 1
  funext w
  rw [e w]
  rfl
private theorem norm_taylor_remainder_le {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (N : ℕ) :
    ∀ (f : ℕ → ℝ → H) (M : ℕ → ℝ), (∀ k t, HasDerivAt (f k) (f (k + 1) t) t) → (∀ k t, ‖f k t‖ ≤ M k) →
      ∀ s z : ℝ, ‖f 0 (s + z) - ∑ k ∈ range (N + 1), (z ^ k / (k.factorial : ℝ)) • f k s‖ ≤
        |z| ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1) := by
  induction N with
  | zero =>
    intro f M hd hM s z
    have hφ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => f 0 (s + τ * z)) (z • f 1 (s + τ * z)) τ := by
      intro τ
      have h2 : HasDerivAt (fun τ : ℝ => s + τ * z) z τ := by
        simpa using ((hasDerivAt_id τ).mul_const z).const_add s
      exact (hd 0 (s + τ * z)).scomp τ h2
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := 1)
      (f := fun τ : ℝ => f 0 (s + τ * z)) (C := |z| * M 1)
      (fun τ _ => (hφ τ).continuousAt.continuousWithinAt) (fun τ _ => (hφ τ).hasDerivWithinAt)
      (fun τ _ => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM 1 _) (abs_nonneg z))
      1 ⟨zero_le_one, le_rfl⟩
    simpa [mul_comm] using key
  | succ N ih =>
    intro f M hd hM s z
    have hφ : ∀ τ : ℝ, HasDerivAt
        (fun τ : ℝ => f 0 (s + τ * z) - ∑ k ∈ range (N + 1 + 1), ((τ * z) ^ k / (k.factorial : ℝ)) • f k s)
        (z • (f 1 (s + τ * z) - ∑ k ∈ range (N + 1), ((τ * z) ^ k / (k.factorial : ℝ)) • f (k + 1) s)) τ := by
      intro τ
      have h2 : HasDerivAt (fun τ : ℝ => τ * z) z τ := by simpa using (hasDerivAt_id τ).mul_const z
      exact (hasDerivAt_taylor_remainder f hd s N (τ * z)).scomp τ h2
    have hB : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => |z| ^ (N + 1 + 1) * τ ^ (N + 1 + 1) / ((N + 1 + 1).factorial : ℝ) * M (N + 1 + 1))
        (|z| ^ (N + 1 + 1) * τ ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1 + 1)) τ := by
      intro τ
      have hp := (((hasDerivAt_pow (N + 1 + 1) τ).const_mul (|z| ^ (N + 1 + 1))).div_const
        ((N + 1 + 1).factorial : ℝ)).mul_const (M (N + 1 + 1))
      refine hp.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ (N + 1)]
      push_cast
      have : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (fun τ _ => (hφ τ).continuousAt.continuousWithinAt) (fun τ _ => (hφ τ).hasDerivWithinAt)
      (by simp [Finset.sum_range_succ']) hB
      (fun τ hτ => by
        rw [norm_smul, Real.norm_eq_abs]
        have h := ih (fun k => f (k + 1)) (fun k => M (k + 1)) (fun k t => hd (k + 1) t) (fun k t => hM (k + 1) t)
          s (τ * z)
        calc |z| * ‖f 1 (s + τ * z) - ∑ k ∈ range (N + 1), ((τ * z) ^ k / (k.factorial : ℝ)) • f (k + 1) s‖
            ≤ |z| * (|τ * z| ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1 + 1)) :=
              mul_le_mul_of_nonneg_left h (abs_nonneg z)
          _ = |z| ^ (N + 1 + 1) * τ ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1 + 1) := by
              rw [abs_mul, abs_of_nonneg hτ.1]
              ring)
      (x := 1) ⟨zero_le_one, le_rfl⟩
    simpa using key
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
end GlobalTheory.Jet.Anal
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Anal
namespace GlobalTheory.Jet.Anal
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (f : ℕ → ℝ → H)
    (M : ℕ → ℝ) (hd : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (hM : ∀ k t, ‖f k t‖ ≤ M k) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun k : ℕ => r ^ k * M k / (k.factorial : ℝ)) : AnalyticOnNhd ℝ (f 0) Set.univ := by
  have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hM k 0)
  have hg0 : ∀ k, 0 ≤ r ^ k * M k / (k.factorial : ℝ) := fun k => by
    have := hM0 k
    positivity
  intro s _
  let p : FormalMultilinearSeries ℝ ℝ H := fun k =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin k) ((1 / (k.factorial : ℝ)) • f k s)
  have hp : ∀ (k : ℕ) (y : ℝ), (p k fun _ => y) = (y ^ k / (k.factorial : ℝ)) • f k s := by
    intro k y
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_smul]
    congr 1
    ring
  have hpn : ∀ k, ‖p k‖ ≤ M k / (k.factorial : ℝ) := by
    intro k
    simp only [p, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (k.factorial : ℝ)), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM k s) (by positivity)
  let ρ : NNReal := ⟨r, hr.le⟩
  have hrad : (ρ : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (∑' k, r ^ k * M k / (k.factorial : ℝ)) fun k => ?_
    calc ‖p k‖ * (ρ : ℝ) ^ k ≤ M k / (k.factorial : ℝ) * r ^ k :=
          mul_le_mul_of_nonneg_right (hpn k) (by positivity)
      _ = r ^ k * M k / (k.factorial : ℝ) := by ring
      _ ≤ _ := hs.le_tsum k fun j _ => hg0 j
  refine ⟨p, ρ, hrad, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr), ?_⟩
  intro y hy
  have hy' : |y| ≤ r := by
    rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, sub_zero] at hy
    exact hy.le
  have hsum : Summable fun k : ℕ => (y ^ k / (k.factorial : ℝ)) • f k s := by
    refine hs.of_norm_bounded fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    calc |y| ^ k / (k.factorial : ℝ) * ‖f k s‖ ≤ r ^ k / (k.factorial : ℝ) * M k := by
          gcongr
          all_goals first | exact hM k s | exact hM0 k | exact hy'
      _ = r ^ k * M k / (k.factorial : ℝ) := by ring
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (y ^ k / (k.factorial : ℝ)) • f k s)
      Filter.atTop (nhds (f 0 (s + y))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      ((hs.tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat 1))
    rw [norm_sub_rev]
    calc _ ≤ |y| ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1) := norm_taylor_remainder_le N f M hd hM s y
      _ ≤ r ^ (N + 1) / ((N + 1).factorial : ℝ) * M (N + 1) := by
          gcongr
          all_goals first | exact hM0 (N + 1) | exact hy'
      _ = r ^ (N + 1) * M (N + 1) / ((N + 1).factorial : ℝ) := by ring
  have hlim2 := (hsum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique hlim2 hlim
  have hfun : (fun k : ℕ => p k fun _ => y) = fun k => (y ^ k / (k.factorial : ℝ)) • f k s :=
    funext fun k => hp k y
  rw [hfun, ← heq]
  exact hsum.hasSum
end GlobalTheory.Jet.Anal
