-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.totally_positive_trace_ge_of_norm_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:39:12.583238+00:00
-- url     : https://prove2.me/submissions/0d558eed-36a1-49eb-9636-78b5116ba87b

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (β : E) (hpos : ∀ τ : E →+* ℂ, ∃ c : ℝ, 0 < c ∧ τ β = c)
    (hN : (1 : ℚ) ≤ |Algebra.norm ℚ β| * ((discr E).natAbs : ℚ) ^ 2) :
    (finrank ℚ E : ℝ) / (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 ≤
      ((Algebra.trace ℚ E β : ℚ) : ℝ) := by
  classical
  choose c hc0 hc using fun σ : E →ₐ[ℚ] ℂ => hpos σ.toRingHom
  have hc' : ∀ σ : E →ₐ[ℚ] ℂ, σ β = (c σ : ℂ) := hc
  have hT : ((Algebra.trace ℚ E β : ℚ) : ℝ) = ∑ σ, c σ := by
    have h1 : (algebraMap ℚ ℂ) (Algebra.trace ℚ E β) = ∑ σ : E →ₐ[ℚ] ℂ, σ β := trace_eq_sum_embeddings ℂ
    simp only [hc', eq_ratCast] at h1
    have h2 : (((Algebra.trace ℚ E β : ℚ) : ℝ) : ℂ) = ((∑ σ, c σ : ℝ) : ℂ) := by
      push_cast
      exact h1
    exact_mod_cast h2
  have hNm : ((Algebra.norm ℚ β : ℚ) : ℝ) = ∏ σ, c σ := by
    have h1 : (algebraMap ℚ ℂ) (Algebra.norm ℚ β) = ∏ σ : E →ₐ[ℚ] ℂ, σ β := Algebra.norm_eq_prod_embeddings ℚ ℂ β
    simp only [hc', eq_ratCast] at h1
    have h2 : (((Algebra.norm ℚ β : ℚ) : ℝ) : ℂ) = ((∏ σ, c σ : ℝ) : ℂ) := by
      push_cast
      exact h1
    exact_mod_cast h2
  set P : ℝ := ∏ σ, c σ with hP
  have hP0 : 0 < P := Finset.prod_pos fun σ _ => hc0 σ
  set n : ℝ := (finrank ℚ E : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast finrank_pos
  set Dd : ℝ := |(discr E : ℝ)| with hDd
  have hDd0 : 0 ≤ Dd := abs_nonneg _
  have hN' : 1 ≤ P * Dd ^ 2 := by
    have h1 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ β| * ((discr E).natAbs : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hN
    push_cast at h1
    rw [hNm, abs_of_pos hP0] at h1
    have h2 : (((discr E).natAbs : ℕ) : ℝ) = Dd := by
      rw [hDd, Nat.cast_natAbs]
      push_cast
      rfl
    rwa [h2] at h1
  have hcard : (∑ _σ : E →ₐ[ℚ] ℂ, (1 : ℝ)) = n := by
    simp [hn, AlgHom.card ℚ E ℂ]
  have hAG := Real.geom_mean_le_arith_mean (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) (fun _ => 1) c
    (fun _ _ => zero_le_one) (by rw [hcard]; exact hn0) (fun σ _ => (hc0 σ).le)
  simp only [Real.rpow_one, one_mul, hcard] at hAG
  rw [← hP, ← hT] at hAG
  set r : ℝ := Dd ^ ((1 : ℝ) / n) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hDd0 _
  have hr2 : r ^ 2 = (Dd ^ 2) ^ (n⁻¹) := by
    rw [hr, one_div, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hDd0, ← Real.rpow_mul hDd0, mul_comm]
  have h5 : 1 ≤ P ^ (n⁻¹) * r ^ 2 := by
    rw [hr2, ← Real.mul_rpow hP0.le (by positivity)]
    exact Real.one_le_rpow hN' (inv_nonneg.mpr hn0.le)
  have hr20 : 0 < r ^ 2 := by
    by_contra hc
    have : r ^ 2 = 0 := le_antisymm (not_lt.mp hc) (by positivity)
    rw [this] at h5
    linarith
  rw [div_le_iff₀ hr20]
  rw [le_div_iff₀ hn0] at hAG
  calc n = 1 * n := (one_mul n).symm
    _ ≤ P ^ (n⁻¹) * r ^ 2 * n := mul_le_mul_of_nonneg_right h5 hn0.le
    _ = P ^ (n⁻¹) * n * r ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAG hr20.le
end Formalism.MainNotions.flipTwoThree
