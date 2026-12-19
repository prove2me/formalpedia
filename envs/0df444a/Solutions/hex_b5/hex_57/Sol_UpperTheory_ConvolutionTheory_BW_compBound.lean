-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.compBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:44:12.715199+00:00
-- url     : https://prove2.me/submissions/341c1694-b898-4dbc-a1dc-1d5b25816748

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_47.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompBound
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_29.hex_08.Thm_UpperTheory_ConvolutionTheory_BW_sliceBound
import Theorems.hex_c6.hex_5b.Thm_UpperTheory_ConvolutionTheory_BW_sliceUmg
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
private theorem bnd : ∀ {n : ℕ} (d : Dat S n) (N : ℕ), ∃ C R : ℝ, ∀ (φ : Sm E n) (B : ℝ), Umg φ →
    (∀ g, ‖φ.1 g‖ ≤ B * AutomorphicForm.height g ^ N) → ∀ t, ‖d.comp φ.1 t‖ ≤ C * B * Real.exp (R * ‖t‖) := by
  intro n d N
  induction d with
  | nil => exact ⟨AutomorphicForm.height (1 : GA E 0) ^ N, 0, fun φ B _ h t => by
      rw [zero_mul, Real.exp_zero, mul_one, mul_comm]; exact h 1⟩
  | @cons r s b d ih =>
    obtain ⟨C, R, h1⟩ := (sliceBound E S r s b).1 N
    obtain ⟨C', R', h2⟩ := ih
    refine ⟨|C' * C|, |R| + |R'|, fun φ B hφ hB (t : Fin (d.len + 1) → ℝ) => ?_⟩
    obtain ⟨ψ, e, hψ, -⟩ := sliceUmg E S r s b (t 0) φ hφ
    have h3 := h2 ψ (C * B * Real.exp (R * |t 0|)) hψ (fun m => e ▸ h1 φ B hφ hB (t 0) m) fun j => t j.succ
    rw [e] at h3
    refine le_trans h3 ?_
    have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB 1)) (pow_pos (AutomorphicForm.height_pos _) N)
    have a1 : |t 0| ≤ ‖t‖ := norm_le_pi_norm t 0
    have a2 : ‖fun j : Fin d.len => t j.succ‖ ≤ ‖t‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm t j.succ
    have a3 : Real.exp (R * |t 0|) * Real.exp (R' * ‖fun j : Fin d.len => t j.succ‖) ≤ Real.exp ((|R| + |R'|) * ‖t‖) := by
      rw [← Real.exp_add, add_mul]
      exact Real.exp_le_exp.2 (add_le_add (mul_le_mul (le_abs_self R) a1 (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (le_abs_self R') a2 (norm_nonneg _) (abs_nonneg _)))
    calc _ = C' * C * B * (Real.exp (R * |t 0|) * Real.exp (R' * ‖fun j : Fin d.len => t j.succ‖)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hB0) a3 (by positivity) (by positivity)
private theorem lin : ∀ {n : ℕ} (d : Dat S n) (φ ψ : Sm E n) (c : ℂ), Umg φ → Umg ψ →
    ∀ t, d.comp (c • φ + ψ).1 t = c * d.comp φ.1 t + d.comp ψ.1 t := by
  intro n d
  induction d with
  | nil => exact fun φ ψ c _ _ t => rfl
  | @cons r s b d ih =>
    intro φ ψ c hφ hψ (t : Fin (d.len + 1) → ℝ)
    obtain ⟨φ', e, hφ', -⟩ := sliceUmg E S r s b (t 0) φ hφ
    obtain ⟨ψ', e', hψ', -⟩ := sliceUmg E S r s b (t 0) ψ hψ
    have h := ih φ' ψ' c hφ' hψ' fun j => t j.succ
    have e2 : (c • φ' + ψ').1 = slice b.f.1 (t 0) (c • φ + ψ).1 := funext fun m => by
      rw [(sliceBound E S r s b).2 φ ψ c hφ hψ, ← e, ← e']; rfl
    rw [e2, e, e'] at h
    exact h
end UpperTheory.ConvolutionTheory.BW
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], UpperTheory.ConvolutionTheory.BW.CompBound E :=
  fun _ _ _ _ _ _ d => ⟨UpperTheory.ConvolutionTheory.BW.bnd d, UpperTheory.ConvolutionTheory.BW.lin d⟩
end UpperTheory.ConvolutionTheory.BW
