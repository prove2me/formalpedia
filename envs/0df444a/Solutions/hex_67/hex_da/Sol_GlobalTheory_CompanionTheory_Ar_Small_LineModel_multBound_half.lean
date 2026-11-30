-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.LineModel.multBound_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:57:54.718244+00:00
-- url     : https://prove2.me/submissions/289a80c4-8ee7-4153-9ce8-019bfd2bd14f

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Theorems.hex_49.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_ptsOver_complex
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_liesOver_rat
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_ff.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_liesOver_rat_bf303d651eea
import Theorems.hex_5b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mCoordIdeal_y_e947815fd601
import Theorems.hex_a6.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhAdd_fc467322316c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Small.LineModel
theorem _root_.solution (L : HermLine (GlobalTheory (Fin 2))) (c : ℕ → ℝ) (t : (ℚ →+* ℂ) → ℝ)
    (H : MultBound (ι := GlobalTheory (Fin 2)) y L L (2⁻¹) 1 c t) :
    2 ≤ Real.exp (c 2) ∧ 2⁻¹ ≤ Real.exp (t (Rat.castHom ℂ)) := by
  have hv : ∀ {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (z : Ix (Fin 2) → 𝕜),
      HasVal (ι := GlobalTheory (Fin 2)) y (L.a - L.a) 2⁻¹ z (2⁻¹ : 𝕜) := by
    intro 𝕜 _ _ z
    refine ⟨0, 0, 1, 1 + 1, isMultiHomog_one, mhAdd isMultiHomog_one isMultiHomog_one, by simp, ?_, ?_, ?_⟩
    · simp only [map_one, map_add]; norm_num
    · simp only [map_one, map_add]; norm_num
    · simp only [map_one, map_add]; norm_num
  have hp : ∀ (𝕜 : Type) [Field 𝕜], (1 : Ix (Fin 2) → 𝕜) ∈ ptsOver 𝕜 (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) := by
    intro 𝕜 _
    refine ⟨fun _ => ⟨0, one_ne_zero⟩, fun f hf => ?_⟩
    rw [mCoordIdeal_y, Ideal.mem_bot] at hf
    simp [hf]
  constructor
  · have := H.fin 2 1 ⟨hp _, fun _ => isAlgebraic_one⟩ (by simp) _ (hv 1)
    have h1 : supMet L.a (1 : Ix (Fin 2) → PadicAlgCl 2) = 1 := by
      have : ‖fun _ : Fin 2 => (1 : PadicAlgCl 2)‖ = 1 := by simp
      simp [supMet, this]
    have h2 : ‖(2 : PadicAlgCl 2)‖ = 2⁻¹ := by
      have := PadicAlgCl.norm_extends (p := 2) (2 : ℚ_[2])
      have h3 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
      rw [← h3, ← this]; congr 1
    rw [h1, norm_inv, h2] at this
    simpa using this
  · have hz := hp ℂ
    rw [ptsOver_complex] at hz
    have := H.arch _ 1 hz (liesOver_rat y (Rat.castHom ℂ) hz) (by simp) _ (hv 1)
    have hpos := L.pos 1 hz.1
    have h2 := le_of_mul_le_mul_right this hpos
    simpa using h2
end GlobalTheory.CompanionTheory.Ar.Small.LineModel
