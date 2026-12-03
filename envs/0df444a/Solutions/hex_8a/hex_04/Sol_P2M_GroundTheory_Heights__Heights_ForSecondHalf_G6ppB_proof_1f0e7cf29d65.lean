-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_G6ppB_proof_1f0e7cf29d65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:13:02.280138+00:00
-- url     : https://prove2.me/submissions/c77e16b6-f531-46cd-8563-be09670828d9

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_e1.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountMonoLattice
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_8a.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_ImportsAlt
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_0b.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBig_of_moriwakiBig_only_b7180f9a2914
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_31.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73
import Theorems.hex_8f.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace G6ppB
theorem _root_.solution (hBig : MoriwakiBigStatement) (hInj : NmSmallIntoFS.Statement)
    (hFin : FSSmallFinite.Statement) (hCnt : FSSmallCountBound.Statement) : BirationalPullbackPushforwardFormula := by
  intro K _ ι _ Ω _ y D A P0 II hD hII har hb hP0 hs hnef hc
  refine (ArithmeticVolumeBig.of_moriwakiBig_only hBig K ι Ω y D A P0 II hD hII har hb hP0 hs hnef hc).trans ?_
  obtain ⟨M, k, C₀, hM, hC₀, hf⟩ := hInj K ι Ω y D A har hb hs.1
  obtain ⟨R, hR⟩ := hCnt K ι Ω y D II hII har hb C₀ hC₀
  have hg : Tendsto (fun τ : ℕ => M * (τ + k)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun τ hτ => le_trans hτ (by nlinarith)⟩

  have hev : ∀ᶠ τ : ℕ in atTop,
      {s : chartLatNm y A.a τ | IsSmallH (mCoordIdeal y) y A τ (s : Ω)}.Finite ∧
      smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ ≤
        R * ((M * (τ + k) : ℕ) : ℝ) ^ (D + 1) := by
    filter_upwards [hg.eventually hR] with τ hτ
    obtain ⟨f, hfi⟩ := hf C₀ le_rfl τ
    have : Finite {σ : chartLat y (fsScaled ι C₀).a (M * (τ + k)) //
        IsSmallH (mCoordIdeal y) y (fsScaled ι C₀) (M * (τ + k)) (σ : Ω)} :=
      (hFin K ι Ω y D har hb C₀ (M * (τ + k))).to_subtype
    have : Finite {s : chartLatNm y A.a τ // IsSmallH (mCoordIdeal y) y A τ (s : Ω)} :=
      Finite.of_injective f hfi
    refine ⟨Set.finite_coe_iff.mp this, le_trans ?_ hτ⟩
    unfold smallSectionCount
    have hcard := Nat.card_le_card_of_injective f hfi
    rcases Nat.eq_zero_or_pos
        (Nat.card {s : chartLatNm y A.a τ // IsSmallH (mCoordIdeal y) y A τ (s : Ω)}) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  unfold arVolP
  simp only [one_mul]
  have hden : ∀ τ : ℕ, 0 ≤ ((τ : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := fun τ => by positivity
  refine limsup_le_limsup ?_ ?_ ?_
  · filter_upwards [hev] with τ hτ
    exact div_le_div_of_nonneg_right
      (smallSectionCount_mono_lattice _ τ (chartLat_le_chartLatNm y A.a τ) hτ.1) (hden τ)
  · exact isCoboundedUnder_le_of_le atTop fun τ => div_nonneg (Real.log_natCast_nonneg _) (hden τ)
  · refine isBoundedUnder_of_eventually_le
      (a := |R| * ((M : ℝ) * (1 + k)) ^ (D + 1) * ((D + 1).factorial : ℝ)) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with τ hτ hτ1
    have hτ1' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
    have hF : (0 : ℝ) < (D + 1).factorial := by positivity
    have hkp : (0 : ℝ) < (τ : ℝ) ^ (D + 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hMk : ((M * (τ + k) : ℕ) : ℝ) ≤ (M : ℝ) * (1 + k) * τ := by
      push_cast
      nlinarith [mul_nonneg hM0 hk0, mul_le_mul_of_nonneg_left hτ1' (mul_nonneg hM0 hk0)]
    calc smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ
        ≤ R * ((M * (τ + k) : ℕ) : ℝ) ^ (D + 1) := hτ.2
      _ ≤ |R| * ((M * (τ + k) : ℕ) : ℝ) ^ (D + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self R) (by positivity)
      _ ≤ |R| * ((M : ℝ) * (1 + k) * τ) ^ (D + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hMk _) (abs_nonneg R)
      _ = |R| * ((M : ℝ) * (1 + k)) ^ (D + 1) * ((D + 1).factorial : ℝ) *
            ((τ : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
          rw [mul_pow]
          field_simp
end G6ppB
end GroundTheory.Heights₂.Heights.ForSecondHalf
