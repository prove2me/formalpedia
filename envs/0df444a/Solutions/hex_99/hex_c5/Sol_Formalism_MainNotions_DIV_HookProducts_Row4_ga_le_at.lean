-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.Row4.ga_le_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:16.243934+00:00
-- url     : https://prove2.me/submissions/acd298e6-5771-4bed-ac15-6bca7cd33388

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Theorems.hex_71.hex_8a.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_gB_nonneg
import Theorems.hex_cf.hex_ea.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_logWeight_nonneg
import Theorems.hex_8b.hex_05.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_gainD_sum_le
import Theorems.hex_b6.hex_21.Thm_Formalism_G0_TopsCount_a_nonneg
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_67.hex_a0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_sum_by_prime
import Theorems.hex_9c.hex_ee.Thm_Formalism_MainNotions_G_TopChoiceBounds_tauP_nonneg
import Theorems.hex_b1.hex_2c.Thm_Formalism_MainNotions_WeightDegreeSizes_logWeight_nonneg
import Theorems.hex_b7.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___nonneg_db5b8358a1b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.Row4
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg)
    (hF : ∀ w, ParametersFill X K w) (hM : Formalism.MainNotions.CornerGLContinuity.MertensBound D) :
    L.Ga ≤ 16 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a * Real.log (L.sc.X'' D.R.n + 1) := by
  classical
  have ha := Formalism.MainNotions.DIV.Proofs.HHParts.a_nonneg L
  set B : ℝ := 4 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a with hBdef
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hX0 : 0 ≤ L.sc.X'' D.R.n := by
    unfold Scale.X''
    exact div_nonneg ha Formalism.MainNotions.DIV.Proofs.HHParts.w''_nonneg
  have s1 : L.Ga ≤ 2 * ∑ w ∈ L.supp, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * gB L (D.what₂.places.resChar w) := by
    unfold SizeData₂.Ga
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    unfold SizeData₂.sz
    have ht : 0 ≤ L.tau w := by
      rw [(hF w).2.2.2.2.1]
      exact Formalism.MainNotions.G.TopChoiceBounds.tauP_nonneg X K _ _ _
    have hg := gainD_sum_le P X K hK hF w
    have hc : 0 ≤ 2 * SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two (logWeight_nonneg w)) (Nat.cast_nonneg _)
    calc 2 * SizeData₂.lwP w * ((D.what₂.places.ramIdx w : ℝ) * ((∑ j ∈ SizeData₂.lifts D, L.gainD j w) - L.tau w))
        = (2 * SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) * ((∑ j ∈ SizeData₂.lifts D, L.gainD j w) - L.tau w) := by ring
      _ ≤ (2 * SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) * gB L (D.what₂.places.resChar w) :=
          mul_le_mul_of_nonneg_left (by linarith) hc
      _ = 2 * (SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * gB L (D.what₂.places.resChar w)) := by ring
  have s2 := Formalism.MainNotions.G.TopChoiceBounds.bt_sum_by_prime L.supp (gB L) (gB_nonneg L)
  set P' : Finset ℕ := (Finset.range ⌈L.sc.X'' D.R.n + 1⌉₊).filter Nat.Prime with hP'
  have hf0 : ∀ p : ℕ, 0 ≤ B * (Real.log p / p) := fun p =>
    mul_nonneg hB (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have hpt : ∀ p ∈ L.supp.image D.what₂.places.resChar,
      Real.log (p : ℝ) * gB L p ≤ if p ∈ P' then B * (Real.log p / p) else 0 := by
    intro p hp
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hp
    have hpr := D.what₂.places.resChar_prime w
    unfold gB
    split_ifs with h1 h2 h2
    · rw [hBdef]
      have hp0 : (D.what₂.places.resChar w : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      apply le_of_eq
      field_simp
    · exfalso
      apply h2
      rw [hP', Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_ceil.2 (by linarith), hpr⟩
    · rw [mul_zero]; exact hf0 _
    · rw [mul_zero]
  have s3 : ∑ p ∈ L.supp.image D.what₂.places.resChar, Real.log (p : ℝ) * gB L p ≤ ∑ p ∈ P', B * (Real.log p / p) := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => hf0 p)
  have s4 : ∑ p ∈ P', B * (Real.log p / p) ≤ B * (2 * Real.log (L.sc.X'' D.R.n + 1)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hM _ (by linarith)) hB
  have e : 16 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a * Real.log (L.sc.X'' D.R.n + 1) =
      2 * (B * (2 * Real.log (L.sc.X'' D.R.n + 1))) := by rw [hBdef]; ring
  rw [e]
  linarith
end Formalism.MainNotions.DIV.HookProducts.Row4
