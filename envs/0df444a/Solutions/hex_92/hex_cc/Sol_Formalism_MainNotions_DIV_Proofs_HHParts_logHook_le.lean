-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.logHook_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:54.16158+00:00
-- url     : https://prove2.me/submissions/fe06c2c7-9e1e-4c71-8b9a-845d4b1e14b2

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_d7.hex_54.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_N_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_ca.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_e_bounds
import Theorems.hex_5f.hex_5d.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_two
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_logGamma_le
import Theorems.hex_3b.hex_43.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sigPar_anti
import Theorems.hex_d2.hex_29.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_log_const_poly_fifth_le
import Theorems.hex_b6.hex_6e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_aPlus_arg
import Theorems.hex_6f.hex_40.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_aPlus_diff
import Theorems.hex_da.hex_87.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sigPar_at_last
import Theorems.hex_56.hex_4c.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_eQ_eq
import Theorems.hex_41.hex_e5.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sigPar_abs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (hEta : SizeEta L)
    (hDel : SizeDel L) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.R.m) (ρ : D.what₂.Tau) :
    Formalism.BasicNotions.DV.logHook (D.R.sigW j).1 (Formalism.BasicNotions.DV.aPlus D j ρ) ≤ 160 * szPol L ^ 7 * L.sc.b := by
  have hk2 := k_two hK
  have hb := one_le_b L
  have hP := one_le_szPol L
  set Y : ℝ := 10 * szPol L ^ 5 * L.sc.b with hY
  have hY1 : 2 ≤ Y := by
    have : (1:ℝ) ≤ szPol L ^ 5 := one_le_pow₀ hP
    rw [hY]; nlinarith
  have hn : ((D.R.sigW j).1 : ℕ) = D.R.k + j - 1 := rfl
  obtain ⟨e0, e1⟩ := e_bounds hN hK hLa hBot hEta ρ ⟨j - 1, by omega⟩
  have gap := (D.hc ρ).gap_be ⟨j - 1, by omega⟩
  have gapR : ((D.R.t : ℝ) + 3) / 2 ≤ (((D.hc ρ).e ⟨j - 1, by omega⟩ : ℚ) : ℝ) - (((D.hc ρ).b ⟨j - 1, by omega⟩ : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 gap; push_cast at this; linarith
  have hlast := sigPar_at_last ρ j hj1 hjm (by omega)
  have harg : ∀ i ∈ Finset.range ((D.R.sigW j).1),
      Real.log (Real.Gamma (Formalism.BasicNotions.DV.aPlus D j ρ i + (((D.R.sigW j).1 : ℕ) : ℝ) - (i : ℝ))) ≤ Y * Real.log Y := by
    intro i hi
    rw [Finset.mem_range, hn] at hi
    rw [aPlus_arg j hj1 ρ i, eQ_eq ρ j hj1 hjm]
    have ha := sigPar_anti ρ i (D.R.k + j - 2 - i) (by omega)
    rw [show i + (D.R.k + j - 2 - i) = D.R.k + j - 2 by omega, hlast] at ha
    push_cast at ha
    have hd : (0:ℝ) ≤ ((D.R.k + j - 2 - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hs := abs_le.1 (sigPar_abs hN hK hLa hBot hEta hDel ρ i)
    set y := ((Formalism.BasicNotions.DV.sigPar D ρ i : ℚ) : ℝ) + (((D.hc ρ).e ⟨j - 1, by omega⟩ : ℚ) : ℝ) - ((D.R.t : ℝ) - 1) / 2 with hydef
    have hy2 : 2 ≤ y := by rw [hydef]; linarith
    have ht : (0:ℝ) ≤ D.R.t := Nat.cast_nonneg _
    have hyY : y ≤ Y := by
      have : (1:ℝ) ≤ szPol L ^ 5 * L.sc.b := by have : (1:ℝ) ≤ szPol L ^ 5 := one_le_pow₀ hP; nlinarith
      rw [hY, hydef]; linarith [hs.2]
    have l0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have l1 : Real.log y ≤ Real.log Y := Real.log_le_log (by linarith) hyY
    exact (logGamma_le y hy2).trans (mul_le_mul hyY l1 l0 (by linarith))
  have hden : ∀ i ∈ Finset.range ((D.R.sigW j).1), 0 ≤ ∑ l ∈ Finset.Ioo i ((D.R.sigW j).1),
      Real.log (Formalism.BasicNotions.DV.aPlus D j ρ i - Formalism.BasicNotions.DV.aPlus D j ρ l + l - i) := by
    intro i hi
    apply Finset.sum_nonneg
    intro l hl
    rw [Finset.mem_Ioo, hn] at hl
    rw [aPlus_diff]
    have ha := sigPar_anti ρ i (l - i) (by omega)
    rw [show i + (l - i) = l by omega] at ha
    have hd : (1:ℝ) ≤ ((l - i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l - i by omega)
    exact Real.log_nonneg (by linarith)
  unfold Formalism.BasicNotions.DV.logHook
  have s1 := Finset.sum_le_card_nsmul _ _ _ harg
  have s2 := Finset.sum_nonneg hden
  rw [Finset.card_range, nsmul_eq_mul] at s1
  have hnP : (((D.R.sigW j).1 : ℕ) : ℝ) ≤ szPol L := by
    rw [hn]
    refine le_trans ?_ (N_le L)
    have : D.R.k + j - 1 ≤ D.R.N D.R.m := by
      have : j ≤ D.R.m * (D.R.t + 1) := le_trans hjm (Nat.le_mul_of_pos_right _ (by omega))
      unfold Ranks.N; omega
    exact_mod_cast this
  have hlY := log_const_poly_fifth_le (L := L) 10 (by norm_num) (by norm_num)
  rw [← hY] at hlY
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have e1 : Y * Real.log Y ≤ Y * (16 * szPol L) := mul_le_mul_of_nonneg_left hlY (by linarith)
  have e2 : (((D.R.sigW j).1 : ℕ) : ℝ) * (Y * Real.log Y) ≤ szPol L * (Y * (16 * szPol L)) :=
    mul_le_mul hnP e1 (by positivity) (by linarith)
  have e3 : szPol L * (Y * (16 * szPol L)) = 160 * szPol L ^ 7 * L.sc.b := by rw [hY]; ring
  linarith
end Formalism.MainNotions.DIV.Proofs.HHParts
