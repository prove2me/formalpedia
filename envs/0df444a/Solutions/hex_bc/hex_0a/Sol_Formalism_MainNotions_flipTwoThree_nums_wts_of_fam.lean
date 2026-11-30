-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_wts_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:39.041962+00:00
-- url     : https://prove2.me/submissions/8e9a6168-7e34-4ec6-94ff-3679cf4cf1d5

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_dd.hex_81.Thm_Formalism_MainNotions_flipTwoThree_wts_of_params
import Theorems.hex_a2.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_nums_of_params
import Theorems.hex_53.hex_2f.Thm_Formalism_MainNotions_flipTwoThree_rdE_le
import Theorems.hex_18.hex_72.Thm_Formalism_MainNotions_flipTwoThree_pow_le_exp_rpow_for_large_x
import Theorems.hex_97.hex_5b.Thm_Formalism_MainNotions_flipTwoThree_le_rpow_for_large_x
import Theorems.hex_09.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_index_scalar_multiple_eq
import Theorems.hex_5f.hex_79.Thm_Formalism_MainNotions_flipTwoThree_size_bounds_of_scale
import Theorems.hex_48.hex_6e.Thm_Formalism_MainNotions_flipTwoThree_cyl_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
private theorem seven_log_le_L_of_power_bound (s : Scale) (h : s.x ^ 14 ≤ s.X') : 7 * Real.log s.x ≤ s.L := by
  have hx1 : 1 < s.x := s.one_lt_alt
  have hx0 : 0 < s.x := by linarith
  have hlog : 0 < Real.log s.x := Real.log_pos hx1
  have h14 : 14 * Real.log s.x ≤ s.x ^ (s.eps / 3) := by
    have := Real.log_le_log (pow_pos hx0 14) h
    rw [Real.log_pow, Scale.X', Real.log_exp] at this
    push_cast at this
    linarith
  have hle : s.x ^ (s.eps / 3) ≤ s.x ^ s.eps :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [s.eps_pos])
  rw [Scale.L]
  linarith
end Formalism.MainNotions.flipTwoThree
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (hT : ∃ Cc x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
      Real.log (((Fm.D x i).mem u).A.T : ℝ) ≤ Cc * (Fm.D x i).R.m * (Fm.L x i).sc.L)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) :
    ∃ Cn₀ : ℝ, ∀ Cn ≥ Cn₀, ∀ cL ≥ (3 : ℝ), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      (∀ u, Nums (Fm.D x i) (Tu (Fm.D x i) u) ((Fm.D x i).host.g 0) ((Fm.D x i).host.g 1) Cn (Fm.L x i).sc.x
        (Fm.L x i).sc.b (cL * (Fm.L x i).sc.L) (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) ∧
      (∀ u, Wts (Fm.D x i) u Cn (Fm.L x i).sc.x (Fm.L x i).sc.b (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) := by
  have heps : 0 < eps := by
    obtain ⟨i0⟩ := Fm.Ix_zero
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨Cc, xT, hT⟩ := hT
  obtain ⟨xD, hDl⟩ := hDl
  obtain ⟨xA, hA⟩ := pow_le_exp_rpow_for_large_x 14 (eps / 3) (by positivity)
  refine ⟨max (max 3 (max Cc 0)) (Fm.PK.getD 19 0 + 1), fun Cn hCn cL hcL => ?_⟩
  have hCn3 : 3 ≤ Cn := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCn
  have hCnc : max Cc 0 ≤ Cn := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCn
  have hCnY : Fm.PK.getD 19 0 + 1 ≤ Cn := le_trans (le_max_right _ _) hCn
  obtain ⟨xK, hK⟩ := le_rpow_for_large_x ((2 : ℝ) / 5) (by norm_num) (cL + max Cc 0 + 6 * Cn + 9)
  refine ⟨max (max xT xD) (max (max xA xK) (max 4 (Fm.x1 + 1))), fun x hx i => ?_⟩
  have hxT : xT ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxD : xD ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxA : xA ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxK : xK ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
    linarith
  have hsx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hse : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have hX : (Fm.L x i).sc.x ^ 14 ≤ (Fm.L x i).sc.X' := by
    unfold Scale.X'
    rw [hsx, hse]
    exact hA x hxA
  have hx4' : 4 ≤ (Fm.L x i).sc.x := by rw [hsx]; exact hx4
  obtain ⟨c1, -⟩ := index_scalar_multiple_eq _ hX
  have c2 := seven_log_le_L_of_power_bound _ hX
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := size_bounds_of_scale (Fm.L x i) (Fm.sizes x hx1 i) hx4'
  have hKm : cL + max Cc 0 + 6 * Cn + 9 ≤ ((Fm.D x i).R.m : ℝ) := by
    refine le_trans ?_ z1
    rw [hsx]
    exact hK x hxK
  refine ⟨fun u => ?_, fun u => wts_of_params (Fm.params x hx1 i) Cn hCn3 hx4' c1 u⟩
  refine nums_of_params (Fm.params x hx1 i) Cn cL (max Cc 0) hcL (le_max_right _ _) (by linarith) hCnc
    (by rw [cyl_eq]; exact hCnY) hx4' c1 c2 z3 z4 z5 z6 (rdE_le _) (hDl x hxD i) (le_trans z2 z1) hKm u ?_
  refine le_trans (hT x hxT i u) ?_
  have hL0 : 0 ≤ (Fm.L x i).sc.L := Real.rpow_nonneg (le_trans zero_le_one (Fm.L x i).sc.one_lt_alt.le) _
  have hm0 : 0 ≤ ((Fm.D x i).R.m : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0) hL0
end Formalism.MainNotions.flipTwoThree
