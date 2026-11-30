-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.xi_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:15.317918+00:00
-- url     : https://prove2.me/submissions/4fa8a704-81c8-4298-88ec-a68120b2f1c7

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (f k s : ℕ) (hs : 2 ≤ s) (hk : 1 ≤ k) (C : ℝ) (hC : 408 ≤ C) :
    Real.exp (0.72 * f) * 17 ^ f * Real.sqrt (k / (2 * Real.pi)) ^ f * Real.pi ^ ((s - 2) * (k - s - 2) * f) ≤
      C ^ (s * k * f) := by
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : k ≤ s * k := by nlinarith
  have ha : (s - 2) * (k - s - 2) ≤ s * k :=
    Nat.mul_le_mul (Nat.sub_le s 2) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hexp : Real.exp 0.72 ≤ 3 := by
    have h2 : Real.exp 0.72 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith [Real.exp_one_lt_d9]
  have hsq : Real.sqrt (k / (2 * Real.pi)) ≤ ((s * k : ℕ) : ℝ) := by
    have h1 : (k : ℝ) / (2 * Real.pi) ≤ (k : ℝ) ^ 2 :=
      (div_le_self (by positivity) (by linarith)).trans (by nlinarith)
    have h3 : ((k : ℕ) : ℝ) ≤ ((s * k : ℕ) : ℝ) := by exact_mod_cast hkn
    calc Real.sqrt (k / (2 * Real.pi)) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = k := Real.sqrt_sq (by positivity)
      _ ≤ _ := h3
  have hpa : Real.pi ^ ((s - 2) * (k - s - 2)) ≤ (4 : ℝ) ^ (s * k) :=
    (pow_le_pow_right₀ hpi1 ha).trans (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four _)
  have key : ∀ m : ℕ, 1 ≤ m → (3 : ℝ) * 17 * (m : ℝ) * 4 ^ m ≤ 408 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [pow_succ (4 : ℝ) m, pow_succ (408 : ℝ) m]
      push_cast
      nlinarith [ih, h4, mul_nonneg (sub_nonneg.mpr hmR) h4]
  have hbase : Real.exp 0.72 * 17 * Real.sqrt (k / (2 * Real.pi)) * Real.pi ^ ((s - 2) * (k - s - 2)) ≤
      C ^ (s * k) := by
    calc Real.exp 0.72 * 17 * Real.sqrt (k / (2 * Real.pi)) * Real.pi ^ ((s - 2) * (k - s - 2))
        ≤ 3 * 17 * ((s * k : ℕ) : ℝ) * (4 : ℝ) ^ (s * k) := by gcongr
      _ ≤ (408 : ℝ) ^ (s * k) := key _ (le_trans hk hkn)
      _ ≤ C ^ (s * k) := pow_le_pow_left₀ (by norm_num) hC _
  have hL : Real.exp (0.72 * f) * 17 ^ f * Real.sqrt (k / (2 * Real.pi)) ^ f *
      Real.pi ^ ((s - 2) * (k - s - 2) * f) =
      (Real.exp 0.72 * 17 * Real.sqrt (k / (2 * Real.pi)) * Real.pi ^ ((s - 2) * (k - s - 2))) ^ f := by
    rw [mul_comm (0.72 : ℝ), Real.exp_nat_mul, pow_mul, mul_pow, mul_pow, mul_pow]
  rw [hL, pow_mul C (s * k) f]
  exact pow_le_pow_left₀ (by positivity) hbase f
end Formalism.MainNotions.BridgeLemma
