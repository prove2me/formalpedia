-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.family_log_gamma_small_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:35.394102+00:00
-- url     : https://prove2.me/submissions/9376c1fe-50ed-48dd-807f-3243b4ef8d87

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LocBasisPlace
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_5d.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormOnePowerPrincipal_PowPrincipal
import Mathlib
import Definitions.hex_41.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemilocalBasis_IsPID
import Definitions.hex_b7.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalBasisAtPrime_Imports
import Definitions.hex_00.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4c.hex_1c.Thm_Formalism_MainNotions_ShortIntervalPrimes_fam_sizes
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : compactDualInputFamily Fm := by
  intro de hde
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i]
    exact (Fm.L 0 i).sc.eps_pos
  have hq0 : 0 ≤ |Fm.CGam| / de := div_nonneg (abs_nonneg _) hde.le
  refine ⟨max (Fm.x1 + 1) (|Fm.CGam| / de + 2), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith [Fm.one_lt_family_threshold]) (le_max_left _ _)
  intro x hx i u
  have hx1 : Fm.x1 < x := by
    have := (le_max_left (Fm.x1 + 1) (|Fm.CGam| / de + 2)).trans hx
    linarith
  have hxc : |Fm.CGam| / de + 2 ≤ x := (le_max_right _ _).trans hx
  have h1x : 1 ≤ x := by linarith
  have h0x : 0 < x := by linarith
  obtain ⟨-, ⟨-, hm⟩, ⟨hk, -⟩⟩ := fam_sizes Fm x hx1 i
  have hL : (Fm.L x i).sc.L = x ^ eps := by
    unfold Scale.L
    rw [Fm.L_x x i hx1, Fm.L_eps x i]
  rw [(Fm.L x i).Gam_eq u, Fm.CGam_eq x i, hL]
  set m : ℝ := ((Fm.D x i).R.m : ℝ) with hmdef
  set k : ℝ := ((Fm.D x i).R.k : ℝ) with hkdef
  set f : ℝ := ((Fm.D x i).R.f : ℝ) with hfdef
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have hk0 : 0 ≤ k := Nat.cast_nonneg _

  have hs : Real.sqrt (x * x ^ (-(eps / 8))) ≤ x ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    have : x ^ (-(eps / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
    nlinarith
  have hm' : m ≤ x ^ (eps / 100 + 1 / 2) := by
    rw [Real.rpow_add h0x]
    exact hm.trans (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg h0x.le _))
  have hm5 : m ^ 5 ≤ x ^ ((eps / 100 + 1 / 2) * 5) := by
    rw [Real.rpow_mul h0x.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hm0 hm' 5
  have hmL : m ^ 5 * x ^ eps * x ^ (2 : ℝ) ≤ k := by
    calc m ^ 5 * x ^ eps * x ^ (2 : ℝ)
        ≤ x ^ ((eps / 100 + 1 / 2) * 5) * x ^ eps * x ^ (2 : ℝ) := by
          gcongr
      _ = x ^ ((eps / 100 + 1 / 2) * 5 + eps + 2) := by
          rw [Real.rpow_add h0x, Real.rpow_add h0x]
      _ ≤ x ^ (9 / 2 + 10 * eps - eps / 100) :=
          Real.rpow_le_rpow_of_exponent_le h1x (by nlinarith)
      _ ≤ k := hk
  have hx2 : |Fm.CGam| ≤ de * x ^ (2 : ℝ) := by
    have h1 : |Fm.CGam| ≤ de * x := by
      have : |Fm.CGam| / de ≤ x := by linarith
      rwa [div_le_iff₀ hde, mul_comm] at this
    have h2 : x ≤ x ^ (2 : ℝ) := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hde.le)
  have hA : 0 ≤ m ^ 5 * x ^ eps := mul_nonneg (pow_nonneg hm0 5) (Real.rpow_nonneg h0x.le _)
  have key : Fm.CGam * (m ^ 5 * x ^ eps) ≤ de * k := by
    calc Fm.CGam * (m ^ 5 * x ^ eps) ≤ |Fm.CGam| * (m ^ 5 * x ^ eps) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hA
      _ ≤ de * x ^ (2 : ℝ) * (m ^ 5 * x ^ eps) := mul_le_mul_of_nonneg_right hx2 hA
      _ = de * (m ^ 5 * x ^ eps * x ^ (2 : ℝ)) := by ring
      _ ≤ de * k := mul_le_mul_of_nonneg_left hmL hde.le
  calc Fm.CGam * m ^ 5 * f * x ^ eps = Fm.CGam * (m ^ 5 * x ^ eps) * f := by ring
    _ ≤ de * k * f := mul_le_mul_of_nonneg_right key hf0
    _ = de * f * k := by ring
end Formalism.MainNotions.ShortIntervalPrimes
