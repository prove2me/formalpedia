-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.mulLFrob_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:09:41.278902+00:00
-- url     : https://prove2.me/submissions/1f6c401d-bbb4-4f0a-a5ab-759044f8b948

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_7f.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JF_int
import Theorems.hex_bc.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_int
import Theorems.hex_30.hex_77.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_jac_l
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_99.hex_53.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_int_mul
import Theorems.hex_a0.hex_69.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_l
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_mul_int
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_4d.hex_ce.Thm_P2M_Formalism_L2_FormalSeriesBounds_GmExArith_ge_intCast__7e225cd13305
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open MulLFrob MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : MulLFrobSt := by
  intro C _ _ V O _ _ dd Y k μ hμ
  obtain ⟨i, hi⟩ := hμ
  have hl := V.l_prime
  have hm0 : μ ((0 : Fin 1), i) ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  set ν := μ - Finsupp.single ((0 : Fin 1), i) 1 with hν
  have hνμ : ν + Finsupp.single ((0 : Fin 1), i) 1 = μ := by
    rw [hν]; refine tsub_add_cancel_of_le ?_
    rw [Finsupp.single_le_iff]; omega
  have hνi : ν ((0 : Fin 1), i) + 1 = μ ((0 : Fin 1), i) := by
    rw [← hνμ, Finsupp.add_apply, Finsupp.single_eq_same]
  have hJ := congrFun (congrFun (jac_l Y V.l) k) i
  have hc := congrArg (coeff ν) hJ
  simp only [Jac] at hc
  rw [coeff_pderiv, hνμ, Matrix.smul_apply, map_nsmul] at hc
  have hI : IntS V ((cmp (mulL Y.B.G.F V.l) (JF Y.B.G) * Jac Y.lg) k i) := by
    rw [Matrix.mul_apply]
    refine PartialDerivEval.intS_sum _ fun j _ => PartialDerivEval.intS_mul ?_ (JL_int Y j i)
    refine PartialDerivEval.intS_ev (PartialDerivEval.z0_1 _ (FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero Y.B.G V.l)) (fun k' j' => ?_) (JF_int Y k j)
    fin_cases k'
    exact FirstUnitSeriesIntegrality.mulL_int Y.B.G Y.intF V.l j'
  have hmm : V.MM (coeff μ (mulL Y.B.G.F V.l k) * ((ν ((0 : Fin 1), i) : C) + 1)) := by
    rw [hc, nsmul_eq_mul]
    exact GmExArith.mm_mul_int GmExArith.mm_l (hI ν)
  have hcop : IsCoprime ((V.l : ℕ) : ℤ) ((μ ((0 : Fin 1), i) : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hi)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : C) * (V.l : C) + (b : C) * ((μ ((0 : Fin 1), i) : ℕ) : C) = 1 := by
    have := congrArg (Int.cast : ℤ → C) hab
    push_cast at this
    exact this
  have hmC : ((ν ((0 : Fin 1), i) : C) + 1) = ((μ ((0 : Fin 1), i) : ℕ) : C) := by
    rw [← hνi]; push_cast; ring
  rw [hmC] at hmm

  have hcint : V.Ge 0 (coeff μ (mulL Y.B.G.F V.l k)) := FirstUnitSeriesIntegrality.mulL_int Y.B.G Y.intF V.l k μ
  have e : coeff μ (mulL Y.B.G.F V.l k) = (a : C) * ((V.l : C) * coeff μ (mulL Y.B.G.F V.l k)) +
      (b : C) * (coeff μ (mulL Y.B.G.F V.l k) * ((μ ((0 : Fin 1), i) : ℕ) : C)) := by
    linear_combination (coeff μ (mulL Y.B.G.F V.l k)) * hab'.symm
  rw [e]
  exact GmExArith.mm_add (GmExArith.mm_int_mul (GmExArith.ge_intCast' a) (GmExArith.mm_mul_int GmExArith.mm_l hcint))
    (GmExArith.mm_int_mul (GmExArith.ge_intCast' b) hmm)
end Formalism.L2.FormalSeriesBounds
