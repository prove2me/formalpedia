-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.coeff_triple_multiplication_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:21:53.690822+00:00
-- url     : https://prove2.me/submissions/a3da7fec-1f7b-43ea-922e-ee368f80bf46

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_25.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_FunEq_iterate_pderiv_triple_multiplication
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
private theorem coeff_iterate_pderiv_eq_coeff_add_single_mul_prod {σ : Type} (i : σ) (L : ℕ) : ∀ (f : MvPowerSeries σ C) (μ : σ →₀ ℕ),
    coeff μ ((pderiv C i)^[L] f) =
      coeff (μ + Finsupp.single i L) f * ∏ t ∈ Finset.range L, ((μ i : C) + t + 1) := by
  induction L with
  | zero =>
    intro f μ
    simp
  | succ L ih =>
    intro f μ
    rw [Function.iterate_succ_apply, ih, MvPowerSeries.coeff_pderiv, Finset.prod_range_succ]
    have e : μ + Finsupp.single i L + Finsupp.single i 1 = μ + Finsupp.single i (L + 1) := by
      rw [add_assoc, ← Finsupp.single_add]
    rw [e]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    ring
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (k i : Fin dd) (L : ℕ) :
    coeff (Finsupp.single ((0 : Fin 3), i) L) (m3 Y.B.G V.l k) =
      coeff (Finsupp.single ((0 : Fin 1), i) L) (mulL Y.B.G.F V.l k) := by
  have hz : Z0 (![(p3 0 : Pt C 3 dd)] : Fin 1 → Pt C 3 dd) := by
    intro j i
    fin_cases j
    simp [p3, pt]
  have h1 := coeff_iterate_pderiv_eq_coeff_add_single_mul_prod ((0 : Fin 3), i) L (m3 Y.B.G V.l k) 0
  have h2 := coeff_iterate_pderiv_eq_coeff_add_single_mul_prod ((0 : Fin 1), i) L (mulL Y.B.G.F V.l k) 0
  rw [iterate_pderiv_triple_multiplication] at h1
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero] at h1 h2
  have hP : ∏ t ∈ Finset.range L, ((t : C) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun t _ => Nat.cast_add_one_ne_zero t)
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, PartialDerivEval.constantCoeff_ev hz,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h2] at h1
  exact (mul_right_cancel₀ hP h1).symm
end Formalism.L2.FormalSeriesBounds.FunEq
