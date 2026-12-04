-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.phiP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:57.278043+00:00
-- url     : https://prove2.me/submissions/0525bacc-9dba-4c62-9f5f-cf0e6aefecd8

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_ae.hex_25.Thm_Formalism_L2_FormalSeriesBounds_FunEq_mm_sum_pow
import Theorems.hex_00.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_ix_div
import Theorems.hex_d2.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_FunEq_ix_dvd
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_99.hex_53.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_int_mul
import Theorems.hex_39.hex_af.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_neg
import Theorems.hex_d5.hex_02.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sum
import Theorems.hex_27.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_zero
import Theorems.hex_22.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_coeff_frobTw
import Theorems.hex_a6.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_neg
import Theorems.hex_dc.hex_11.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_pow_frobTw
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (u : Fin dd → C) (hu : ∀ i, V.Ge 0 (u i)) (γ : Fin 2 × Fin dd →₀ ℕ) :
    V.MM (Phi V u (Y.B.ph2 ^ V.l) γ - coeff γ (frobTw V.l (Y.chartLinearTerm u))) := by
  have hl := V.l_prime
  have hP := MaximalIdealCongruence.mms_pow_frobTw (V := V) Y.intPh2
  have e1 : Phi V u (Y.B.ph2 ^ V.l) γ =
      ∑ i, u i ^ V.l * (coeff (ix i V.l γ) (Y.B.ph2 ^ V.l - frobTw V.l Y.B.ph2)) +
        ∑ i, u i ^ V.l * coeff (ix i V.l γ) (frobTw V.l Y.B.ph2) := by
    unfold Phi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub]; ring
  rw [e1, add_sub_assoc]
  refine GmExArith.mm_add (GmExArith.mm_sum fun i _ => GmExArith.mm_int_mul ((hu i).pow _) (hP _)) ?_
  rw [MaximalIdealCongruence.coeff_frobTw]
  by_cases hd : ∀ t, V.l ∣ γ t
  · rw [if_pos hd]
    have e2 : ∀ i, coeff (ix i V.l γ) (frobTw V.l Y.B.ph2) =
        (coeff ((γ.mapRange (fun n => n / V.l) (Nat.zero_div V.l)).mapDomain (up 2) +
          Finsupp.single ((0 : Fin 3), i) 1) Y.B.ph2) ^ V.l := by
      intro i
      rw [MaximalIdealCongruence.coeff_frobTw, if_pos ((ix_dvd i γ).2 hd), ix_div i γ V.l hl.pos]
    simp only [e2]
    set ν := γ.mapRange (fun n => n / V.l) (Nat.zero_div V.l) with hν
    have e3 : coeff ν (Y.chartLinearTerm u) = ∑ i, u i * coeff (ν.mapDomain (up 2) + Finsupp.single ((0 : Fin 3), i) 1) Y.B.ph2 :=
      rfl
    rw [e3]
    have e4 : ∑ i, u i ^ V.l * coeff (ν.mapDomain (up 2) + Finsupp.single ((0 : Fin 3), i) 1) Y.B.ph2 ^ V.l =
        ∑ i, (u i * coeff (ν.mapDomain (up 2) + Finsupp.single ((0 : Fin 3), i) 1) Y.B.ph2) ^ V.l :=
      Finset.sum_congr rfl fun i _ => (mul_pow _ _ _).symm
    rw [e4, ← neg_sub]
    exact GmExArith.mm_neg (mm_sum_pow _ _ fun i => (hu i).mul_int (Y.intPh2 _))
  · rw [if_neg hd, sub_zero]
    refine GmExArith.mm_sum fun i _ => ?_
    rw [MaximalIdealCongruence.coeff_frobTw, if_neg (fun h => hd ((ix_dvd i γ).1 h)), mul_zero]
    exact GmExArith.mm_zero
end Formalism.L2.FormalSeriesBounds.FunEq
