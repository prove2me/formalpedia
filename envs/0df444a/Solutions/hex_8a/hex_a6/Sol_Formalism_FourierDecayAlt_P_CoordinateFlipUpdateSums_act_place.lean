-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums.act_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:37.337167+00:00
-- url     : https://prove2.me/submissions/1671a183-0e55-478b-94e2-3ab76ec7d351

import Definitions.hex_f5.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealWeightedForms
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_c5.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionUpdateSums
import Theorems.hex_69.hex_48.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_finset_fin_two_eq_cases
import Theorems.hex_44.hex_8c.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_sum_position
import Theorems.hex_15.hex_6e.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_update_zero_of
import Theorems.hex_0f.hex_4b.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_free_zero
import Theorems.hex_e9.hex_79.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_free_shift
import Theorems.hex_17.hex_d9.Thm_Formalism_FourierDecayAlt_P_Wd10_free_zero
import Theorems.hex_59.hex_82.Thm_Formalism_FourierDecayAlt_P_Wd11_free_zero
import Theorems.hex_c4.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd5_free_zero
import Theorems.hex_d3.hex_61.Thm_Formalism_FourierDecayAlt_P_Wd7_free_zero
import Theorems.hex_03.hex_0e.Thm_Formalism_FourierDecayAlt_P_Wd9_free_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities
open scoped Matrix
variable {A S V : Type} [Ring A] [Fintype S] [DecidableEq S] [AddCommGroup V] [Module A V]
namespace Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
theorem _root_.solution {a : S} {G : SlopeTestRemainingChoices S A} (hG : FreeOf a G) (X : Ix S → V)
    (hX : ∀ u, u a ≠ 0 → X u = 0) (C : Fin 2 → A) (z : Ix S) :
    act G (fun u => C (u a) • X (Function.update u a 0)) z =
      act G (C (z a) • X) (Function.update z a 0) := by
  unfold act
  conv_lhs => rw [sum_position a]
  conv_rhs => rw [sum_position a]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u a = 0
  · simp only [hu, if_true, Function.update_idem, update_zero_of a u hu, Function.update_self,
      Pi.smul_apply]
    have hX1 : X (Function.update u a 1) = 0 := hX _ (by simp)
    rw [hX1, smul_zero, smul_zero, add_zero]
    rcases finset_fin_two_eq_cases (z a) with hz | hz
    · rw [free_zero hG z (Function.update u a 1) (by simp [hz]), zero_smul, add_zero,
        update_zero_of a z hz, hz]
    · rw [free_zero hG z u (by simp [hz, hu]), zero_smul, zero_add, hz]
      have e := free_shift hG z u 1
      have hz1 : Function.update z a 1 = z := by rw [← hz]; exact Function.update_eq_self a z
      rw [hz1] at e
      rw [e, update_zero_of a u hu]
  · simp [hu]
end Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
