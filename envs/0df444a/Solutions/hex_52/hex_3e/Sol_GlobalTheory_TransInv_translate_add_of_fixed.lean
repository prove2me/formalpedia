-- Prove2me | solution 1 for GlobalTheory.TransInv.translate_add_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:35:28.532299+00:00
-- url     : https://prove2.me/submissions/3276b746-8d71-4c36-b7d4-574e108ed3d1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImConjMulEqIntMulArea
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TransInv
namespace GlobalTheory.TransInv
theorem _root_.solution {Λ : AddSubgroup ℂ} (hA : area Λ ≠ 0) (G : ℂ → ℂ) (x η : ℂ) (k : ℤ)
    (hη : ∀ z, U1 Λ η G z = G z) (hk : ((starRingEnd ℂ) η * x).im = 2 * k * area Λ) :
    U1 Λ (x + η) G = U1 Λ x G := by
  funext z
  have h := hη (z + x)
  have hA' : (area Λ : ℂ) ≠ 0 := by exact_mod_cast hA
  have hs := Complex.sub_conj ((starRingEnd ℂ) η * x)
  rw [hk, map_mul, Complex.conj_conj] at hs
  push_cast at hs
  unfold U1 at h ⊢
  rw [← h, mul_assoc (G (z + x + η)), ← Complex.exp_add, ← add_assoc]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [map_add]
  field_simp
  linear_combination hs
end GlobalTheory.TransInv
