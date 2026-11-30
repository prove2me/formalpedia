-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.DT_sS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:26.543499+00:00
-- url     : https://prove2.me/submissions/5fadbcfe-de6a-48b6-99a9-d3a709b52cbf

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution (ζ : ℂ_[q]) (m : ℕ) :
    DT (sS ζ ^ m) = C (m : ℂ_[q]) * (sS ζ ^ (m - 1) + sS ζ ^ m) := by
  unfold DT
  rw [Derivation.leibniz_pow]
  have hd : derivative ℂ_[q] (sS ζ) = C ζ := by simp [sS]
  have h1 : (1 + X) * C ζ = sS ζ + 1 := by
    unfold sS
    ring
  rw [hd]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_natCast]
    rw [show (1 + X) * ((((m + 1 : ℕ) : ℂ_[q]⟦X⟧)) * (sS ζ ^ m * C ζ)) =
        ((m + 1 : ℕ) : ℂ_[q]⟦X⟧) * sS ζ ^ m * ((1 + X) * C ζ) by ring, h1, pow_succ]
    ring
end GlobalTheory.MomOne.Shift
