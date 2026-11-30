-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.funEq_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:50:22.014067+00:00
-- url     : https://prove2.me/submissions/1633653b-5aba-4630-80a0-bdaa472c89f2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Theorems.hex_c0.hex_9b.Thm_GlobalTheory_MomOne_FeUniq_intSer_C
import Theorems.hex_48.hex_07.Thm_GlobalTheory_MomOne_FeUniq_intSer_of_funEq
import Theorems.hex_0b.hex_d5.Thm_GlobalTheory_MomOne_FeUniq_constantCoeff_subst_eq
import Theorems.hex_60.hex_4f.Thm_GlobalTheory_MomOne_FeUniq_const_of_funEq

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (e : ℂ_[q]⟦X⟧) (m : ℕ), constantCoeff e = 0 → ‖coeff 1 e‖ = 1 → ‖(m : ℂ_[q])‖ < 1 → 2 ≤ m → (∀ ρ : ℂ_[q]⟦X⟧, ρ ≠ 0 → ρ.subst e = ρ ^ m → ∃ c : ℂ_[q], ρ = C c ∧ c ^ (m - 1) = 1) ∧ ∀ g ε : ℂ_[q]⟦X⟧, Bd 1 e → Bd 1 ε → constantCoeff g = 1 → g.subst e = g ^ m * ε → Bd 1 g := by
  intro q _ e m he0 he1 hm h2
  refine ⟨const_of_funEq e m he0 he1 hm h2, fun g ε he hε hg h => ?_⟩
  have hε0 : constantCoeff ε = 1 := by
    have h4 := congrArg constantCoeff h
    rw [constantCoeff_subst_eq he0, map_mul, map_pow, hg, one_pow, one_mul] at h4
    exact h4.symm
  have h1 : Bd 1 (1 : ℂ_[q]⟦X⟧) := by simpa using intSer_C (q := q) (c := 1) (by simp)
  exact intSer_of_funEq g e 1 ε m hg he he0 he1 hm h1 (by simp) hε hε0 (by rw [mul_one, h])
end GlobalTheory.MomOne.FeUniq
