-- Prove2me | solution 1 for RootFieldNumerics.pa_pderiv_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:14:35.648252+00:00
-- url     : https://prove2.me/submissions/ad35852b-a5d0-4d38-ae21-5d6bc7f52cff

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (τ σ : Ψ) (i : Fin N) (k : ℕ) :
    pderiv (σ, i) (pk τ k : RP Ψ N) = if σ = τ then C (k : ℝ) * X (τ, i) ^ (k - 1) else 0 := by
  classical
  unfold pk
  rw [map_sum]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i]
    · rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul,
        ← map_natCast C]
    · intro b _ hb
      rw [Derivation.leibniz_pow, pderiv_X_of_ne (by simp [hb]), smul_zero, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Derivation.leibniz_pow, pderiv_X_of_ne (by simp [Ne.symm h]), smul_zero, smul_zero]
end RootFieldNumerics
