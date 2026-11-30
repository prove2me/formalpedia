-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_norm_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:21:04.929159+00:00
-- url     : https://prove2.me/submissions/10cc94b1-253c-4987-9807-51e376e4868c

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {K : Type} [Field K] [NumberField K] (β : K) (hβ : β ≠ 0)
    (htr : ∀ a : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (β * (a : K)) = (n : ℚ)) :
    1 ≤ |Algebra.norm ℚ β| * |(discr K : ℚ)| := by
  classical
  have hmem : β ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0)]
    intro a ha
    obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := htr a'
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact hn.symm⟩
  have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) β ≤
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    (FractionalIdeal.spanSingleton_le_iff_mem).2 hmem
  have hd0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hle1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) β *
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≤ 1 := by
    rw [coeIdeal_differentIdeal ℤ ℚ]
    calc _ ≤ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹ :=
          mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hd0
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle1
  have hJ0 : J ≠ ⊥ := by
    intro h
    rw [h, FractionalIdeal.coeIdeal_bot] at hJ
    have := mul_eq_zero.1 hJ.symm
    rcases this with h1 | h1
    · exact hβ (FractionalIdeal.spanSingleton_eq_zero_iff.1 h1)
    · exact differentIdeal_ne_bot ((FractionalIdeal.coeIdeal_eq_zero (K := K)).1 h1)
  have habs := congrArg FractionalIdeal.absNorm hJ
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.absNorm_span_singleton, NumberField.absNorm_differentIdeal (K := K)] at habs
  have hJ1 : (1 : ℚ) ≤ (Ideal.absNorm J : ℚ) := by
    have : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero fun h => hJ0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  rw [habs] at hJ1
  have e : (((discr K).natAbs : ℕ) : ℚ) = |(discr K : ℚ)| := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  rwa [e] at hJ1
end Formalism.MainNotions.flipTwoThree
