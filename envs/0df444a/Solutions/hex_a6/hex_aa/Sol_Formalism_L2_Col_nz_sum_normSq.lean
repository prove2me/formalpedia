-- Prove2me | solution 1 for Formalism.L2.Col.nz_sum_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:57.542632+00:00
-- url     : https://prove2.me/submissions/9bdb3e06-5c53-4e2d-8c63-30acf385b4cf

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {ι : Type} [Fintype ι]
    (x : ι → 𝓞 E) (h : ∑ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1) (φ : E →+* ℂ) :
    ∑ i, Complex.normSq (φ ((x i : 𝓞 E) : E)) = 1 := by
  have h1 := congrArg φ h
  rw [map_sum, map_one] at h1
  have h2 : ((∑ i, Complex.normSq (φ ((x i : 𝓞 E) : E)) : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hconj, Complex.normSq_eq_conj_mul_self]
  exact_mod_cast h2
end Formalism.L2.Col
