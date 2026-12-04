-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_strictHenselian_absolutely_closed_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:54.911367+00:00
-- url     : https://prove2.me/submissions/1ffcd5fc-6712-4328-8eab-b99c7689cf20

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Theorems.hex_88.hex_5e.Thm_Formalism_MainNotions_Inhab_tnorm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h : RayPrimes) {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1)) (N : ℕ) :
    ∃ T : ℕ, N < T ∧ T.Prime ∧ ∀ (u0 : (Rt s).A) (T' Lw : ℕ), TNorm (hostOf A u0 T' Lw) T := by
  have hM : 0 < 2 ^ (2 + 2) * A.q * A.d * (A.g0 * A.g1) ^ 2 := by
    have := A.hyp.1.pos; have := A.hyp.2.1.pos; have := A.first_prime_isPrime.pos; have := A.second_prime_isPrime.pos
    positivity
  obtain ⟨x, y, T, hN, hp, hT⟩ := h A.d _ N A.hyp.2.1 hM
  exact ⟨T, hN, hp, fun u0 T' Lw => tnorm_of (hostOf A u0 T' Lw) x y T _ hT rfl⟩
end Formalism.MainNotions.Inhab
