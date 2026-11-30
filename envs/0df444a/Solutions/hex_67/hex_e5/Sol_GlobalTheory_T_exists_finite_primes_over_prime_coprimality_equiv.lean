-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_primes_over_prime_coprimality_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:44.732916+00:00
-- url     : https://prove2.me/submissions/8cb3a05a-908e-4754-a47b-92e76caae283

import Mathlib
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquiv
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquivStatement
import Theorems.hex_3d.hex_86.Thm_GlobalTheory_PrimesOverL_primes_over_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (l : ℕ), l.Prime →
    ∃ P : Finset (Ideal (𝓞 F)), (∀ 𝔭 ∈ P, 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ l ∣ Ideal.absNorm 𝔭) ∧
      ∀ I : Ideal (𝓞 F), CoprimeTo F (∏ 𝔭 ∈ P, 𝔭) I ↔ CoprimeTo F (Ideal.span {(l : 𝓞 F)}) I := by
  first | exact @GlobalTheory.PrimesOverL.primes_over_l | exact GlobalTheory.PrimesOverL.primes_over_l | (intros; apply GlobalTheory.PrimesOverL.primes_over_l <;> assumption)
end _root_.GlobalTheory.T
