-- Prove2me | solution 1 for PI.RootUnitModP.W.prime_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:51.909691+00:00
-- url     : https://prove2.me/submissions/7ebe5b68-d0f7-4325-8c29-d6625245f6c9

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain
namespace PI.RootUnitModP.W
theorem _root_.solution {R : Type*} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpP : (p : R) ∈ P) (hqP : (q : R) ∈ P) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have hZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, b, hab⟩ := hZ
  have h1 : ((a : R) * (p : R) + (b : R) * (q : R)) = 1 := by
    have := congrArg (Int.cast : ℤ → R) hab
    push_cast at this
    exact this
  apply hP
  rw [Ideal.eq_top_iff_one, ← h1]
  exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)
end PI.RootUnitModP.W
