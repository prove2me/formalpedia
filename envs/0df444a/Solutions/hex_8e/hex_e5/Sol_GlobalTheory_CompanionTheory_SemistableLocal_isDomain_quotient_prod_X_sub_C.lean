-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SemistableLocal.isDomain_quotient_prod_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:47.626271+00:00
-- url     : https://prove2.me/submissions/fee13f33-c2ff-4559-9571-f2fe3d740272

import Mathlib
import Definitions.hex_d4.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomain
import Theorems.hex_96.hex_ad.Thm_GlobalTheory_CompanionTheory_SemistableLocal_irreducible_prod_X_sub_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemistableLocal
namespace GlobalTheory.CompanionTheory.SemistableLocal
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
      ∀ (m r : ℕ), 1 ≤ r → r ≤ m →
        IsDomain (MvPolynomial (Fin m) O ⧸ Ideal.span
          {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) -
            MvPolynomial.C ϖ}) := by
  intro O _ _ _ ϖ hϖ m r hr hrm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hirr := irreducible_prod_X_sub_C O ϖ hϖ m' r hr
  haveI : UniqueFactorizationMonoid (MvPolynomial (Fin (m' + 1)) O) :=
    MvPolynomial.uniqueFactorizationMonoid _
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  haveI := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact Ideal.Quotient.isDomain _
end GlobalTheory.CompanionTheory.SemistableLocal
