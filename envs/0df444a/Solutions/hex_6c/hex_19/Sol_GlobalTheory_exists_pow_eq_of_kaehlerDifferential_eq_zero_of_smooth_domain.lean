-- Prove2me | solution 1 for GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:52.091787+00:00
-- url     : https://prove2.me/submissions/f54b302a-351d-46a6-b4ac-713a69ea2a4d

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroStatement
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo
import Theorems.hex_96.hex_56.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_atPrime_of_smooth
import Theorems.hex_3f.hex_51.Thm_P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (S : Type)
      [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S] (f : S),
      KaehlerDifferential.D k S f = 0 → ∃ h : S, h ^ p = f := by
  intro p hp k _ _ hk S _ _ _ _ f hf
  have hS : IsIntegrallyClosed S :=
    IsIntegrallyClosed.of_localization_maximal fun m _ _ =>
      (isDomain_and_isIntegrallyClosed_atPrime_of_smooth k m _).2
  have hK : KaehlerDifferential.D k (FractionRing S) (algebraMap S (FractionRing S) f) = 0 := by
    rw [← KaehlerDifferential.map_D k k S (FractionRing S) f, hf, map_zero]
  obtain ⟨h, hh⟩ := GlobalTheory.T.exists_pow_eq_of_kaehler_D_eq_zero' p k hk (FractionRing S) _ hK
  have hint : IsIntegral S h :=
    IsIntegral.of_pow hp.out.pos (by rw [hh]; exact isIntegral_algebraMap)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨y, IsFractionRing.injective S (FractionRing S) ?_⟩
  rw [map_pow, hh]
end GlobalTheory
