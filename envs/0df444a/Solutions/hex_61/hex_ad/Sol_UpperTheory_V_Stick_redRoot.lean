-- Prove2me | solution 1 for UpperTheory.V.Stick.redRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:58.448589+00:00
-- url     : https://prove2.me/submissions/289b295f-e3ba-41b9-b5b4-13051586d451

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_RedRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] (π : R →+* ZMod p) (M : ℕ) (ζ : R),
    p.Coprime M → IsPrimitiveRoot ζ M → IsPrimitiveRoot (π ζ) M ∧ M ∣ p - 1 := by
  intro R _ _ p hp π M ζ hcop hζ
  have hpp : p.Prime := hp.out
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · exact absurd (Nat.coprime_zero_right p |>.mp hcop) hpp.one_lt.ne'
    · exact h
  have hne : NeZero (M : ZMod p) := by
    refine ⟨fun h => ?_⟩
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop h)
  have hroot : (Polynomial.cyclotomic M R).IsRoot ζ := hζ.isRoot_cyclotomic hM
  have hroot' : (Polynomial.cyclotomic M (ZMod p)).IsRoot (π ζ) := by
    rw [← Polynomial.map_cyclotomic M π]
    exact hroot.map
  have hprim : IsPrimitiveRoot (π ζ) M := (Polynomial.isRoot_cyclotomic_iff).mp hroot'
  refine ⟨hprim, hprim.dvd_of_pow_eq_one _ ?_⟩
  exact ZMod.pow_card_sub_one_eq_one (hprim.ne_zero hM.ne')
end UpperTheory.V.Stick
