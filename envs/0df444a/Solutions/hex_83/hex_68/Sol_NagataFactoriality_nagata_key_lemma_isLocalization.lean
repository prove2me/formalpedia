-- Prove2me | solution 1 for NagataFactoriality.nagata_key_lemma_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:01:37.125731+00:00
-- url     : https://prove2.me/submissions/eb6c6222-5c7f-4164-991b-111df412012f

import Definitions.hex_dc.hex_21.Def_NagataFactoriality_Localization_Properties
import Definitions.hex_b1.hex_ed.Def_NagataFactoriality_Localization_IsLocalization
import Definitions.hex_38.hex_4e.Def_NagataFactoriality_Basic_UFD
import Definitions.hex_05.hex_74.Def_NagataFactoriality_Nagata_Lemmas
import Theorems.hex_7c.hex_24.Thm_NagataFactoriality_prime_of_irreducible_of_dvd_mem
import Theorems.hex_72.hex_c0.Thm_NagataFactoriality_localization_irreducible_of_irreducible_isLocalization
import Theorems.hex_7f.hex_bf.Thm_NagataFactoriality_prime_of_localization_prime_isLocalization

set_option autoImplicit false
open NagataFactoriality
namespace NagataFactoriality
theorem _root_.solution {α β : Type*}
    [CommRing α] [IsDomain α] {S : Submonoid α} [CommRing β] [Algebra α β] [IsDomain β]
    [_root_.IsLocalization S β] (hS : ∀ s ∈ S, Prime s ∨ IsUnit s)
    [UniqueFactorizationMonoid β] {p : α} (hp : Irreducible p) : Prime p := by
  letI : Fact ((0 : α) ∉ S) := submonoidZeroNotMemFact hS
  by_cases hmem : ∃ s : α, s ∈ S ∧ p ∣ s
  · rcases hmem with ⟨s, hs, hdiv⟩
    exact prime_of_irreducible_of_dvd_mem hS hp hs hdiv
  · have havoid : Avoids S p := by
      intro s hs hdiv
      exact hmem ⟨s, hs, hdiv⟩
    have hlocIrred : Irreducible (algebraMap α β p) :=
      localization_irreducible_of_irreducible_isLocalization
        (β := β) (S := S) hS hp havoid
    have hlocPrime : Prime (algebraMap α β p) :=
      (UniqueFactorizationMonoid.irreducible_iff_prime).mp hlocIrred
    exact prime_of_localization_prime_isLocalization
      (β := β) (S := S) hS hp havoid hlocPrime
end NagataFactoriality
