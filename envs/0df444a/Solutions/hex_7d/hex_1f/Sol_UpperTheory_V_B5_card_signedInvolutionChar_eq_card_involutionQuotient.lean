-- Prove2me | solution 1 for UpperTheory.V.B5.card_signedInvolutionChar_eq_card_involutionQuotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:57:45.550977+00:00
-- url     : https://prove2.me/submissions/63ecb264-ae99-44d5-ba9f-00de4cb8e8de

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_2c.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single



set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] {Γ : Type} [CommGroup Γ] [Finite Γ] [HasEnoughRootsOfUnity Ω (Monoid.exponent Γ)] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → Fintype.card (Ch Ω c ε) = Fintype.card (Qc c) := by
  intro Ω _ Γ _ _ _ c ε h2 hc hε
  classical
  have hne₀ : Nonempty (Ch Ω c ε) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hε with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨⟨1, by simp⟩⟩
    · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Γ Ω hc
      refine ⟨⟨φ, ?_⟩⟩
      have hsq : (φ c : Ω) * (φ c : Ω) = 1 := by
        rw [← Units.val_mul, ← map_mul, h2, map_one, Units.val_one]
      have hne : (φ c : Ω) ≠ 1 := fun h => hφ (Units.ext (by simpa using h))
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · simpa using h
  obtain ⟨χ₀⟩ := hne₀
  haveI : NeZero (Monoid.exponent Γ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity Ω (Monoid.exponent (Γ ⧸ Subgroup.zpowers c)) :=
    HasEnoughRootsOfUnity.of_dvd Ω (Group.exponent_quotient_dvd _)
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    Nat.card_congr ((chMul c ε χ₀).symm.trans (chOne c)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  rfl
end UpperTheory.V.B5
