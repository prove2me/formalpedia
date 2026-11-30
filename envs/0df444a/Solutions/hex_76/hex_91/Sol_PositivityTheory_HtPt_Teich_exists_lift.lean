-- Prove2me | solution 1 for PositivityTheory.HtPt.Teich.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:48:11.075129+00:00
-- url     : https://prove2.me/submissions/92e39dd3-6c68-404b-bd76-7cb11f305b09

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_52.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowEqSelf
import Theorems.hex_5e.hex_c8.Thm_PositivityTheory_HtPt_Teich_eq_of_pow_eq_self
import Theorems.hex_32.hex_ff.Thm_PositivityTheory_HtPt_Teich_card_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Teich
namespace PositivityTheory.HtPt.Teich
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {F : Type} [Field F]
    [Fintype F] (ζ : O) (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1))
    (σ : F →+* IsLocalRing.ResidueField O) (a : F) :
    ∃ x : O, x ^ Fintype.card F = x ∧ IsLocalRing.residue O x = σ a := by
  have hQ1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at hζ
  haveI : NeZero m := ⟨by omega⟩
  have hQres := PositivityTheory.HtPt.Teich.card_eq_zero (O := O) σ
  have hfix : ∀ k : ℕ, (ζ ^ k) ^ Fintype.card F = ζ ^ k := by
    intro k
    rw [hm, pow_succ, ← pow_mul, mul_comm k m, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hprim : IsPrimitiveRoot (IsLocalRing.residue O ζ) m := by
    refine ⟨?_, ?_⟩
    · rw [← map_pow, hζ.pow_eq_one, map_one]
    · intro l hl
      apply hζ.dvd_of_pow_eq_one
      apply PositivityTheory.HtPt.Teich.eq_of_pow_eq_self _ hQres (hfix l) (one_pow _)
      rw [map_pow, hl, map_one]
  by_cases ha : a = 0
  · refine ⟨0, zero_pow (by omega), ?_⟩
    rw [ha, map_zero, map_zero]
  · have hpow := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hm, Nat.add_sub_cancel] at hpow
    have h1 : (σ a) ^ m = 1 := by rw [← map_pow, hpow, map_one]
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one h1
    exact ⟨ζ ^ i, hfix i, by rw [map_pow, hi]⟩
end PositivityTheory.HtPt.Teich
