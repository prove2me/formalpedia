-- Prove2me | solution 1 for GlobalTheory.HTW.InertWord.inert_nothree_nonthick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:25:44.291421+00:00
-- url     : https://prove2.me/submissions/420f8bb6-c4c3-45ff-ada9-7cfca0a3d271

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_7e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexConjugationOrbitOneRealPlaceStatement
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostTwoThickInWindowLongOrbitStatement
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostOneStatement
import Definitions.hex_ce.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicitStatement
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbitStatement
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThick
import Theorems.hex_ad.hex_d0.Thm_GlobalTheory_T_atMostOneThick_short_orbit
import Theorems.hex_22.hex_0d.Thm_GlobalTheory_T_atMostTwoThick_in_window_long_orbit
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_T_complexConjugation_orbit_one_realPlace
import Theorems.hex_83.hex_91.Thm_GlobalTheory_T_cyclicWord_noThreeMarked_of_atMostOne
import Theorems.hex_b4.hex_cd.Thm_GlobalTheory_T_cyclicWord_noThreeMarked_of_atMostTwoInWindow
import Theorems.hex_78.hex_85.Thm_GlobalTheory_T_orderOf_eq_max_two_of_sign_neg_implicit
import Theorems.hex_c2.hex_82.Thm_UpperTheory_KStar_Words_placeOf_letter_succ_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.InertWord
namespace GlobalTheory.HTW.InertWord
theorem _root_.solution : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), 3 ≤ H.Lw → φ.1.2 = -1 →
    ¬ (φ = R.cc ∧ Thick H τ) →
    NoThree (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) ∧
      ∃ i : ZMod (orderOf φ), ¬ Thick H (letter τ φ i) := by
  intro R H τ φ hL hφ hnot
  have h2 : 2 ≤ orderOf φ := by
    rw [GlobalTheory.T.orderOf_eq_max_two_of_sign_neg_implicit φ hφ]
    exact Nat.le_of_dvd (Nat.lcm_pos two_pos (orderOf_pos _)) (Nat.dvd_lcm_left _ _)
  by_cases hc : φ = R.cc
  · have hτ : ¬ Thick H τ := fun h => hnot ⟨hc, h⟩
    subst hc
    have hno : ∀ i : ZMod (orderOf (R.cc)), ¬ Thick H (letter τ (R.cc) i) := by
      intro i h
      apply hτ
      have := (GlobalTheory.T.complexConjugation_orbit_one_realPlace τ).2 i
      unfold Thick at h ⊢
      rw [this] at h
      exact h
    exact GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostOne _ h2 (fun a b ha _ => absurd ha (hno a))
  · by_cases hlen : 4 * H.Lw < orderOf φ.2
    · exact GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostTwoInWindow _ H.Lw hL (GlobalTheory.T.atMostTwoThick_in_window_long_orbit H τ φ hlen)
    · have h1 : φ ≠ 1 := by
        rintro rfl
        exact absurd (show (1 : ℤˣ) = -1 from hφ) (by decide)
      have adj : ∀ i : ZMod (orderOf φ), ¬ (Thick H (letter τ φ i) ∧ Thick H (letter τ φ (i + 1))) := fun i h =>
        UpperTheory.KStar.Words.placeOf_letter_succ_ne τ φ h1 hc i
          (GlobalTheory.T.atMostOneThick_short_orbit H τ φ (not_lt.mp hlen) (i + 1) i h.2 h.1)
      refine ⟨fun i h => adj i ⟨h.1, h.2.1⟩, ?_⟩
      by_contra hall
      have hall' : ∀ i, Thick H (letter τ φ i) := fun i => by_contra fun hi => hall ⟨i, hi⟩
      exact adj 0 ⟨hall' 0, hall' (0 + 1)⟩
end GlobalTheory.HTW.InertWord
