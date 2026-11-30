-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.DeltaValuation.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:40:32.099154+00:00
-- url     : https://prove2.me/submissions/62d17079-94bb-4703-b479-478725f2321d

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Theorems.hex_17.hex_97.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_unit_add
import Theorems.hex_1d.hex_38.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_nonunit_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
open Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
theorem _root_.solution {l : ℕ} (hp : l.Prime) (hl : ¬ IsUnit (l : O)) (x : O) (s : ℕ) (hs : 1 ≤ s)
    (hs2 : l = 2 → 2 ≤ s) (h : ∃ y : Oˣ, x - 1 = (l : O) ^ s * y) :
    ∃ y : Oˣ, x ^ l - 1 = (l : O) ^ (s + 1) * y := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hx : x = 1 + (l : O) * ((l : O) ^ s' * y) := by
    have : x = 1 + (x - 1) := by ring
    rw [this, hy]; ring
  have hsum : ∃ w : Oˣ, ∑ i ∈ range l, x ^ i = (l : O) * w := by
    by_cases h2 : l = 2
    · subst h2
      obtain ⟨s'', rfl⟩ : ∃ s'', s' = s'' + 1 := ⟨s' - 1, by have := hs2 rfl; omega⟩
      have hu : IsUnit (1 + ((2 : ℕ) : O) * (((2 : ℕ) : O) ^ s'' * y)) :=
        unit_add isUnit_one (nonunit_mul hl _)
      refine ⟨hu.unit, ?_⟩
      rw [IsUnit.unit_spec, Finset.sum_range_succ, Finset.sum_range_one, hx]
      push_cast
      ring
    · have hodd : Odd l := hp.odd_of_ne_two h2
      obtain ⟨c, hc⟩ := odd_sq_dvd_geom_sum₂_sub (R := O) (a := 1) (b := (l : O) ^ s' * y) hodd
      have hu : IsUnit (1 + (l : O) * c) := unit_add isUnit_one (nonunit_mul hl _)
      refine ⟨hu.unit, ?_⟩
      rw [IsUnit.unit_spec]
      simp only [one_pow, mul_one] at hc
      rw [← hx] at hc
      have : ∑ i ∈ range l, x ^ i = (l : O) + (l : O) ^ 2 * c := by rw [← hc]; ring
      rw [this]; ring
  obtain ⟨w, hw⟩ := hsum
  refine ⟨y * w, ?_⟩
  rw [← mul_geom_sum, hy, hw]
  push_cast
  ring
end Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
