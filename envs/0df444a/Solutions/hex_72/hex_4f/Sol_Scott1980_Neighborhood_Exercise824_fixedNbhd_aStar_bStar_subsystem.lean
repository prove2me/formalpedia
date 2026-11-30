-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.fixedNbhd_aStar_bStar_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:04.027379+00:00
-- url     : https://prove2.me/submissions/b2c74347-46be-4b94-a311-ffaa0bab0ed6

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_39.hex_bd.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_aStar_bStar
import Theorems.hex_0a.hex_44.Thm_Scott1980_Neighborhood_isFinitaryProjection_le_iff_fixedNbhd_subsystem
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b))
    {a b : ApproximableMap E E} (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b)
    (hpreA : binOp s a b ≤ a) (hpreB : binOp t a b ≤ b) :
    fixedNbhd (aStar s t) ◁ fixedNbhd a ∧ fixedNbhd (bStar s t) ◁ fixedNbhd b := by
  obtain ⟨ha', hb'⟩ := isFinitaryProjection_aStar_bStar s t hst
  rw [← isFinitaryProjection_le_iff_fixedNbhd_subsystem ha' ha,
    ← isFinitaryProjection_le_iff_fixedNbhd_subsystem hb' hb]
  have hs : s.toElementMap (pair (toFilter a) (toFilter b)) ≤ toFilter a := by
    have h1 : funSpaceEquiv E E (s.toElementMap (pair (toFilter a) (toFilter b))) ≤
        funSpaceEquiv E E (toFilter a) := by
      rw [funSpaceEquiv_apply, show funSpaceEquiv E E (toFilter a) = a from
        (funSpaceEquiv E E).apply_symm_apply a]
      exact hpreA
    exact (funSpaceEquiv E E).map_rel_iff.mp h1
  have ht : t.toElementMap (pair (toFilter a) (toFilter b)) ≤ toFilter b := by
    have h1 : funSpaceEquiv E E (t.toElementMap (pair (toFilter a) (toFilter b))) ≤
        funSpaceEquiv E E (toFilter b) := by
      rw [funSpaceEquiv_apply, show funSpaceEquiv E E (toFilter b) = b from
        (funSpaceEquiv E E).apply_symm_apply b]
      exact hpreB
    exact (funSpaceEquiv E E).map_rel_iff.mp h1
  have hp : (paired s t).toElementMap (pair (toFilter a) (toFilter b)) ≤
      pair (toFilter a) (toFilter b) := by
    rw [toElementMap_paired]
    exact (prodEquiv (funSpace E E) (funSpace E E)).map_rel_iff.mp (by simpa using And.intro hs ht)
  have hfix := fixElement_le_of_toElementMap_le (paired s t) hp
  have hpair := (prodEquiv (funSpace E E) (funSpace E E)).monotone hfix
  simp only [prodEquiv_apply, fst_pair, snd_pair] at hpair
  refine ⟨?_, ?_⟩
  · rw [← (funSpaceEquiv E E).apply_symm_apply a]
    exact (funSpaceEquiv E E).monotone hpair.1
  · rw [← (funSpaceEquiv E E).apply_symm_apply b]
    exact (funSpaceEquiv E E).monotone hpair.2
