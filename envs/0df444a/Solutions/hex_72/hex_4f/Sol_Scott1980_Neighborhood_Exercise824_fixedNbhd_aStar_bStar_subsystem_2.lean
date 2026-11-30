-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise824.fixedNbhd_aStar_bStar_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:22.051901+00:00
-- url     : https://prove2.me/submissions/e1d02234-2111-406b-a04c-f50a5f70b2df

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_55.hex_ba.Thm_Scott1980_Neighborhood_Exercise824_fst_mono
import Theorems.hex_99.hex_ea.Thm_Scott1980_Neighborhood_Exercise824_snd_mono
import Theorems.hex_39.hex_bd.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_aStar_bStar
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le
import Theorems.hex_0a.hex_44.Thm_Scott1980_Neighborhood_isFinitaryProjection_le_iff_fixedNbhd_subsystem
import Theorems.hex_4d.hex_08.Thm_Scott1980_Neighborhood_pair_le_pair_iff
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b))
    {a b : ApproximableMap E E} (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b)
    (hpreA : binOp s a b ≤ a) (hpreB : binOp t a b ≤ b) :
    fixedNbhd (aStar s t) ◁ fixedNbhd a ∧ fixedNbhd (bStar s t) ◁ fixedNbhd b := by
  have h1 : s.toElementMap (pair (toFilter a) (toFilter b)) ≤ toFilter a := by
    have hpreA' : toApproxMap (s.toElementMap (pair (toFilter a) (toFilter b))) ≤
        toApproxMap (toFilter a) := by
      show binOp s a b ≤ toApproxMap (toFilter a)
      rw [toApproxMap_toFilter]
      exact hpreA
    have hiff := (funSpaceEquiv E E).le_iff_le
      (x := s.toElementMap (pair (toFilter a) (toFilter b))) (y := toFilter a)
    rw [funSpaceEquiv_apply, funSpaceEquiv_apply] at hiff
    exact hiff.mp hpreA'
  have h2 : t.toElementMap (pair (toFilter a) (toFilter b)) ≤ toFilter b := by
    have hpreB' : toApproxMap (t.toElementMap (pair (toFilter a) (toFilter b))) ≤
        toApproxMap (toFilter b) := by
      show binOp t a b ≤ toApproxMap (toFilter b)
      rw [toApproxMap_toFilter]
      exact hpreB
    have hiff := (funSpaceEquiv E E).le_iff_le
      (x := t.toElementMap (pair (toFilter a) (toFilter b))) (y := toFilter b)
    rw [funSpaceEquiv_apply, funSpaceEquiv_apply] at hiff
    exact hiff.mp hpreB'
  have hle : (paired s t).toElementMap (pair (toFilter a) (toFilter b)) ≤
      pair (toFilter a) (toFilter b) := by
    rw [toElementMap_paired]
    exact pair_le_pair_iff.mpr ⟨h1, h2⟩
  have hfix : (paired s t).fixElement ≤ pair (toFilter a) (toFilter b) :=
    fixElement_le_of_toElementMap_le (paired s t) hle
  have hfstle : (paired s t).fixElement.fst ≤ toFilter a := by
    have := fst_mono hfix; rwa [fst_pair] at this
  have hsndle : (paired s t).fixElement.snd ≤ toFilter b := by
    have := snd_mono hfix; rwa [snd_pair] at this
  have hAle : aStar s t ≤ a := by
    show toApproxMap (paired s t).fixElement.fst ≤ a
    rw [← toApproxMap_toFilter a]
    exact toApproxMap_monotone hfstle
  have hBle : bStar s t ≤ b := by
    show toApproxMap (paired s t).fixElement.snd ≤ b
    rw [← toApproxMap_toFilter b]
    exact toApproxMap_monotone hsndle
  obtain ⟨hFinA, hFinB⟩ := isFinitaryProjection_aStar_bStar s t hst
  exact ⟨(isFinitaryProjection_le_iff_fixedNbhd_subsystem hFinA ha).mp hAle,
    (isFinitaryProjection_le_iff_fixedNbhd_subsystem hFinB hb).mp hBle⟩
end Scott1980.Neighborhood.Exercise824
