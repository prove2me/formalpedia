-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:36.543887+00:00
-- url     : https://prove2.me/submissions/14cb34c1-e128-466f-93da-9b618308b88a

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_57.hex_c1.Thm_GroundTheory_Arith_Abelian_equation_residue
import Theorems.hex_6c.hex_d9.Thm_GroundTheory_Arith_Abelian_knBound_one
import Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : ¬π ∣ W.Δ) : KNBound K W 1 := by
  refine knBound_one K W fun P => ?_
  by_contra hP
  obtain ⟨x, y, h, -, hs⟩ := (notMem_E0Set_iff K W P).1 hP
  have he := equation_residue W (equation_of_map K W h.1)
  haveI : (W.map (residue 𝒪)).IsElliptic := by
    rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero, Ne, ← dvd_iff_residue_eq_zero hπ]
    exact hΔ
  exact hs ((equation_iff_nonsingular (W := W.map (residue 𝒪))).1 he)
end GroundTheory.Arith.Abelian
