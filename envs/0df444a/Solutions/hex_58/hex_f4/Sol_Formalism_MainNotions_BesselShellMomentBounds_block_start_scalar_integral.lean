-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.block_start_scalar_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:28.414005+00:00
-- url     : https://prove2.me/submissions/6420d6c8-41b1-4285-aa30-021ac51ae7d0

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_8f.hex_88.Thm_Formalism_MainNotions_BesselShellMomentBounds_toT_ne
import Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq
import Theorems.hex_b7.hex_73.Thm_Formalism_MainNotions_BesselShellMomentBounds_leadMinorK_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_06.hex_1d.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_integral_evaluation_fourth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (T T' : ℕ) (γ : Point D.host.E (D.R.rS + 1)) (h : IsBPt D T T' γ)
    (a : ℕ) (ha : a < γ.1.length) :
    IsIntegral ℤ (leadMinorK (ptMat γ) (pS γ.1 a) ((toComp γ).sizeUpTo_le a) * (γ.1[a]).1) := by
  obtain ⟨⟨Z, hZ, L, U, hL, hU, rfl⟩, -⟩ := h
  have key := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.integral_evaluation_fourth D.host.E (integralClosure ℤ D.host.E).toSubring (D.R.rS + 1) (toComp γ) (toT γ)
    (toT_ne γ) L U ⟨fun i => (hL i i).2 rfl, fun i j hij => (hL i j).1 hij⟩
    ⟨fun i => (hU i i).2 rfl, fun i j hij => (hU i j).1 hij⟩
    (by intro i j; rw [← ptMat_eq]; exact hZ i j)
  have := key.2 ⟨a, by rw [toComp_length]; exact ha⟩
  have e : leadMinorK (ptMat γ) (pS γ.1 a) ((toComp γ).sizeUpTo_le a) =
      leadingPrincipalMinor (blockAntidiagonalMatrix (toComp γ) (toT γ)) ((toComp γ).sizeUpTo a) := by
    rw [leadMinorK_eq (ptMat γ) (pS γ.1 a) ((toComp γ).sizeUpTo_le a), ptMat_eq]
    rfl
  rw [e]
  exact this
end Formalism.MainNotions.BesselShellMomentBounds
