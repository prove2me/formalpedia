-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:32.988831+00:00
-- url     : https://prove2.me/submissions/d5177b82-3195-4566-8f43-715c477dee95

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_3b.hex_42.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_coeff_suppProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (A : MvPolynomial σ R) :
    (suppProj R s A).support ⊆ A.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_suppProj] at hm
  rw [MvPolynomial.mem_support_iff]
  by_cases h : m ∈ s
  · rwa [if_pos h] at hm
  · rw [if_neg h] at hm
    exact absurd rfl hm
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
