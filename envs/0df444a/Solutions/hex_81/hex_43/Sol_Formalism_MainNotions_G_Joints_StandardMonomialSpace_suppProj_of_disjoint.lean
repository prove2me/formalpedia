-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:10.226054+00:00
-- url     : https://prove2.me/submissions/fe22bb4e-732d-4db6-8a39-56614cd03062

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
theorem _root_.solution (R : Type) [CommRing R] {σ : Type} (s t : Set (σ →₀ ℕ)) (A : MvPolynomial σ R)
    (hA : A ∈ restrictSupport R t) (hst : Disjoint s t) : suppProj R s A = 0 := by
  ext m
  rw [coeff_suppProj, MvPolynomial.coeff_zero]
  by_cases h : m ∈ s
  · rw [if_pos h]
    by_contra hc
    rw [MvPolynomial.mem_restrictSupport_iff] at hA
    have hmt : m ∈ t := hA (by rw [Finset.mem_coe, MvPolynomial.mem_support_iff]; exact hc)
    exact Set.disjoint_left.mp hst h hmt
  · rw [if_neg h]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
