-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:37:08.197591+00:00
-- url     : https://prove2.me/submissions/71ca51fa-06be-4cde-af87-212a0b1afbe5

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
open Classical
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (m : σ →₀ ℕ) (a : R) :
    suppProj R s (monomial m a) = if m ∈ s then monomial m a else 0 := by
  have h : (monomial m a : MvPolynomial σ R) = a • basisMonomials σ R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, suppProj, Module.Basis.constr_basis]
  split_ifs
  · rw [coe_basisMonomials]
  · rw [smul_zero]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
