-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.affine_height_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:38.794365+00:00
-- url     : https://prove2.me/submissions/830ebf12-f993-4f4f-9ec8-285075ea814e

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Theorems.hex_fc.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) : q.asIdeal.height = 1 := by
  obtain ⟨z, hz⟩ := Z
  change hU.fromSpec q = z at hq
  subst hq
  have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec q, affine_fromSpec_mem hU q⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec q)) q.asIdeal :=
    hU.isLocalization_stalk' q (affine_fromSpec_mem hU q)
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (X.presheaf.stalk (hU.fromSpec q))
  rw [hz] at h
  exact_mod_cast h.symm
end GroundTheory.Arith.SchemeCoh
