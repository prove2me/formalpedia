-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.affine_ord_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:42.270517+00:00
-- url     : https://prove2.me/submissions/f7988f8b-d5ba-41b4-ada0-3f6ac636a3c3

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
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) [Nonempty U] {a : Γ(X, U)} (ha : a ∉ q.asIdeal) :
    Z.ord (X.germToFunctionField U a) = 0 := by
  obtain ⟨z, hz⟩ := Z
  change hU.fromSpec q = z at hq
  subst hq
  have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec q, affine_fromSpec_mem hU q⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec q)) q.asIdeal :=
    hU.isLocalization_stalk' q (affine_fromSpec_mem hU q)
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (affine_fromSpec_mem hU q)]
  exact PrimeDivisor.ord_algebraMap_of_isUnit ⟨hU.fromSpec q, hz⟩
    ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (hU.fromSpec q)) q.asIdeal
      a).mpr ha)
end GroundTheory.Arith.SchemeCoh
