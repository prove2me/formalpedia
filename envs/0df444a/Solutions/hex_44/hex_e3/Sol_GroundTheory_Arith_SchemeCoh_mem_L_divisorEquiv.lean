-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_L_divisorEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:35:13.460356+00:00
-- url     : https://prove2.me/submissions/5be459e5-4386-4e6b-8bbe-e4458af09739

import Mathlib
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_69.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_toPlace_valuation
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_ac.hex_1e.Thm_GroundTheory_FunctionField_Divisor_mem_L
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology Module
open scoped WithZero
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormalScheme X]
variable [IsProper (X ↘ Spec (.of k))]
variable [IsFunctionField k X.functionField]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hX : topologicalKrullDim X ≤ 1) (D : WeilDivisor X)
    (f : X.functionField) :
    f ∈ Divisor.L (divisorEquiv (k := k) hX D) ↔
      ∀ Z : PrimeDivisor X, Z.valuation f ≤ WithZero.exp (D Z) := by
  rw [Divisor.mem_L]
  constructor
  · intro h Z
    have := h Z.toPlace
    rwa [PrimeDivisor.toPlace_valuation, divisorEquiv_apply_toPlace] at this
  · intro h v
    obtain ⟨Z, rfl⟩ := PrimeDivisor.toPlace_surjective (k := k) hX v
    rw [PrimeDivisor.toPlace_valuation, divisorEquiv_apply_toPlace]
    exact h Z
end GroundTheory.Arith.SchemeCoh
