-- Prove2me | solution 1 for GroundTheory.Global.kpush_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:30.142213+00:00
-- url     : https://prove2.me/submissions/fd0aee58-c120-4de5-ab25-f38a57ba5bce

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] {L L' : Type*} [Field L] [Algebra F L] [Field L'] [Algebra F L']
namespace GroundTheory.Global
theorem _root_.solution (σ : L →ₐ[F] L') (a : L) (η : Ω[L⁄F]) :
    kpush σ (a • η) = σ a • kpush σ η := by
  let _ : Algebra L L' := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F L L' := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  show KaehlerDifferential.map F F L L' (a • η) = _
  rw [LinearMap.map_smul]
  exact (algebraMap_smul L' a _).symm
end GroundTheory.Global
