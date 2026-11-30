-- Prove2me | solution 1 for GroundTheory.Global.isogCoeff_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:54:30.177766+00:00
-- url     : https://prove2.me/submissions/3ad4ad1b-82c2-4cc8-9acd-16e4b28159bf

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
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution {φ ψ χ : Isogeny E E'} (h : χ.1 = φ.1 + ψ.1) :
    isogCoeff χ = isogCoeff φ + isogCoeff ψ := by
  have e : (⟨χ.1, χ.respectsAdd⟩ : isogHom E E') = ⟨φ.1, φ.respectsAdd⟩ + ⟨ψ.1, ψ.respectsAdd⟩ :=
    Subtype.ext h
  rw [isogCoeff, isogCoeff, isogCoeff, e, map_add]
end GroundTheory.Global
