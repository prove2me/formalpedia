-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.conductorExponentAt_heckeCharacter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:08.690795+00:00
-- url     : https://prove2.me/submissions/a1f7a814-134b-4c97-b66e-1ff85dacd41b

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_b6.hex_77.Thm_GroundTheory_Global_DirichletHecke_conductorExponent_localComponent_heckeCharacter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace IdeleGroup
end IdeleGroup
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem solution (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    conductorExponentAt ((heckeCharacter χ).toIdele.comp ofFinite) v = N.factorization (prime v) := by
  have h : ((heckeCharacter χ).toIdele.comp ofFinite).comp (finiteUnitsSingle v) =
      ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) := by
    ext a
    simp only [MonoidHom.comp_apply, ofFinite_finiteUnitsSingle]
    rfl
  rw [conductorExponentAt, h, conductorExponent_localComponent_heckeCharacter χ hχ]
