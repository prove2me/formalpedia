-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.algebraicIndependent_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:10.860736+00:00
-- url     : https://prove2.me/submissions/75be7d8f-5b2e-41ba-9a1a-420d0bceb33c

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution {Ω₀ Ω K I : Type} [Field Ω₀] [Field Ω] [Field K] [Algebra Ω K]
    (fn : Ω₀ →+* Ω) {x : I → K} (hx : AlgebraicIndependent Ω x) :
    letI := ((algebraMap Ω K).comp fn).toAlgebra
    AlgebraicIndependent Ω₀ x := by
  letI a1 : Algebra Ω₀ Ω := fn.toAlgebra
  letI a2 : Algebra Ω₀ K := ((algebraMap Ω K).comp fn).toAlgebra
  haveI : IsScalarTower Ω₀ Ω K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.restrictScalars (R := Ω₀) (K := Ω) fn.injective
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
