-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Frob.frobMap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:56.249832+00:00
-- url     : https://prove2.me/submissions/b4796722-aa93-4e50-bf5e-377c5d923b91

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_48.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMapLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Frob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : ℕ} {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CompanionTheory.Frob
theorem _root_.solution {π : Representation ℂ (GL (Fin (a + b)) k) V} (hs : IsSmooth π)
    {σ : Representation ℂ (GL (Fin a) k) W} {ρ : Representation ℂ (GL (Fin b) k) W'}
    (φ : (jac₂ (stdSum (rfl : a + b = a + b)) π).IntertwiningMap (extTensor σ ρ)) (v : V) :
    (frobMap hs φ v).1.1 1 = φ (Submodule.Quotient.mk v) := by
  show evalMap φ (π 1 v) = _
  rw [map_one]
  rfl
end GlobalTheory.CompanionTheory.Frob
