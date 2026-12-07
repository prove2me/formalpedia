-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.IwJac.mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:59.669501+00:00
-- url     : https://prove2.me/submissions/4854f4ff-0712-4057-a471-89b04cc7a7cc

import Mathlib
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
variable {k n}
theorem solution {ϖ : kˣ} {x : Fin n → ℤ} {d : ℕ} {g : GL (Fin n) k} :
    g ∈ filt ϖ x d ↔ g ∈ nO k n ∧ Deep ϖ x d g ∧ Deep ϖ x d g⁻¹ := by 
  exact Iff.rfl
