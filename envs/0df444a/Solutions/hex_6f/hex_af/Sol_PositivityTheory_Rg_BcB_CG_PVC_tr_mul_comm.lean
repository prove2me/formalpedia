-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PVC.tr_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:12:36.118374+00:00
-- url     : https://prove2.me/submissions/edd32ea6-4bda-4d5b-b999-76076df1027a

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PVC
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PVC
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A B : V →L[ℂ] V) :
    LinearMap.trace ℂ V ((A * B : V →L[ℂ] V) : V →ₗ[ℂ] V) = LinearMap.trace ℂ V ((B * A : V →L[ℂ] V) : V →ₗ[ℂ] V) := by
  have h : ∀ X Y : V →L[ℂ] V, ((X * Y : V →L[ℂ] V) : V →ₗ[ℂ] V) = (X : V →ₗ[ℂ] V) * (Y : V →ₗ[ℂ] V) :=
    fun _ _ => rfl
  rw [h, h, LinearMap.trace_mul_comm]
end PositivityTheory.Rg.BcB.CG.PVC
