-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.genTransfer_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:52:32.517677+00:00
-- url     : https://prove2.me/submissions/ae1416ac-ff4d-4881-9c04-81afe7878a0c

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_48.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GenTransferOfCut := by
  intro hFn hKap hConn hSS Wp Wq _ _ _ _ _ _ P Bs hpl hk hcs X d hL hS hR hQ
  have hyp : GTHyp P Bs X d := by
    unfold GTHyp
    exact ⟨hpl, hk, hcs, hL, hS, hR, hQ⟩
  obtain ⟨e₀, hf₀, hk₀⟩ := hKap Wp Wq P Bs X d hyp
  obtain ⟨e₁, hf₁, hk₁, hn₁⟩ := hConn Wp Wq P Bs X d hyp e₀ hf₀ hk₀
  obtain ⟨e, hf, hke, hne, hse⟩ := hSS Wp Wq P Bs X d hyp e₁ hf₁ hk₁ hn₁
  refine ⟨e, hf, fun Φ => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hFn Wp Wq P Bs X d hyp e Φ
  obtain ⟨b₁, b₂⟩ := hne Φ
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, fun f => hke f Φ, fun l hl => (hse l hl Φ).1,
    fun l hl => (hse l hl Φ).2⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
