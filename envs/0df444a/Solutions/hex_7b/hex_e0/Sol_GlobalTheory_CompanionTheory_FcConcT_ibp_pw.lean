-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.ibp_pw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:53.057131+00:00
-- url     : https://prove2.me/submissions/74471b1f-71b6-42d4-a2a2-5f39098b9649

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hIbp : IbpSob)
    {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f') (b : Bool) (a c : Fin n) :
    ⟪cls μ (Rw (pw b a c) f), cls μ f'⟫_ℂ = ⟪cls μ f, cls μ (Rw (pw b c a) f')⟫_ℂ := by
  have h1 := hIbp n μ V hLg hU hR (Rw [(b, c, a)] f) f'
    ((hOps n μ V hLg hU hR f hf).2.1 _) hf' (bs (b, a, c))
  have h2 := hIbp n μ V hLg hU hR f (Rw [(b, a, c)] f') hf
    ((hOps n μ V hLg hU hR f' hf').2.1 _) (bs (b, c, a))
  have h1' : ⟪cls μ (Rw (pw b a c) f), cls μ f'⟫_ℂ =
      -⟪cls μ (Rw [(b, c, a)] f), cls μ (Rw [(b, a, c)] f')⟫_ℂ := h1
  have h2' : ⟪cls μ (Rw [(b, c, a)] f), cls μ (Rw [(b, a, c)] f')⟫_ℂ =
      -⟪cls μ f, cls μ (Rw (pw b c a) f')⟫_ℂ := h2
  rw [h1', h2', neg_neg]
end GlobalTheory.CompanionTheory.FcConcT
