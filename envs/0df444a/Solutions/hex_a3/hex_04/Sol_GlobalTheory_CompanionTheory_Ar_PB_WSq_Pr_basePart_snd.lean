-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr.basePart_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:10:52.316888+00:00
-- url     : https://prove2.me/submissions/7882a9c8-d671-4491-9a03-c672823ff72d

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
import Theorems.hex_10.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__ne_cee9c8bea7a8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr
theorem _root_.solution {σ : Type} {blk : σ → Option K} {k₀ : K} {s : σ} (hs : blk s = some k₀)
    (z : (Σ o : Option K, ι (o.getD k₀)) → ℂ) :
    basePart blk (sndPt k₀ z) = basePart blk (fstPt k₀ z) := by
  funext ⟨k, m⟩
  have hk : k.1 ≠ k₀ := fun e => k.2 s (by rw [hs, e])
  change z (v₁ k₀ ⟨k.1, m⟩) = z (v₀ k₀ ⟨k.1, m⟩)
  rw [v₁_ne (p := ⟨k.1, m⟩) hk]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr
