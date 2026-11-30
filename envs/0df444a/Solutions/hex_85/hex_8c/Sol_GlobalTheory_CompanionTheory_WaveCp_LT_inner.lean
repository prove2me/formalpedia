-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.LT_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:27.531977+00:00
-- url     : https://prove2.me/submissions/6f17414d-5506-4b5b-890a-3e449343becb

import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveCp
theorem _root_.solution (x : G n) (u v : Lp V 2 μ) : ⟪LT μ x u, LT μ x v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun g : G n => x⁻¹ * g)
    (measurePreserving_mul_left μ x⁻¹)).inner_map_map u v
end GlobalTheory.CompanionTheory.WaveCp
