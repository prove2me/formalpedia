-- Prove2me | solution 2 for GlobalTheory.SW.KernSum.bd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:34.053801+00:00
-- url     : https://prove2.me/submissions/88364be6-27bd-4ef2-b29f-0f9c1eef1fb0

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_36.hex_a7.Thm_GlobalTheory_SW_KernSum_Tame_add
import Theorems.hex_11.hex_f2.Thm_GlobalTheory_SW_KernSym_polyDeriv_polyDeriv
import Theorems.hex_f0.hex_71.Thm_GlobalTheory_lineDerivList_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {σ : Type}
omit [FiniteDimensional ℂ W]
namespace GlobalTheory.SW.KernSum
theorem _root_.solution (P Q : MvPolynomial σ ℂ) (u : σ → W) {F G : W × W → ℂ}
    (hF : ∀ p, AnalyticAt ℂ F p) (hG : ∀ p, AnalyticAt ℂ G p) :
    bd P Q u (fun p => F p + G p) = bd P Q u F + bd P Q u G := by
  have h : ∀ p, AnalyticAt ℂ (fun p => F p + G p) p := fun p => (hF p).add (hG p)
  rw [bd, bd, bd, KernSym.polyDeriv_polyDeriv P Q u h, KernSym.polyDeriv_polyDeriv P Q u hF,
    KernSym.polyDeriv_polyDeriv P Q u hG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [← mul_add, ← lineDerivList_add (hF 0) (hG 0)]
end GlobalTheory.SW.KernSum
