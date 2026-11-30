-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.Bn_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:29:58.477056+00:00
-- url     : https://prove2.me/submissions/7ae5d8c8-d18a-40e2-ba87-803253f8018a

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_16.hex_2e.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cpt_add
import Theorems.hex_53.hex_38.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_CE_add
import Theorems.hex_86.hex_36.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_CE_Om

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
    (hL : LgFacts) (hR : RCalc) (hCp : CptSob) (E : KMod n) {f : Mat n → E.V} (hf : f ∈ CE E) (hc : Cpt f) (N : ℕ) :
    Bn f N ∈ CE E ∧ Cpt (Bn f N) := by
  induction N with
  | zero => exact ⟨hf, hc⟩
  | succ N ih =>
    have h1 := CE_Om hR E ih.1
    have c1 := (hCp n μ E.V hL hR _ ih.1.1 ih.2).2
    have c2 := (hCp n μ E.V hL hR _ h1.1 c1).2
    exact ⟨CE_add E ih.1 (CE_Om hR E h1), cpt_add ih.2 c2⟩
end GlobalTheory.CompanionTheory.WaveFc.Asm
