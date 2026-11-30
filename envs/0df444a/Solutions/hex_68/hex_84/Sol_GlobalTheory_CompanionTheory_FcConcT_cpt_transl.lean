-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.cpt_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:43:51.240669+00:00
-- url     : https://prove2.me/submissions/b0b5eda5-fd02-4254-bd6a-5324645830e6

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_77.hex_b1.Thm_GlobalTheory_CompanionTheory_FcConcT_val_mem_mul
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_CompanionTheory_FcCls_val_mem_GLs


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
theorem _root_.solution (hLg : LgFacts) (h : G n) {f : Mat n → V} (hp : Cpt f) :
    Cpt (fun y => f (y * h.val)) := by
  obtain ⟨R, hf⟩ := hp
  refine ⟨R + lg h.val, fun y hy hl => hf _ (val_mem_mul hy h) ?_⟩
  have hm := val_mem_GLs h
  have hi : (h.val)⁻¹ ∈ GLs n := by
    have := val_mem_GLs h⁻¹
    rwa [Matrix.coe_units_inv] at this
  have h1 := (hLg n).1 _ (val_mem_mul hy h) _ hi
  have h2 := (hLg n).2.1 _ hm
  have e : y * h.val * (h.val)⁻¹ = y := by
    rw [← Matrix.coe_units_inv]
    exact Units.mul_inv_cancel_right y h
  rw [e, h2] at h1
  linarith
end GlobalTheory.CompanionTheory.FcConcT
