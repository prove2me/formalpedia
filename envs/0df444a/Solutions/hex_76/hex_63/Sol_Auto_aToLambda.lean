-- Prove2me | solution 1 for Auto.aToLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:47.587136+00:00
-- url     : https://prove2.me/submissions/d0dbe360-572e-47a0-97d3-109e3e00ea2c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_de.hex_72.Thm_Auto_aux_aToLambda_transformedFunctions_eLpNorm
public import Theorems.hex_f7.hex_a8.Thm_Auto_aux_aToLambda_explicit

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ F : Fin n → SchwartzMap (RealVector n) ℝ,
      (∀ i, ∀ p : ℝ≥0∞, eLpNorm (F i) p volume = eLpNorm (f i) p volume) ∧
      eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
        ENNReal.ofReal
          (prismForm n 1 (by omega) hn
            (fun y ↦ phi (y.1 0) * phi (y.2 0))
            (fun i x ↦ F i x)) := by
  cases n with
  | zero => omega
  | succ d =>
      refine ⟨transformedFunctions f, ?_, ?_⟩
      · intro i p
        exact transformedFunctions_eLpNorm f i p
      · simpa using aux_aToLambda_explicit phi f
end Auto
