-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.exp_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:43.742772+00:00
-- url     : https://prove2.me/submissions/8d08f004-1467-4dae-85b4-bbca4e1f69a7

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (d : Fin n → ℝ) :
    NormedSpace.exp (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * diagonal (fun i => ((Real.exp (d i) : ℝ) : ℂ)) * Uᴴ := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hU', hU⟩, rfl⟩
  have he : (NormedSpace.exp (fun i => (d i : ℂ)) : Fin n → ℂ) =
      fun i => ((Real.exp (d i) : ℝ) : ℂ) := by
    rw [Pi.exp_def]
    funext i
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  rw [← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, he]
end GlobalTheory.Count.Cartan
