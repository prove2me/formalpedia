-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.DerivW.weight_eventually_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:38.856552+00:00
-- url     : https://prove2.me/submissions/8400a611-fe2b-4f6b-a829-042c0acc1a02

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
import Theorems.hex_0a.hex_8f.Thm_GlobalTheory_CompanionTheory_DInt2_DerivW_weight_eq_closed_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.DerivW
namespace GlobalTheory.CompanionTheory.DInt2.DerivW
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    w0 k =ᶠ[nhds h] cl k := by
  have hc : Continuous fun y : M22 => (Matrix.of y : Matrix (Fin 2) (Fin 2) ℝ).det :=
    (show Continuous (fun y : M22 => (Matrix.of y : Matrix (Fin 2) (Fin 2) ℝ)) from
      continuous_id).matrix_det
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hΔ] with y hy
  exact weight_eq_closed_form k hk y hy
end GlobalTheory.CompanionTheory.DInt2.DerivW
