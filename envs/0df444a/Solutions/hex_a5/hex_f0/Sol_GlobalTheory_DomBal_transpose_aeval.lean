-- Prove2me | solution 1 for GlobalTheory.DomBal.transpose_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:54.678793+00:00
-- url     : https://prove2.me/submissions/48899aa0-fcd1-4b2d-9256-3a210ce1777f

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal
namespace GlobalTheory.DomBal
theorem _root_.solution {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) : (aeval T p)ᵀ = aeval Tᵀ p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]
end GlobalTheory.DomBal
