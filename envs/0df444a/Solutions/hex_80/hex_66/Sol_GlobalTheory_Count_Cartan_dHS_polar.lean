-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dHS_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:02.852919+00:00
-- url     : https://prove2.me/submissions/c739aa8e-3749-4ce1-a01a-a78730ba63da

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_f0.hex_aa.Thm_GlobalTheory_Count_Cartan_sum_eig
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_Count_Cartan_exists_diag
import Theorems.hex_79.hex_68.Thm_GlobalTheory_Count_Cartan_exp_diag
import Theorems.hex_05.hex_53.Thm_GlobalTheory_Count_Cartan_hs_diag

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
theorem _root_.solution {k X : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hX : X.IsHermitian) : dHS (k * NormedSpace.exp X) = Real.sqrt (hs X) := by
  obtain ⟨U, hU, hU', hXU⟩ := exists_diag hX
  have hkk : kᴴ * k = 1 := Matrix.mem_unitaryGroup_iff'.mp hk
  have h2X : X + X = U * diagonal (fun i => ((2 * hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hXU]
    rw [← add_mul, ← mul_add, Matrix.diagonal_add]
    congr 2
    funext i
    push_cast
    ring
  have hE : (k * NormedSpace.exp X)ᴴ * (k * NormedSpace.exp X) =
      U * diagonal (fun i => ((Real.exp (2 * hX.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose, hX.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc kᴴ, hkk, Matrix.one_mul, ← Matrix.exp_add_of_commute X X (Commute.refl X),
      h2X, exp_diag hU hU']
  have hs1 := sum_eig (Matrix.isHermitian_conjTranspose_mul_self (k * NormedSpace.exp X)) hU _ hE
    (fun t => (Real.log t / 2) ^ 2)
  beta_reduce at hs1
  unfold dHS
  congr 1
  rw [hs1]
  conv_rhs => rw [hXU]
  rw [hs_diag hU]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_exp]
  ring
end GlobalTheory.Count.Cartan
