-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.unipMatrix_mul_uMat_extLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:08:00.034136+00:00
-- url     : https://prove2.me/submissions/e41ecdcd-bc43-4d76-ac7b-c1acb214656f

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {k : ℕ} (B : LowPos n k → 𝔸[K])
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (A : UPos n k → 𝔸[K]) :
    unipMatrix A * uMat (extLow B) = uMat (extLow B + extU (shear B A)) := by
  rw [unipMatrix, Matrix.add_mul, Matrix.one_mul]
  ext i j
  have hv := blockEntry_mul_vanishing (uMat_extLow_apply_of_lt B) A i j
  rw [Matrix.add_apply, uMat_apply, uMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, hv (by omega), add_zero]
  · rw [if_neg hij, if_neg hij]
    by_cases hlt : i < j
    · rw [dif_pos hlt, dif_pos hlt, Pi.add_apply, extU]
      congr 1
      split_ifs with h
      · rfl
      · exact hv h
    · rw [dif_neg hlt, dif_neg hlt, zero_add]
      exact hv (fun h => hlt (by rw [Fin.lt_def]; omega))
end GroundTheory.Automorphic.FourierWhittaker
