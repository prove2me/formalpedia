-- Prove2me | solution 1 for GlobalTheory.ConjugateType.map_star_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:13:03.840022+00:00
-- url     : https://prove2.me/submissions/d630d536-cc75-4f94-b3b6-d5268d4da093

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
import Theorems.hex_27.hex_4f.Thm_GlobalTheory_ConjugateType_star_exp_mul_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
namespace GlobalTheory.ConjugateType
theorem _root_.solution {k : ℕ} (θ : Fin k → ℝ) :
    (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)).map star =
      Matrix.diagonal fun a => Complex.exp ((((-θ) a : ℝ) : ℂ) * Complex.I) := by
  rw [Matrix.diagonal_map (star_zero _)]
  congr 1
  funext a
  exact star_exp_mul_I (θ a)
end GlobalTheory.ConjugateType
