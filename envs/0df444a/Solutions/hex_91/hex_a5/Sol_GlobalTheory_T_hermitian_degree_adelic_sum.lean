-- Prove2me | solution 1 for GlobalTheory.T.hermitian_degree_adelic_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:07:17.129786+00:00
-- url     : https://prove2.me/submissions/fbde5efb-d5c3-4dc6-9626-989defa1ee45

import Mathlib
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_75.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSumStatement
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_LieRead_deg_eq_neg_adelSum_div_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (L : Submodule (𝓞 K) (Fin g → K)) (h : HermFam K (Fin g → K)), Full L → deg h L = -(adelSum h L) / Module.finrank ℚ K := by
  first | exact @GlobalTheory.LieRead.deg_eq_neg_adelSum_div_finrank | exact GlobalTheory.LieRead.deg_eq_neg_adelSum_div_finrank | (intros; apply GlobalTheory.LieRead.deg_eq_neg_adelSum_div_finrank <;> assumption)
end _root_.GlobalTheory.T
