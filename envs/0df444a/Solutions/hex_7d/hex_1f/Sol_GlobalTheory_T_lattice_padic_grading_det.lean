-- Prove2me | solution 1 for GlobalTheory.T.lattice_padic_grading_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:31:58.749494+00:00
-- url     : https://prove2.me/submissions/5c28be6a-3702-4d72-bb31-54993da48f29

import Mathlib
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_LieRead_CovolBasis_sum_lnGrP_eq_neg_log_norm_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (j : K →+* ℂ_[p]) (L : Submodule (𝓞 K) (Fin g → K)) (x : Fin g → Fin g → K) (s : ℕ), (∀ i, x i ∈ L) → LinearIndependent K x → ¬ p ∣ s → (∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x)) → ∑ k : Fin g, lnGrP p j L k = - Real.log ‖j (Matrix.of fun i k => x k i).det‖ := by
  first | exact @GlobalTheory.LieRead.CovolBasis.sum_lnGrP_eq_neg_log_norm_det | exact GlobalTheory.LieRead.CovolBasis.sum_lnGrP_eq_neg_log_norm_det | (intros; apply GlobalTheory.LieRead.CovolBasis.sum_lnGrP_eq_neg_log_norm_det <;> assumption)
end _root_.GlobalTheory.T
