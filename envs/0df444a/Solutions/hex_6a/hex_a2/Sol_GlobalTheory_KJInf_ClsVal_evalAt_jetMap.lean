-- Prove2me | solution 1 for GlobalTheory.KJInf.ClsVal.evalAt_jetMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:49.125039+00:00
-- url     : https://prove2.me/submissions/f7b60058-74b5-42aa-81f9-afb309f68d95

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_22.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
import Theorems.hex_67.hex_22.Thm_GlobalTheory_KJInf_ClsVal_evalAt_jetLin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_23.Thm_GlobalTheory_KJInf_subY_eq_subD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KJInf Formalism.L2.Forms Formalism.BasicNotions MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.ClsVal
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.KJInf.ClsVal
theorem _root_.solution (hab : a ≤ b) (y' : ι → Matrix (Fin b) (Fin b) ℂ) (Λ : FP ι a b →ₗ[ℂ] ℂ) (k : ι → ℕ) (P : PY ι a) :
    evalAt y' (Formalism.L2.Ker.jetMap (fun m => Λ (monomial m 1)) k P) =
      Λ (subY hab y' (P * ∏ τ, Formalism.L2.Ker.frDet ℂ a τ ^ k τ)) := by
  rw [subY_eq_subD]
  exact evalAt_jetLin y' Λ _
end GlobalTheory.KJInf.ClsVal
