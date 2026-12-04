-- Prove2me | solution 1 for GlobalTheory.TopStep.redGL_extI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:25.069718+00:00
-- url     : https://prove2.me/submissions/4c2cd06c-446d-4f75-bbc8-bf09731a5e25

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_49.hex_a8.Thm_GlobalTheory_TopStep_redGL_eq
import Theorems.hex_d1.hex_c7.Thm_GlobalTheory_TopStep_diagMat_mulVec
import Theorems.hex_46.hex_12.Thm_Formalism_L2_Col_diagEmb_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
variable [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution (j : GLint E n P) : redGL N P (extI hN P j) = diagEmb _ (by omega : n ≤ N) (redGL n P j) := by
  refine redGL_eq _ fun x hx => ?_
  rw [diagEmb_val]
  funext l
  rcases idx_cases hN l with ⟨i, rfl⟩ | rfl
  · rw [(diagMat_mulVec hN _ _).1]
    have h1 := congrFun (redV_redGL j ((mem_stdAt_succ hN).1 hx).1) i
    refine Eq.trans ?_ h1
    exact congrArg (redP P) (congrFun (prH_sumE hN j.1 1 x) i)
  · rw [(diagMat_mulVec hN _ _).2]
    show redP P (sumE hN j.1 1 x (Br.iL hN)) = _
    rw [sumE_last, Units.val_one, one_mul]
    rfl
end GlobalTheory.TopStep
