-- Prove2me | solution 1 for Formalism.MainNotions.S.LevR.Ctx.ee_diff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:25.824432+00:00
-- url     : https://prove2.me/submissions/487dca64-9114-4b7d-8074-ea8afea0b289

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_b7.hex_3a.Thm_Formalism_MainNotions_S_LevR_Ctx_fmul_sub_mid
import Theorems.hex_e7.hex_e3.Thm_Formalism_MainNotions_S_LevR_Ctx_fblk_sub
import Theorems.hex_84.hex_b3.Thm_Formalism_MainNotions_S_LevR_Ctx_ee_nil_mem
import Theorems.hex_27.hex_1d.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_of_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}
namespace Formalism.MainNotions.S.LevR.Ctx
theorem _root_.solution : ∀ (w : List (Bool × ℝ)) (Y Y' : ℂ), IsEePM C SS false w.length (C.ee SS w Y - C.ee SS w Y')
  | [], Y, Y' => IsEePM.sub (ee_nil_mem Y) (ee_nil_mem Y')
  | (true, ya) :: w, Y, Y' => by
      rw [Ctx.ee, Ctx.ee, fblk_sub]
      refine IsEePM.blk _ fun i j => ?_
      fin_cases i <;> fin_cases j
      · refine IsEePM.of_eq (IsEePM.add (IsEePM.sub (solution w Y Y')
          (IsEePM.smul (Y - ya)⁻¹ (solution w Y ya))) (IsEePM.smul (Y' - ya)⁻¹ (solution w Y' ya))) ?_
        show _ = (C.ee SS w Y - ((Y - ya)⁻¹ • (C.ee SS w Y - C.ee SS w ya)) + C.fscal _) -
          (C.ee SS w Y' - ((Y' - ya)⁻¹ • (C.ee SS w Y' - C.ee SS w ya)) + C.fscal _)
        abel
      · exact IsEePM.sub (IsEePM.scal _) (IsEePM.scal _)
      · exact IsEePM.sub IsEePM.zero IsEePM.zero
      · exact IsEePM.of_eq (IsEePM.mul (IsEePM.cst _) (IsEePM.mul (solution w Y Y') (IsEePM.cst _)))
          (fmul_sub_mid _ _ _ _).symm
  | (false, yb) :: w, Y, Y' => by
      rw [Ctx.ee, Ctx.ee, fblk_sub]
      refine IsEePM.blk _ fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact solution w Y Y'
      · exact IsEePM.sub IsEePM.zero IsEePM.zero
      · exact IsEePM.sub (IsEePM.smul _ (IsEePM.mul (IsEePM.cst _) (IsEePM.cst _)))
          (IsEePM.smul _ (IsEePM.mul (IsEePM.cst _) (IsEePM.cst _)))
      · refine IsEePM.of_eq (IsEePM.add (IsEePM.sub
          (IsEePM.mul (IsEePM.cst (fun s ρ => (C.xw w yb s ρ)⁻¹)) (IsEePM.mul (solution w Y Y') (IsEePM.cst (C.xw w yb))))
          (IsEePM.smul (Y - yb)⁻¹ (solution w Y yb))) (IsEePM.smul (Y' - yb)⁻¹ (solution w Y' yb))) ?_
        rw [← fmul_sub_mid]
        show C.fmul (C.xMinv w yb) (C.fmul (C.ee SS w Y) (C.xM w yb)) -
            C.fmul (C.xMinv w yb) (C.fmul (C.ee SS w Y') (C.xM w yb)) - _ + _ = (C.fmul (C.xMinv w yb) (C.fmul (C.ee SS w Y) (C.xM w yb)) -
            ((Y - yb)⁻¹ • (C.ee SS w Y - C.ee SS w yb)) + C.fscal _) -
          (C.fmul (C.xMinv w yb) (C.fmul (C.ee SS w Y') (C.xM w yb)) -
            ((Y' - yb)⁻¹ • (C.ee SS w Y' - C.ee SS w yb)) + C.fscal _)
        abel
end Formalism.MainNotions.S.LevR.Ctx
