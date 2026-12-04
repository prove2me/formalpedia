-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.WhitEq.whit_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:17.196074+00:00
-- url     : https://prove2.me/submissions/a7ae9f14-3bf9-42ad-a74c-358eb93b07cb

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Theorems.hex_30.hex_78.Thm_GlobalTheory_CuspGeneric_WhitEq_colT_eq_stepCoeff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_80.hex_72.Thm_GlobalTheory_CuspGeneric_whit_succ
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_ed.hex_93.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_succ_diagonal_colGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
noncomputable section
open MeasureTheory GroundTheory.Automorphic.FourierWhittaker
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.WhitEq
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspGeneric.WhitEq
theorem _root_.solution (F : GA E a → ℂ) (hl : ∀ (γ : GL (Fin a) E) (g : GA E a), F (ratGL E a γ * g) = F g) :
    ∀ m, m + 1 ≤ a → whit (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) m (partialCoeff F (m + 1)) =
      partialCoeff F 1 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hk : m + 1 < a := by omega
    rw [whit_succ]
    have hcol : colT (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) (m + 1) (partialCoeff F (m + 1 + 1)) =
        partialCoeff F (m + 1) := by
      funext g
      rw [colT_eq_stepCoeff hk _ (fun ξ g => partialCoeff_succ_diagonal_colGL (K := E) (n := a) hl hk ξ g),
        partialCoeff_of_lt F hk]
    rw [hcol]
    exact ih (by omega)
end GlobalTheory.CuspGeneric.WhitEq
