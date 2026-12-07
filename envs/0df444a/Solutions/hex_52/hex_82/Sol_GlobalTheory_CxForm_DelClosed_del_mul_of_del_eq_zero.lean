-- Prove2me | solution 1 for GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:28.110024+00:00
-- url     : https://prove2.me/submissions/bdde1443-8204-4fa4-adca-0b3515b17e91

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_cd.hex_22.Thm_GlobalTheory_CxForm_FormMul_delAt_mul
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_CxForm_FormMul_differentiableAt_coef
import Theorems.hex_6a.hex_6a.Thm_GlobalTheory_CxForm_FormMul_loc_mul
import Theorems.hex_78.hex_1c.Thm_GlobalTheory_CxForm_HolAtlas_loc_crd
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelClosed
namespace GlobalTheory.CxForm.DelClosed
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n)
    (α β : A.Fld), A.IsForm α → A.IsForm β → A.del β = 0 → A.del (α * β) = A.del α * β := by
  intro M _ n A α β hα hβ hdβ
  funext x
  have hl : A.loc (α * β) x.1.1 = fun v => A.loc α x.1.1 v * A.loc β x.1.1 v :=
    funext (FormMul.loc_mul A α β _)
  obtain ⟨y, hy⟩ := FormMul.delAt_mul (FormMul.differentiableAt_coef hα x) (FormMul.differentiableAt_coef hβ x)
  have h2 : delAt (A.loc β x.1.1) x.crd = 0 := congrFun hdβ x
  show delAt (A.loc (α * β) x.1.1) x.crd = delAt (A.loc α x.1.1) x.crd * β x
  rw [hl, hy, h2, mul_zero, add_zero, HolAtlas.loc_crd]
end GlobalTheory.CxForm.DelClosed
