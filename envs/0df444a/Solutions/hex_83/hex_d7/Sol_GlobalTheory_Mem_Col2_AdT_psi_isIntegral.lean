-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.psi_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:10.44398+00:00
-- url     : https://prove2.me/submissions/ab37e05d-f6fb-489b-a040-91977cb09e27

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_39.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConstantWeilCharacterValuesIsIntegral
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_Mem_Col2_AdT_qOf_pos
import Theorems.hex_4f.hex_2a.Thm_GlobalTheory_Mem_Col2_AdT_ciPsi_isIntegral
import Theorems.hex_55.hex_e1.Thm_GlobalTheory_Mem_Col2_AdT_twZeta_pow_eq_one
import Theorems.hex_c5.hex_97.Thm_GlobalTheory_Mem_Col2_AdT_twPsiQ_isIntegral
import Theorems.hex_ae.hex_8d.Thm_Formalism_L2_Col_twCst_psi_Q
import Theorems.hex_75.hex_da.Thm_Formalism_L2_Col_twCst_psi_g
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_GO_ChRoot_qOf_pos
import Theorems.hex_5b.hex_6a.Thm_GlobalTheory_Mem_Col2_TC_IsTw_deep
import Theorems.hex_56.hex_7d.Thm_GlobalTheory_Mem_Col2_TC_root_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → I.IsTw → ∀ (a : I.ι) (P : SBof I a) (x : B.fields.E),
    IsIntegral ℤ ((I.cst a).psi P x) := by
  intro B X I h ht a P x
  rw [ht.cst_eq a]
  by_cases hP : P.1 ∈ (B.primes X).vGs
  · rw [twCst_psi_g hP]
    exact ciPsi_isIntegral _ _ _
  · rw [twCst_psi_Q hP]
    exact twPsiQ_isIntegral _ _ _ _
      (twZeta_pow_eq_one _ (pow_pos (qOf_pos P.1) _) (TC.root_of_ok h ht.deep a P hP)) x
end GlobalTheory.Mem.Col2.AdT
