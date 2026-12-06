-- Prove2me | solution 2 for GlobalTheory.LowIrr.eig_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:21.147211+00:00
-- url     : https://prove2.me/submissions/666748d8-0e3b-4ac8-acfa-3143b8890530

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Theorems.hex_b6.hex_d0.Thm_GlobalTheory_LowIrr_coeff_fockAct1_diag
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
import Theorems.hex_df.hex_70.Thm_GlobalTheory_LowIrr_eab_isKC_inl
import Theorems.hex_13.hex_a4.Thm_GlobalTheory_LowIrr_eab_isKC_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr
namespace GlobalTheory.LowIrr
theorem _root_.solution {P Q R S : ℕ} {x : ℚ} {f : Pol P Q R S} (hf : f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x)
    (a : Ix P Q) {α : Ln P Q R S →₀ ℕ} (hα : α ∈ f.support) :
    (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) = (x : ℂ) := by
  have hKC : IsKC (Eab a a : Mat P Q) := by
    rcases a with a | a
    · exact eab_isKC_inl a a
    · exact eab_isKC_inr a a
  have h := congrArg (coeff α) ((GlobalTheory.KFixIrr.mem_chiOne x f).1 hf _ hKC)
  rw [coeff_fockAct1_diag, coeff_smul, Eab, Matrix.trace_single_eq_same, mul_one, smul_eq_mul] at h
  exact mul_right_cancel₀ (mem_support_iff.1 hα) h
end GlobalTheory.LowIrr
