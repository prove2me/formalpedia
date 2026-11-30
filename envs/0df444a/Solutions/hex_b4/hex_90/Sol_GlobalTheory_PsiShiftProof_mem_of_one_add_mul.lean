-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_of_one_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:10:31.097211+00:00
-- url     : https://prove2.me/submissions/67186011-df94-471c-b878-a60c58d01990

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ff.hex_9b.Thm_GlobalTheory_PsiShiftProof_coe_mem
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s : ℤ} {x : k⸨X⸩} (h : (1 + vv k) * x ∈ Dp k s) : x ∈ Dp k s := by
  have h0 := congrArg (fun a : k⟦X⟧ => (a : k⸨X⸩)) (powerSeries_oneAddConstMulX_mul_inv (1 : k))
  simp only [map_one, one_mul, map_mul, map_add, ← vv_eq_coe_X] at h0
  have := Dp_mul (coe_mem (inv1 (1 : k))) h (u := s) (by simp)
  rwa [← mul_assoc, mul_comm _ (1 + vv k), h0, one_mul] at this
end GlobalTheory.PsiShiftProof
