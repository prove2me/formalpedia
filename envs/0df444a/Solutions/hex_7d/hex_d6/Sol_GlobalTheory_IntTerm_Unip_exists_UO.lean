-- Prove2me | solution 1 for GlobalTheory.IntTerm.Unip.exists_UO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:58.45353+00:00
-- url     : https://prove2.me/submissions/ae275ffe-d1e6-437b-ae86-d2524227c712

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_23.hex_d9.Thm_GlobalTheory_IntTerm_mem_UO_of_le
import Theorems.hex_fd.hex_55.Thm_GlobalTheory_SgGlob_Iota_mem_frameLat
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_SgGlob_Iota_mem_span_frameLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
namespace Unip
theorem _root_.solution (h : Unip P P') (hP : IntFrame σ J T Λ P) (hP' : frameLat P' ≤ Λ) :
    ∃ a ∈ UO E r, P' = P * a := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a, mem_UO_of_le hP.1.1 ha fun x hx => hP.2.2 x (hP' hx) ?_, rfl⟩
  obtain ⟨c, -, rfl⟩ := (Iota.mem_frameLat _ _).1 hx
  exact (Iota.mem_span_frameLat _ _).2 ⟨_, Matrix.mulVec_mulVec _ _ _⟩
end Unip
end GlobalTheory.IntTerm
