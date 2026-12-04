-- Prove2me | solution 1 for GlobalTheory.IntTerm.exists_UO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:07:05.058396+00:00
-- url     : https://prove2.me/submissions/81e08beb-223e-406a-a5de-e8ab0a0c4138

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_4e.hex_e0.Thm_GlobalTheory_IntTerm_frameLat_isom
import Theorems.hex_6d.hex_81.Thm_GlobalTheory_IntTerm_inS_iff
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
theorem _root_.solution (hP : Free P) (h : PrimIn (frameLat P) Λ) (h' : PrimIn (frameLat P) (latMap s Λ))
    (hs : InS σ J P s) : ∃ a ∈ UO E r, s * P = P * a := by
  obtain ⟨-, a, ha, e⟩ := inS_iff.1 hs
  refine ⟨a, mem_UO_of_le hP ha fun x hx => h'.2 x ?_ ?_, e⟩
  · rw [← e, frameLat_isom] at hx
    exact Submodule.map_mono h.1 hx
  · obtain ⟨c, -, rfl⟩ := (Iota.mem_frameLat _ _).1 hx
    exact (Iota.mem_span_frameLat _ _).2 ⟨_, Matrix.mulVec_mulVec _ _ _⟩
end GlobalTheory.IntTerm
