-- Prove2me | solution 2 for GlobalTheory.IntTerm.LiesAt.Gq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:08.39548+00:00
-- url     : https://prove2.me/submissions/5dbd7b10-78a3-4e47-b122-7366985e2d5a

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_83.hex_12.Thm_GlobalTheory_IntTerm_Gq_mul_eps
import Theorems.hex_ce.hex_be.Thm_GlobalTheory_IntTerm_Gq_mul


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
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField E]
namespace GlobalTheory.IntTerm
namespace LiesAt
theorem _root_.solution {w : Formalism.MainNotions.S.Point E (r + 1)} {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (h : LiesAt w Z)
    (T T' : E) : Gq σ T T' (Formalism.MainNotions.S.ptMat w) = Gq σ T T' Z := by
  obtain ⟨l, u, hl, hu, e⟩ := h
  rw [← Gq_mul_eps T T' Z, e, Gq_mul T T' hl hu]
end LiesAt
end GlobalTheory.IntTerm
