-- Prove2me | solution 1 for GlobalTheory.IntTerm.ptMat_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:35.505487+00:00
-- url     : https://prove2.me/submissions/6a268cd7-f548-4729-9ddf-21eae8d51b65

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Theorems.hex_02.hex_9a.Thm_GlobalTheory_IntTerm_ptEntry_symm
import Theorems.hex_fe.hex_98.Thm_GlobalTheory_IntTerm_ptEntry_row
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
namespace GlobalTheory.IntTerm
theorem _root_.solution {m : ℕ} (w : Point E m) (a : Fin m) :
    ∃ c, ptMat w a c ≠ 0 ∧ (∀ b, b ≠ c → ptMat w a b = 0) ∧ ∀ k, k ≠ a → ptMat w k c = 0 := by
  have row (a : Fin m) : ∃ c, ptMat w a c ≠ 0 ∧ ∀ b, b ≠ c → ptMat w a b = 0 := by
    obtain ⟨c, hc, h1, h2⟩ := ptEntry_row w.1 w.2.1 a (by rw [w.2.2]; exact a.2)
    rw [w.2.2] at hc
    exact ⟨⟨c, hc⟩, h1, fun b hb => h2 b fun e => hb (Fin.ext e)⟩
  have sy (a b : Fin m) : ptMat w a b = ptMat w b a := ptEntry_symm _ _ _
  obtain ⟨c, h1, h2⟩ := row a
  obtain ⟨d, -, h4⟩ := row c
  obtain rfl : a = d := by_contra fun e => h1 ((sy a c).trans (h4 a e))
  exact ⟨c, h1, h2, fun k hk => (sy k c).trans (h4 k hk)⟩
end GlobalTheory.IntTerm
