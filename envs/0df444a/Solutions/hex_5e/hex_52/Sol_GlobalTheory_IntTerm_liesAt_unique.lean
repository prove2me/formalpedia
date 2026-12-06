-- Prove2me | solution 1 for GlobalTheory.IntTerm.liesAt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:07.732959+00:00
-- url     : https://prove2.me/submissions/2cbd3fc5-6404-4955-9b71-437a925401a9

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_IntTerm_ptMat_injective
import Theorems.hex_47.hex_95.Thm_GlobalTheory_IntTerm_ptMat_monomial
import Theorems.hex_8b.hex_88.Thm_GlobalTheory_IntTerm_ptMat_row_le
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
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
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (w w' : Point E (r + 1))
    (h : LiesAt w Z) (h' : LiesAt w' Z) : w = w' := by
  obtain ⟨l, u, hl, hu, e⟩ := h
  obtain ⟨l', u', hl', hu', e'⟩ := h'
  refine ptMat_injective (Matrix.ext fun a b => ?_)
  obtain ⟨c, h1, h2, h3⟩ := ptMat_monomial w a
  obtain ⟨c', k1, k2, k3⟩ := ptMat_monomial w' a
  have p := ptMat_row_le hl hu hl' hu' (e.symm.trans e') h1 h3 k2
  have q := ptMat_row_le hl' hu' hl hu (e'.symm.trans e) k1 k3 h2
  obtain rfl : c' = c := le_antisymm p.1 q.1
  rcases eq_or_ne b c' with rfl | hb
  · exact p.2 rfl
  · rw [h2 b hb, k2 b hb]
end GlobalTheory.IntTerm
