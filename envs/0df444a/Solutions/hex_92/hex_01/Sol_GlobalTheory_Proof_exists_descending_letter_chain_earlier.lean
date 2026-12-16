-- Prove2me | solution 1 for GlobalTheory.Proof.exists_descending_letter_chain.earlier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:36:24.80967+00:00
-- url     : https://prove2.me/submissions/62c48339-c0f9-4303-8cf5-59fdbcf8edcf

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_Proof_exists_descending_letter_chain_pairwise_letters
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8b.hex_b8.Thm_GlobalTheory_Proof_LetterConjugation_mem_letters
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_descending_letter_chain
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
namespace GlobalTheory.Proof.exists_descending_letter_chain
theorem _root_.solution (l : Fin (letters Dw).length) (j : Fin (Dw.mult ((letters Dw).get l).1))
    (hj : j < ((letters Dw).get l).2) : ∃ l' ≤ l, (letters Dw).get l' = ⟨((letters Dw).get l).1, j⟩ := by
  obtain ⟨l', e⟩ := List.get_of_mem (GlobalTheory.Proof.LetterConjugation.mem_letters Dw ⟨((letters Dw).get l).1, j⟩)
  refine ⟨l', not_lt.1 fun hl => ?_, e⟩
  have h := List.pairwise_iff_get.1 (pairwise_letters Dw) l l' hl
  rw [e] at h
  exact absurd (h rfl) (not_le.2 hj)
end GlobalTheory.Proof.exists_descending_letter_chain
