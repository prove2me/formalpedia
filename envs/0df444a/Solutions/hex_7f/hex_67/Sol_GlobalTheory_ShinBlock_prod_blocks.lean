-- Prove2me | solution 1 for GlobalTheory.ShinBlock.prod_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:32.856157+00:00
-- url     : https://prove2.me/submissions/d3291173-47aa-43ee-b701-d31f05cb747f

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
import Theorems.hex_f2.hex_14.Thm_GlobalTheory_ShinBlock_inPar_mul
import Theorems.hex_90.hex_38.Thm_GlobalTheory_ShinBlock_inPar_one
import Theorems.hex_e0.hex_e9.Thm_GlobalTheory_ShinBlock_tlG_mul
import Theorems.hex_86.hex_6f.Thm_GlobalTheory_ShinBlock_brG_mul
import Theorems.hex_fc.hex_c0.Thm_GlobalTheory_ShinBlock_tlG_one
import Theorems.hex_93.hex_10.Thm_GlobalTheory_ShinBlock_brG_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinBlock
open GlobalTheory.Shin
variable {K : Type} [Field K]
namespace GlobalTheory.ShinBlock
theorem _root_.solution {a b : ℕ} (l : List (GL (Fin (a + b)) K)) (hl : ∀ x ∈ l, InPar a x) :
    InPar a l.prod ∧ tlG a l.prod = (l.map (tlG a)).prod ∧ brG a b l.prod = (l.map (brG a b)).prod := by
  induction l with
  | nil => exact ⟨inPar_one, tlG_one, brG_one⟩
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hx := hl x List.mem_cons_self
    simp only [List.prod_cons, List.map_cons]
    exact ⟨inPar_mul hx h1, by rw [tlG_mul hx h1, h2], by rw [brG_mul hx h1, h3]⟩
end GlobalTheory.ShinBlock
