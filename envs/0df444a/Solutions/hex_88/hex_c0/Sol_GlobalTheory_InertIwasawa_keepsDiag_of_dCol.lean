-- Prove2me | solution 1 for GlobalTheory.InertIwasawa.keepsDiag_of_dCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:05:18.49193+00:00
-- url     : https://prove2.me/submissions/1ca33d84-206d-4491-a7f1-e58e3ded7612

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Theorems.hex_c4.hex_b2.Thm_GlobalTheory_InertIwasawa_dCol_mulVec
import Theorems.hex_f7.hex_cc.Thm_GlobalTheory_Doubling_mem_diagSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawa
open Matrix Formalism.UG GlobalTheory.Doubling
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {A : Type} [CommRing A]
variable (e : n ⊕ n ≃ ι)
namespace GlobalTheory.InertIwasawa
theorem _root_.solution {M : Matrix ι ι A} {c : Matrix n n A} (h : M * dCol A e = dCol A e * c) : KeepsDiag e M :=
  keepsDiag_of_mulVec fun w hw => by
    obtain ⟨x, rfl⟩ := (mem_diagSub e).1 hw
    rw [← dCol_mulVec, mulVec_mulVec, h, ← mulVec_mulVec, dCol_mulVec]
    exact (pairVec_mem_diagSub e).2 rfl
end GlobalTheory.InertIwasawa
