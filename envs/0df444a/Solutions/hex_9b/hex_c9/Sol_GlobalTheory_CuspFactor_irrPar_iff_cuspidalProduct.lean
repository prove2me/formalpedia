-- Prove2me | solution 1 for GlobalTheory.CuspFactor.irrPar_iff_cuspidalProduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:15:37.410597+00:00
-- url     : https://prove2.me/submissions/fafde8d6-4eba-4657-98f6-2ec4f815ed18

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_4a.hex_bf.Thm_GlobalTheory_CuspFactor_productIrreducible_iff
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_CuspFactor_productIsoIff_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CuspFactor
theorem _root_.solution : BlockProductIsomorphism.IrrPar ↔ BlockEmbeddingFactors.CuspidalProduct :=
  and_congr productIrreducible_iff productIsoIff_iff
end GlobalTheory.CuspFactor
