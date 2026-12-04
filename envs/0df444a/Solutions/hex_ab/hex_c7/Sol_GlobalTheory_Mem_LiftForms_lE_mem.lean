-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.lE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:00.596923+00:00
-- url     : https://prove2.me/submissions/9f642019-7fea-4f1c-990b-b1e3abe7638c

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_Mem_LiftForms_lvlForm_apply
import Theorems.hex_56.hex_f1.Thm_GlobalTheory_Mem_LiftForms_lvlE_lE
import Theorems.hex_54.hex_48.Thm_GlobalTheory_Mem_LiftForms_mem_Z0_iff
import Theorems.hex_ff.hex_f4.Thm_GlobalTheory_Mem_LiftForms_range_zE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (z : Fin (B.dZ ℓ Z) → K) : lvlForm B.S B.r ℓ.P ℓ.ψ (B.lE ℓ Z *ᵥ z) ∈ Z := by
  rw [lvlForm_apply, lvlE_lE h, ← mem_Z0_iff, ← range_zE]
  exact ⟨z, rfl⟩
end GlobalTheory.Mem.LiftForms
