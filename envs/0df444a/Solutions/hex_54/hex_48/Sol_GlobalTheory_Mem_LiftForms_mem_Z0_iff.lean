-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.mem_Z0_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:09.992709+00:00
-- url     : https://prove2.me/submissions/30d7b616-eac4-4f00-a94f-e0c51ca03064

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec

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
theorem _root_.solution (w : Fin (B.nV ℓ) → K) : w ∈ B.Z0 ℓ Z ↔ B.S.basis.equivFun.symm (B.vE ℓ *ᵥ w) ∈ Z := by
  constructor
  · rintro ⟨f, hf, hw⟩
    have : B.vE ℓ *ᵥ w = B.S.basis.equivFun f := hw.symm
    rw [this, LinearEquiv.symm_apply_apply]
    exact hf
  · intro hw
    exact ⟨_, hw, B.S.basis.equivFun.apply_symm_apply _⟩
end GlobalTheory.Mem.LiftForms
