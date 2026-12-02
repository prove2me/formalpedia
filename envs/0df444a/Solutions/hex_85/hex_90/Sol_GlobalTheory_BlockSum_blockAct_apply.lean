-- Prove2me | solution 1 for GlobalTheory.BlockSum.blockAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:16.295419+00:00
-- url     : https://prove2.me/submissions/c7866832-f076-4356-83e1-54813144636b

import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
set_option autoImplicit false
open GlobalTheory.BlockSum
variable {K : Type} [Field K] {Γ : Type} {ι : Type} [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]
theorem solution (ρ : Γ → ι → Matrix n n K) (γ : Γ) (v : ι → n → K) (b : ι) :
    blockAct ρ γ v b = (ρ γ b).mulVec (v b) := by
  rfl
