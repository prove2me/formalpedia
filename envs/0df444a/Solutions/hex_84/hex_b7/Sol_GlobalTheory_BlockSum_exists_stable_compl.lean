-- Prove2me | solution 1 for GlobalTheory.BlockSum.exists_stable_compl
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:37.445969+00:00
-- url     : https://prove2.me/submissions/5a15007b-5052-438d-b23b-f78581d92328

import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
import Theorems.hex_ff.hex_f9.Thm_GlobalTheory_BlockSum_hasRelCompl_finset
import Theorems.hex_18.hex_7f.Thm_GlobalTheory_BlockSum_blockSub_univ
set_option autoImplicit false
open GlobalTheory.BlockSum
variable {K : Type} [Field K] {Γ : Type} {ι : Type} [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]
theorem solution [Fintype ι] (ρ : Γ → ι → Matrix n n K)
    (hblk : ∀ b, BlockHasCompl ρ b) (W : Submodule K (ι → n → K))
    (hW : StableUnder (blockAct ρ) W) :
    ∃ C : Submodule K (ι → n → K), StableUnder (blockAct ρ) C ∧ IsCompl W C := by
  have htop : HasRelCompl (blockAct ρ) (⊤ : Submodule K (ι → n → K)) := by
    simpa only [Finset.coe_univ, blockSub_univ] using hasRelCompl_finset ρ hblk Finset.univ
  obtain ⟨C, hC, _, hi, hs⟩ := htop W hW le_top
  exact ⟨C, hC, ⟨disjoint_iff.mpr hi, codisjoint_iff.mpr hs⟩⟩
