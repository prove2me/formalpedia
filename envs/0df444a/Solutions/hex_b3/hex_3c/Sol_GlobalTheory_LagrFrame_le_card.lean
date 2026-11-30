-- Prove2me | solution 1 for GlobalTheory.LagrFrame.le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:03.914431+00:00
-- url     : https://prove2.me/submissions/040d6819-bf63-4433-8e9a-7d9b26b5907c

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_4b.hex_63.Thm_GlobalTheory_LagrFrame_finrank_ker_pairMap
import Theorems.hex_c2.hex_48.Thm_GlobalTheory_LagrFrame_span_le_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hg : LinearIndependent k g) (hi : Iso g) :
    m ≤ Fintype.card κ := by
  have h1 := Submodule.finrank_mono (span_le_ker g hi)
  rw [finrank_span_eq_card hg, Fintype.card_fin] at h1
  have h2 := finrank_ker_pairMap g hg
  omega
end GlobalTheory.LagrFrame
