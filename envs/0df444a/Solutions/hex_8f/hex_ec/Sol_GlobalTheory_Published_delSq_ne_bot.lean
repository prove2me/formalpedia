-- Prove2me | solution 1 for GlobalTheory.Published.delSq_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:00.975073+00:00
-- url     : https://prove2.me/submissions/08bbd241-d4b8-4d85-abd8-90eb3cd25a3b

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) : delSq k N lam ≠ ⊥ := by
  intro h
  have hm : Formalism.GradedWeylDivisibility.hw k le_rfl lam.natW ∈ delSq k N lam := Submodule.subset_span ⟨[], rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact Formalism.GradedWeylDivisibility.hwNe k N N le_rfl lam.natW hm
end GlobalTheory.Published
