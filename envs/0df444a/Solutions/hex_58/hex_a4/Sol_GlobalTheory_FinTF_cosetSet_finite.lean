-- Prove2me | solution 1 for GlobalTheory.FinTF.cosetSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:23.264803+00:00
-- url     : https://prove2.me/submissions/bced09f7-d4a4-4043-a99b-d01776f64e66

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G]
namespace GlobalTheory.FinTF
theorem _root_.solution {Γ K : Subgroup G} (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (x g : G) :
    (cosetSet Γ K x g).Finite := by
  rcases (cosetSet Γ K x g).eq_empty_or_nonempty with h | ⟨γ₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  · haveI := hloc x
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (cosetEquiv Γ K x g γ₀ h₀))
end GlobalTheory.FinTF
