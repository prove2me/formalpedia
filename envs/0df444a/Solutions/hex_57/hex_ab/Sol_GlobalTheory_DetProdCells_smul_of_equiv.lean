-- Prove2me | solution 1 for GlobalTheory.DetProdCells.smul_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:49.913129+00:00
-- url     : https://prove2.me/submissions/e3099fae-4e5e-4319-b79e-740421fa457a

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells
variable {G H V X Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.DetProdCells
theorem _root_.solution {σ : Representation ℂ G V} {τ : Representation ℂ G X} (φ : σ.Equiv τ) (g : G) (c : ℂ)
    (hτ : ∀ x, τ g x = c • x) : ∀ x, σ g x = c • x := by
  intro x
  apply φ.toLinearEquiv.injective
  have h1 : φ.toLinearEquiv (σ g x) = τ g (φ.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g x
  rw [h1, hτ]
  exact (φ.toLinearEquiv.map_smul _ _).symm
end GlobalTheory.DetProdCells
