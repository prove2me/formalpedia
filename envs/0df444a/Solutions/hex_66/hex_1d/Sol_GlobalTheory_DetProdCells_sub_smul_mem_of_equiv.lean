-- Prove2me | solution 1 for GlobalTheory.DetProdCells.sub_smul_mem_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:51.907354+00:00
-- url     : https://prove2.me/submissions/25d8c2a3-6cfc-4bfe-ba68-976b0260de2d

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
theorem _root_.solution {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) {τ : Representation ℂ G X}
    (φ : (subQuot S T).Equiv τ) (g : G) (c : ℂ) (hτ : ∀ x, τ g x = c • x) :
    ∀ w ∈ S.toSubmodule, ρ g w - c • w ∈ T.toSubmodule := by
  intro w hw
  let x : S.toSubmodule ⧸ T.toSubmodule.comap S.toSubmodule.subtype := Submodule.Quotient.mk ⟨w, hw⟩
  have hq : subQuot S T g x = c • x := by
    apply φ.toLinearEquiv.injective
    have h1 : φ.toLinearEquiv (subQuot S T g x) = τ g (φ.toLinearEquiv x) :=
      Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g x
    rw [h1, hτ]
    exact (φ.toLinearEquiv.map_smul _ _).symm
  have h2 := (Submodule.Quotient.eq _).1 (show
      (Submodule.Quotient.mk (S.toRepresentation g ⟨w, hw⟩) :
        S.toSubmodule ⧸ T.toSubmodule.comap S.toSubmodule.subtype) =
        Submodule.Quotient.mk (c • (⟨w, hw⟩ : S.toSubmodule)) from hq)
  exact h2
end GlobalTheory.DetProdCells
