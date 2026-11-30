-- Prove2me | solution 1 for GlobalTheory.KRep.exists_equiv_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:55:45.696523+00:00
-- url     : https://prove2.me/submissions/ae5e2a2b-0d1e-4a8d-9867-8f277d3aca9c

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
namespace GlobalTheory.KRep
theorem _root_.solution {Λ X Y : Type} [CommRing Λ] [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]
    (R : X → Y → Prop) (tot : ∀ x, ∃ y, R x y) (fn : ∀ x y y', R x y → R x y' → y = y')
    (inj : ∀ x x' y, R x y → R x' y → x = x') (sur : ∀ y, ∃ x, R x y)
    (add : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y')) (smul : ∀ (c : Λ) x y, R x y → R (c • x) (c • y)) :
    ∃ e : X ≃ₗ[Λ] Y, ∀ x, R x (e x) := by
  choose g hg using tot
  let f : X →ₗ[Λ] Y :=
    { toFun := g
      map_add' := fun x x' => fn _ _ _ (hg (x + x')) (add _ _ _ _ (hg x) (hg x'))
      map_smul' := fun c x => fn _ _ _ (hg (c • x)) (smul c _ _ (hg x)) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x x' h => inj x x' (g x) (hg x) ?_, fun y => ?_⟩
    · have h' : g x = g x' := h
      rw [h']
      exact hg x'
    · obtain ⟨x, hx⟩ := sur y
      exact ⟨x, fn _ _ _ (hg x) hx⟩
  exact ⟨LinearEquiv.ofBijective f hbij, hg⟩
end GlobalTheory.KRep
