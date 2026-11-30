-- Prove2me | solution 1 for GlobalTheory.NewPrime.DualClass.perf_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:37.000224+00:00
-- url     : https://prove2.me/submissions/b3bba1fb-4ada-4aff-a453-1dc47d2084ac

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_11.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualSelmerClassFromCoeffsKilledByMulStatement
import Definitions.hex_d9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualSelmerClassNotKilled
import Theorems.hex_08.hex_48.Thm_GlobalTheory_NewPrime_DualClass_card_le_of_right
import Theorems.hex_43.hex_1c.Thm_GlobalTheory_NewPrime_DualClass_left_of_right
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_NewPrime_DualClass_card_ker_eq_coker
import Theorems.hex_a8.hex_2a.Thm_GlobalTheory_NewPrime_DualClass_exists_induced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.DualClass
variable {A : Type} [CommRing A]
variable {n : ℕ} {Y Y' : Type} [AddCommGroup Y] [Module A Y] [AddCommGroup Y'] [Module A Y']
namespace GlobalTheory.NewPrime.DualClass
theorem _root_.solution [NeZero n] [Finite Y] [Finite Y'] (β : Y →+ Y' →+ ZMod n) (hβ : Perf A β) (c : A)
    (β₂ : Quo c Y →+ Tor c Y' →+ ZMod n) (h : ∀ y y', β₂ (Submodule.Quotient.mk y) y' = β y y'.1) : Perf A β₂ := by
  have : Finite (Quo c Y) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have : Finite (Quo c Y') := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hr : ∀ y', (∀ y, β₂ y y' = 0) → y' = 0 := fun y' hy =>
    Subtype.ext (hβ.2.2 _ fun y => by rw [← h, hy])
  refine ⟨fun a y y' => ?_, left_of_right β₂ hr ?_, hr⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, h, h, hβ.1]
    rfl
  · obtain ⟨γ, hγ⟩ := exists_induced (A := A) β.flip (fun a y' y => (hβ.1 a y y').symm) c
    rw [← card_ker_eq_coker, card_ker_eq_coker (LinearMap.lsmul A Y' c)]
    exact card_le_of_right γ fun y hy => Subtype.ext (hβ.2.1 _ fun y' => by
      have := hy (Submodule.Quotient.mk y')
      rwa [hγ] at this)
end GlobalTheory.NewPrime.DualClass
