-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:33:13.348819+00:00
-- url     : https://prove2.me/submissions/fd1d088f-c62a-467f-a371-d4eefc9674ce

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {r : ℕ} {e : Fin r → E} (h : LinearIndependent Ω e) :
    exteriorPower.ιMulti Ω r e ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend h.repr
  let f : Fin r → Module.Dual Ω E := fun j => Finsupp.lapply j ∘ₗ g
  have hfe : ∀ i j, f j (e i) = if i = j then 1 else 0 := by
    intro i j
    have h1 : g (e i) = Finsupp.single i 1 := by
      have h2 := congrArg (fun φ => φ ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩) hg
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [h2]
      exact h.repr_eq_single i _ rfl
    simp [f, h1, Finsupp.single_apply]
  intro h0
  have hd := exteriorPower.pairingDual_ιMulti_ιMulti f e
  rw [h0, map_zero] at hd
  have hm : (Matrix.of fun i j => f j (e i)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hfe, Matrix.one_apply]
  rw [hm, Matrix.det_one] at hd
  exact zero_ne_one hd
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
