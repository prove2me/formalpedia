-- Prove2me | solution 1 for GlobalTheory.action_commute_and_killed_by_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:51.180371+00:00
-- url     : https://prove2.me/submissions/dd72071f-acf0-477a-8e91-21b6cebbac6d

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_b7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ)
    (R : Type) [CommRing R] [Algebra R Λ] (φ : R →+* O)
    (ρ : Λ →+* Matrix (Fin h) (Fin h) O)
    (hρ : ∀ c : R, ρ (algebraMap R Λ c) = φ c • (1 : Matrix (Fin h) (Fin h) O)) :
    (∀ a b : Λ, Commute (Matrix.toLin' ((ρ a).map (algebraMap O C)))
      (Matrix.toLin' ((ρ b).map (algebraMap O C)))) ∧
    ∀ (a : Λ) (f : Polynomial R), Polynomial.aeval a f = 0 →
      Polynomial.aeval (Matrix.toLin' ((ρ a).map (algebraMap O C)))
        (f.map ((algebraMap O C).comp φ)) = 0 := by
  let Φ : Λ →+* Module.End C (Fin h → C) :=
    ((Matrix.toLinAlgEquiv' (R := C) (n := Fin h)).toRingEquiv.toRingHom).comp
      (((algebraMap O C).mapMatrix).comp ρ)
  have hΦ : ∀ a, Matrix.toLin' ((ρ a).map (algebraMap O C)) = Φ a := fun a => by
    ext i j
    simp [Φ, Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply]
  have hscal : (algebraMap C (Module.End C (Fin h → C))).comp ((algebraMap O C).comp φ)
      = Φ.comp (algebraMap R Λ) := by
    ext c : 1
    show _ = Φ (algebraMap R Λ c)
    rw [RingHom.comp_apply, ← hΦ, hρ]
    ext i j
    simp [Matrix.toLin'_apply, Matrix.one_apply, Pi.single_apply, Module.algebraMap_end_apply,
      Matrix.map_apply, Matrix.mulVec]
    split_ifs <;> simp
  refine ⟨fun a b => ?_, fun a f hf => ?_⟩
  · rw [hΦ, hΦ]
    exact (Commute.all a b).map Φ
  · rw [hΦ, Polynomial.aeval_def, Polynomial.eval₂_map, hscal, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hf, map_zero]
end GlobalTheory
