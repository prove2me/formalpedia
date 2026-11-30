-- Prove2me | solution 1 for Kisage.theorem9_explicit_resolution_safety
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:45:18.954439+00:00
-- url     : https://prove2.me/submissions/d5e0c11b-5074-487b-aa20-ec963d0e1c53

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (req : ResolutionRequest) :
    let res := planExplicitResolution req
    res.envChanges = [] ∧
    res.targetPath = req.path ∧
    (res.accepted = false → res.nextOwner = req.owner) ∧
    (res.accepted = true →
      PermSet.allows req.granted permOwnResolve = true ∧
      (∀ e, req.owner = some e → (e.manager != req.actor) = false ∧ e.pending.isSome = false) ∧
      (∀ e', res.nextOwner = some e' → e'.origin = .modified ∧ e'.manager = req.actor)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold planExplicitResolution
    repeat (first | split | rfl)
  · unfold planExplicitResolution
    repeat (first | split | rfl)
  · unfold planExplicitResolution
    dsimp only
    repeat (first | split | (intro hRej; rfl) | (intro hRej; contradiction))
  · intro hAcc
    unfold planExplicitResolution at hAcc ⊢
    by_cases hPre : (req.quarantined || req.hasUnresolvedSelfPending || !req.expectedTokenMatch || !req.expectedRevisionMatch) = true
    · simp [hPre] at hAcc
    · simp only [Bool.not_eq_true] at hPre
      simp only [hPre, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      by_cases hPerm : PermSet.allows req.granted permOwnResolve = true
      · have hNotPerm : (!PermSet.allows req.granted permOwnResolve) = false := by simp [hPerm]
        simp only [hNotPerm, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
        by_cases hObsUnk : isObservationUnknown req.obs req.anc = true
        · simp [hObsUnk] at hAcc
        · simp only [Bool.not_eq_true] at hObsUnk
          simp only [hObsUnk, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
          cases hKind : req.kind with
          | adopt =>
            simp only [hKind] at hAcc ⊢
            by_cases hOv : ((req.anc != .clear) || req.hasOverlap) = true
            · simp [hOv] at hAcc
            · simp only [Bool.not_eq_true] at hOv
              simp only [hOv, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
              cases hObs : req.obs with
              | absent | presentRecord | presentOpaque | unknown =>
                simp [hObs] at hAcc
              | presentLeaf val =>
                simp only [hObs] at hAcc ⊢
                cases hOwn : req.owner with
                | none =>
                  refine ⟨hPerm, ?_, ?_⟩
                  · intro _ hSome; contradiction
                  · intro e' hNext
                    simp only [Option.some.injEq] at hNext
                    subst hNext
                    exact ⟨rfl, rfl⟩
                | some e =>
                  simp only [hOwn] at hAcc ⊢
                  by_cases hBad : (e.manager != req.actor || e.pending.isSome) = true
                  · simp [hBad] at hAcc
                  · simp only [Bool.not_eq_true] at hBad
                    simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
                    simp only [Bool.or_eq_false_iff] at hBad
                    refine ⟨hPerm, ?_, ?_⟩
                    · intro e₀ hSome
                      simp only [Option.some.injEq] at hSome
                      subst hSome
                      exact hBad
                    · intro e' hNext
                      simp only [Option.some.injEq] at hNext
                      subst hNext
                      exact ⟨rfl, rfl⟩
          | release =>
            simp only [hKind] at hAcc ⊢
            cases hOwn : req.owner with
            | none => simp [hOwn] at hAcc
            | some e =>
              simp only [hOwn] at hAcc ⊢
              by_cases hBad : (e.manager != req.actor || e.pending.isSome) = true
              · simp [hBad] at hAcc
              · simp only [Bool.not_eq_true] at hBad
                simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
                simp only [Bool.or_eq_false_iff] at hBad
                refine ⟨hPerm, ?_, ?_⟩
                · intro e₀ hSome
                  simp only [Option.some.injEq] at hSome
                  subst hSome
                  exact hBad
                · intro _ hNext; contradiction
      · simp [hPerm] at hAcc
end Kisage
