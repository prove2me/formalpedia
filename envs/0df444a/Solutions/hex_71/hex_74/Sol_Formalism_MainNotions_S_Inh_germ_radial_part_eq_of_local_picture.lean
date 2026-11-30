-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.germ_radial_part_eq_of_local_picture
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:59.261393+00:00
-- url     : https://prove2.me/submissions/ccb7aa77-e191-4657-a0f8-4f63912c81e3

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (L : Lev) (hw : RadialOperatorsWellDefinedOnGerms L) (Y : ℂ) (a b : Fin 2) (φ : L.PF) (x : Fin (L.r + 1) → ℂ)
    (J : L.GF) (hJ : J ∈ L.KKop) (U : Set (Fin (L.r + 1) → ℂ)) (hU : IsOpen U) (hx : x ∈ U) (hUB : U ⊆ L.BD)
    (hφ : ∀ y ∈ U, φ y = L.B J y) : germRadialPart L Y a b φ x = L.B (L.QQ Y a b J) x := by
  have h : ∃ J, J ∈ L.KKop ∧ ∃ U : Set (Fin (L.r + 1) → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ L.BD ∧ ∀ y ∈ U, φ y = L.B J y :=
    ⟨J, hJ, U, hU, hx, hUB, hφ⟩
  unfold germRadialPart
  rw [dif_pos h]
  obtain ⟨hJ', U', hU', hx', hUB', hφ'⟩ := h.choose_spec
  exact hw Y a b _ hJ' _ hJ (U' ∩ U) (hU'.inter hU) (fun y hy => hUB hy.2)
    (fun y hy => (hφ' y hy.1).symm.trans (hφ y hy.2)) x ⟨hx', hx⟩
end Formalism.MainNotions.S.Inh
