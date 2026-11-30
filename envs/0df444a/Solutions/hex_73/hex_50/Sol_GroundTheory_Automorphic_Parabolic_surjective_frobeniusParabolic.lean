-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.surjective_frobeniusParabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:19:03.12664+00:00
-- url     : https://prove2.me/submissions/fcd9b712-acdf-41f2-bc38-45c3920cb25b

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {X : Representation ℂ (GL (Fin n) F) V} {π : Representation ℂ (GL (Fin n) F) V'}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [Nontrivial V'] {δ : Fin n → ℕ} {U : Type*}
    [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ (levi F n δ) U} [τ.IsIrreducible]
    (hπ : IsSmooth π) (Φ : Representation.IntertwiningMap π (parabolicInd F n δ τ))
    (hΦ : Injective Φ) : Surjective (frobeniusParabolic F n δ τ hπ Φ) := by
  rcases Representation.IsIrreducible.surjective_or_eq_zero
    (frobeniusParabolic F n δ τ hπ Φ) with h | h
  · exact h
  · exfalso
    have h0 : Φ = 0 := (frobeniusParabolic F n δ τ hπ).injective (h.trans (map_zero _).symm)
    obtain ⟨v, hv⟩ := exists_ne (0 : V')
    exact hv (hΦ (by rw [map_zero, h0]; rfl))
end GroundTheory.Automorphic.Parabolic
