-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:14.967079+00:00
-- url     : https://prove2.me/submissions/35bb046f-f661-4d94-bd7d-bd3f3cbf0ef5

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Theorems.hex_c5.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
import Theorems.hex_e0.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27
import Theorems.hex_bd.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_mk_0d7efa8a836e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x)
  (c : ℤ)
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution (hpp : pp.IsPrime) (hg : g ∈ N₁.piece e)
    (hN : ∀ c, N₁.piece c = N₀.piece c ⊔ Submodule.span S
      {z | ∃ (f : Poly S N) (d : ℕ), f.IsHomogeneous d ∧ e + d = c ∧ z = aeval x f • g})
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) : Function.Bijective (gBar N₀ N₁ Q c hg hiff I) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [gBar_mk, Submodule.Quotient.mk_eq_zero] at ha
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_of_smul_mem N₀ Q c hpp hiff I y.2 ha
  · intro b
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨q, hq, hyq⟩ := exists_sub_mem N₀ N₁ Q.toSubSystem c hN I y.2
    refine ⟨Submodule.Quotient.mk ⟨q, hq⟩, ?_⟩
    rw [gBar_mk, Submodule.Quotient.eq]
    have h := neg_mem hyq
    rw [neg_sub] at h
    exact h
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
