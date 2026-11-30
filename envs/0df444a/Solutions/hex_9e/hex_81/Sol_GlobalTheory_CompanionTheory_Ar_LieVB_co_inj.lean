-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.co_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:32.966806+00:00
-- url     : https://prove2.me/submissions/2c6fc93c-5f88-4086-8b60-94d5aac7986f

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_snd_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (hd : IsCoord d w) {v v' : LieEx.ob x M ⟶ G} {y : Fin g → M}
    (h : Co A J ε w v y) (h' : Co A J ε w v' y) : v = v' := by
  obtain ⟨f, e, hf, hy⟩ := h
  obtain ⟨f', e', hf', hy'⟩ := h'
  have : f = f' := by
    refine RingHom.ext fun b => TrivSqZeroExt.ext ((hf.1 b).trans (hf'.1 b).symm) ?_
    rw [snd_formula hd f hf, snd_formula hd f' hf']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hy, ← hy']
  subst this
  exact Over.OverMorphism.ext (e.trans e'.symm)
end GlobalTheory.CompanionTheory.Ar.LieVB
