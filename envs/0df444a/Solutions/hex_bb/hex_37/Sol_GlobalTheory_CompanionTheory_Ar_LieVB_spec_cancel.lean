-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.spec_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:02.963074+00:00
-- url     : https://prove2.me/submissions/1e41541e-21b5-469d-97cc-6c7d91e8ed3a

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth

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
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution {P Q : Type} [CommRing P] [CommRing Q] {Z : Scheme.{0}} (K : Spec (CommRingCat.of P) ⟶ Z)
    [Mono K] {φ ψ : P →+* Q}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ K = Spec.map (CommRingCat.ofHom ψ) ≫ K) : φ = ψ := by
  have := Spec.map_injective ((cancel_mono K).1 h)
  exact CommRingCat.hom_ext_iff.1 this |> fun e => by simpa using e
end GlobalTheory.CompanionTheory.Ar.LieVB
