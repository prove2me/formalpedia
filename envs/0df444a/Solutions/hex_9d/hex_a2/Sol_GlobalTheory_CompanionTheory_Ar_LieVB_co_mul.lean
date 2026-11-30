-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.co_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:05.32964+00:00
-- url     : https://prove2.me/submissions/bd775ffd-b3a1-4585-8b3e-0e69df595244

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_ac.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_exists
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_unique
import Theorems.hex_e8.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_hom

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
theorem _root_.solution (hc : IsChart J J₀) (hε : IsUnitIn J x ε) {v v' : LieEx.ob x T ⟶ G} {y y' : Fin g → T}
    (hv : LieEx.zsec x ≫ v = 1) (hv' : LieEx.zsec x ≫ v' = 1)
    (h : Co A J ε w v y) (h' : Co A J ε w v' y') : Co A J ε w (v * v') (y + y') := by
  have z : ∀ u : LieEx.ob x T ⟶ G, LieEx.zsec x ≫ u = 1 → LieEx.hom x (0 : T →ₗ[T] T) ≫ u = 1 := fun u hu => by
    rw [LieEx.hom_zero, Category.assoc, hu, MonObj.comp_one]
  set u : LieEx.ob x (T × T) ⟶ G :=
    (LieEx.hom x (LinearMap.inl T T T) ≫ v) * (LieEx.hom x (LinearMap.inr T T T) ≫ v') with hu
  have hz : LieEx.zsec x ≫ u = 1 := by
    rw [hu, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, LieEx.zsec_hom, LieEx.zsec_hom, hv, hv',
      _root_.mul_one]
  obtain ⟨Y, hY⟩ := co_exists (w := w) hc hε u hz
  have h1 : LieEx.hom x (LinearMap.fst T T T) ≫ u = v := by
    simp only [hu, MonObj.comp_mul, ← Category.assoc, LieEx.hom_comp, LinearMap.fst_comp_inl,
      LinearMap.fst_comp_inr, LieEx.hom_id, Category.id_comp, z v' hv', _root_.mul_one]
  have h2 : LieEx.hom x (LinearMap.snd T T T) ≫ u = v' := by
    simp only [hu, MonObj.comp_mul, ← Category.assoc, LieEx.hom_comp, LinearMap.snd_comp_inl,
      LinearMap.snd_comp_inr, LieEx.hom_id, Category.id_comp, z v hv, _root_.one_mul]
  have h3 : LieEx.hom x (LinearMap.fst T T T + LinearMap.snd T T T) ≫ u = v * v' := by
    simp only [hu, MonObj.comp_mul, ← Category.assoc, LieEx.hom_comp, LinearMap.add_comp,
      LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      add_zero, zero_add, LieEx.hom_id, Category.id_comp]
  have a1 := co_hom (LinearMap.fst T T T) hY
  have a2 := co_hom (LinearMap.snd T T T) hY
  have a3 := co_hom (LinearMap.fst T T T + LinearMap.snd T T T) hY
  rw [h1] at a1
  rw [h2] at a2
  rw [h3] at a3
  have b1 := co_unique a1 h
  have b2 := co_unique a2 h'
  convert a3 using 1
  funext i
  rw [← b1, ← b2]
  simp
end GlobalTheory.CompanionTheory.Ar.LieVB
