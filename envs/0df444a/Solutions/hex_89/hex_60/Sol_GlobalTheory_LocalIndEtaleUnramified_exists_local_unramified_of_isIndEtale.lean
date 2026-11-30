-- Prove2me | solution 1 for GlobalTheory.LocalIndEtaleUnramified.exists_local_unramified_of_isIndEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:22.116253+00:00
-- url     : https://prove2.me/submissions/38abd9e0-d8e5-4c85-b53d-9991061cebe9

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalUnramifiedOfIsIndEtale
import Theorems.hex_0c.hex_d7.Thm_GlobalTheory_LocalIndEtaleUnramified_exists_local_of_algHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory IsLocalRing
open GlobalTheory GlobalTheory.LocalIndEtaleUnramified
namespace GlobalTheory.LocalIndEtaleUnramified
theorem _root_.solution {A S : Type} [CommRing A] [IsLocalRing A]
    [CommRing S] [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (h : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A S)) (s : S) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : Algebra A L)
      (_ : IsLocalHom (algebraMap A L)) (_ : Algebra.FormallyUnramified A L)
      (_ : Algebra.EssFiniteType A L) (φ : L →ₐ[A] S) (_ : IsLocalHom φ) (x : L),
      φ x = s := by
  obtain ⟨J, _, _, D, t, c, hc, H⟩ := h
  obtain ⟨j, b, hb⟩ := Limits.Concrete.isColimit_exists_rep D hc s
  obtain ⟨hE, hcomp⟩ := H j
  let f : A →+* D.obj j := (t.app j).hom
  let g₀ : D.obj j →+* S := (c.app j).hom
  letI : Algebra A (D.obj j) := f.toAlgebra
  haveI : Algebra.Etale A (D.obj j) := hE
  have hg : ∀ a : A, g₀ (f a) = algebraMap A S a := fun a =>
    congrArg (fun k : CommRingCat.of A ⟶ CommRingCat.of S => k.hom a) hcomp
  let g : D.obj j →ₐ[A] S := { g₀ with commutes' := hg }
  have hb' : g b = s := hb
  rw [← hb']
  exact exists_local_of_algHom g b
end GlobalTheory.LocalIndEtaleUnramified
