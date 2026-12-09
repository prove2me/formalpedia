-- Prove2me | solution 1 for RamanujanPetersson.EtArithP.hcOrb_components_bijective_arithHE_shift
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:57:23.776138+00:00
-- url     : https://prove2.me/submissions/70bf7f26-dca1-46b9-8748-d9bcfaff37b7

import Mathlib
import Definitions.hex_c2.hex_fb.Def_RPLib_FX_EtArithP_014

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

theorem solution
    {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] {X B : Scheme.{u}} {f : X ⟶ B}
    (c : Cpt f) [IsLocallyNoetherian c.P] [CompactSpace c.P] (d : CptIso c c) (τ : K ≃+* K)
    (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hσ : d.eX.inv ⁻¹' (S : Set X) = S)
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y))
    (A : WeilSh Λ d.eX) (s : Spec (CommRingCat.of K) ⟶ X) (n : ℕ)
    (hp : ∀ i : ℕ, ptCtr (orbK τ d.eX s i) ∈ (S : Set X))
    (he : Function.Bijective (fun i : Fin n => (⟨ptCtr (orbK τ d.eX s i), Finset.mem_coe.1 (hp i)⟩ : S)))
    (hs : ∀ i : Fin n, PtSep ((orbK τ d.eX s i ≫ c.j) ≫ c.i)) :
    Function.Bijective (fun (α : c.Hc Λ (S : Set X) A.G 0) (i : Fin n) =>
        hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s i) (hp i) A.G α) ∧
      ∀ (i : ℕ) (α : c.Hc Λ (S : Set X) A.G 0),
        hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s (i + 1)) (hp (i + 1)) A.G
            (arithHE d hσ A 0 α) =
          (stkT τ d.eX A (orbK τ d.eX s i)).hom
            (hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s i) (hp i) A.G α) := by
  exact ⟨hcCmp_bij c S hS hG (fun i : Fin n => orbK τ d.eX s i) (fun i => hp i) he hs A.G,
    fun i α => hcOrb_arithHE c d τ (isLocallyClosed_finset c S hS) hσ A s (hp 0) i α⟩
