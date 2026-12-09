-- Prove2me | solution 1 for RamanujanPetersson.EtArithB2.lvl_tens_bijective_and_lvl_comm_arithPt
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:52:25.179148+00:00
-- url     : https://prove2.me/submissions/bdcd2433-854b-4279-ab87-5c6678b51fa0

import Mathlib
import Definitions.hex_20.hex_97.Def_RPLib_FX_EtArithB2_035
set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB2

theorem solution
    {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] [Finite Λ] (φ : Λ' →+* Λ)
    {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
    (d : CptIso c c)
    (hG' : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ' c.fbar (kPt t))
    (hG : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ c.fbar (kPt t))
    {W' : WeilSh Λ' d.eX} {W : WeilSh Λ d.eX} (red : WeilHom Λ' W' (resW φ W)) [Epi red.a]
    (q r : ℕ) (s : Spec (CommRingCat.of K) ⟶ B) (h : IsPtOver (sigK τ) d.eB r s)
    (hb : Function.Bijective (resH φ _ (fibSh c (kPt s) Λ W.G) q))
    (h0 : IsZero (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' (q + 1)).obj (kernel red.a))))
    (n : ℕ)
    (eM' : ToType (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' q).obj W'.G)) ≃ₗ[Λ'] (Fin n → Λ'))
    (eM : ToType (((kPt s).stalkF Λ).obj ((c.Rshriek Λ q).obj W.G)) ≃ₗ[Λ] (Fin n → Λ)) :
    (letI := φ.toAlgebra
     Function.Bijective (tensLvl φ (lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb)
        (lvl_smul c (kPt s) φ (hG' s) (hG s) red.a q hb))) ∧
    ∀ y : ToType (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' q).obj W'.G)),
      lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb ((arithPt τ d.eB (rshriekW d q W') r s h).hom y) =
        (arithPt τ d.eB (rshriekW d q W) r s h).hom (lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb y) := by
  have : Epi (X := W'.G) (Y := (resSc φ X).obj W.G) red.a := ‹Epi red.a›
  exact ⟨lvl_tens_bijective c (kPt s) φ (hG' s) (hG s) red.a q hb
      (lvl_surjective_of_stalk c (kPt s) φ (hG' s) (hG s) red.a q hb h0) n eM' eM,
    lvl_arith φ τ d hG' hG red q r s h hb⟩
