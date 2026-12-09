-- Prove2me | solution 1 for RamanujanPetersson.EtArithB1.charpoly_rhoArA1_eq_charpoly_arithPtL_of_isFrobPt
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:12:52.905466+00:00
-- url     : https://prove2.me/submissions/828568a0-44c6-4e32-8af2-39577ca5d101

import Mathlib
import Definitions.hex_64.hex_f6.Def_RPLib_FX_EtArithB1_017

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.GalCover
  RamanujanPetersson.Lefschetz RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
    [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
    (φ : RamanujanPetersson.Pi1 Fq[X] (RatFunc Fq)) (hφ : RamanujanPetersson.CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
    (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (RamanujanPetersson.maxUnram k[X] FK) c) =
      algebraMap FK (RamanujanPetersson.maxUnram k[X] FK) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
    (τk : k ≃+* k) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
    (φG : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)
    [Module.Free Λ (stalk Λ G (genPt k[X]))] [Module.Finite Λ (stalk Λ G (genPt k[X]))]
    (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]))
    [Module.Free Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)] [Module.Finite Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)]
    (hP : IsPtOver (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of k[X]))))
    (hfin : (Set.range ((Spec.preimage x).hom.comp (mapRingHom (algebraMap Fq k)))).Finite)
    (F : RamanujanPetersson.Pi1 Fq[X] (RatFunc Fq))
    (hF : IsFrobPt Fq[X] (RatFunc Fq) ((τk : k →+* k) ^ r) ((Spec.preimage x).hom.comp (mapRingHom (algebraMap Fq k))) F) :
    LinearMap.charpoly ((rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG F : (Module.End Λ (stalk Λ G (genPt k[X])))ˣ) :
      Module.End Λ (stalk Λ G (genPt k[X]))) =
      LinearMap.charpoly ((arithPtL τk (RamanujanPetersson.EtArithA.specAut τA) ⟨G, φG⟩ r x hP).toLinearMap :
        Module.End Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)) := by
  exact charpoly_rhoArA1_of_isFrobPt p Fq k FK φ hφ τA τK hs hτ τk Λ G φG hG r x hP hS hC hfin F hF
