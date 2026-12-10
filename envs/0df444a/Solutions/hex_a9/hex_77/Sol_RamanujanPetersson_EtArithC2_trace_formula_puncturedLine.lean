-- Prove2me | solution 1 for RamanujanPetersson.EtArithC2.trace_formula_puncturedLine
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:48:31.761925+00:00
-- url     : https://prove2.me/submissions/9aaa360b-4991-4db5-97ed-7c6e795c77b2

import Mathlib
import Definitions.hex_97.hex_3f.Def_RPLib_FX_EtArithC2_017
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.CurveCoh RamanujanPetersson.CP4a RamanujanPetersson.Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1 RamanujanPetersson.EtArithC2

theorem solution
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
    {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
    [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
    (φ : RamanujanPetersson.Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : RamanujanPetersson.CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
    (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (RamanujanPetersson.maxUnram (AK K g) FK) c) =
      algebraMap FK (RamanujanPetersson.maxUnram (AK K g) FK) (τK c))
    (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
    (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
    (φG : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)
    [Fintype (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    [DecidableEq (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    {e : ℕ} (hq : Fintype.card k = p ^ e) (he : 0 < e)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card k) {N : ℕ} (hN : 0 < N) [IsLocalRing Λ]
    [Algebra (ZMod (l ^ N)) Λ] [Module.Free (ZMod (l ^ N)) Λ] [Module.Finite (ZMod (l ^ N)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ})
    [Module.Free Λ (stalk Λ G (genPt (AK K g)))] [Module.Finite Λ (stalk Λ G (genPt (AK K g)))]
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτk : ∀ z, τk z = z ^ Fintype.card k) {m : ℕ} (hm : 0 < m)
    (T : Finset K) (hT : ∀ a, a ∈ T ↔ ((τk : K → K)^[m] a = a ∧ (g.map (algebraMap k K)).eval a ≠ 0)) :
    coneTr k (Fg k g) (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG) φ⁻¹ m =
      ∑ a ∈ T, ptTrU K τA Λ G φG τk m a := by
  exact RamanujanPetersson.EtArithC2.trace_formula_U p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk hq he l hlq hN hϖ
    hτA hτk hm T hT
