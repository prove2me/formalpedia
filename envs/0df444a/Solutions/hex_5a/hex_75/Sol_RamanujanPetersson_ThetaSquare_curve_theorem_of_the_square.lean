-- Prove2me | solution 1 for RamanujanPetersson.ThetaSquare.curve_theorem_of_the_square
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T19:37:19.652634+00:00
-- url     : https://prove2.me/submissions/6eca3411-9c16-4c72-82dd-e96bb3e0eabf

import Mathlib
import Definitions.hex_ba.hex_4f.Def_RPLib_FX_Lisse2D_148

set_option autoImplicit false

universe u

open IsDedekindDomain Polynomial Module
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson
open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
  RamanujanPetersson.ThetaSquare

theorem solution
    {K : Type u} [Field K] [DecidableEq (RatFunc K)]
    {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
    (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G1 G2 G3 G4 : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) {e1 e2 e3 e4 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (h1 : IsGoodFor P0 W0 e1 G1) (h2 : IsGoodFor P0 W0 e2 G2) (h3 : IsGoodFor P0 W0 e3 G3)
    (h4 : IsGoodFor P0 W0 e4 G4) (h : e1 * e2 = e3 * e4) :
    G1 + G2 - G3 - G4 ∈ PrincK K F ∧
      (∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F,
        (Dc P0 e1 + Dc P0 e2 - Dc P0 e3 - Dc P0 e4) (q.left (IsLocalRing.closedPoint K)) =
          (G1 + G2 - G3 - G4) (kPl q)) ∧
      (Dc P0 e1 + Dc P0 e2 - Dc P0 e3 - Dc P0 e4) (genericPoint (X1 K F)) = 0 := by
  have hgen : ∀ {e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}, Avoid (feX P0 e) (Theta P0) →
      Dc P0 e (genericPoint (X1 K F)) = 0 := by
    intro e hA
    obtain ⟨V, hV, hηV, h0⟩ := hA
    exact cpull_eq_zero_of _ (theta_mem_weilDivisors P0 hg) ⟨V, hV, hηV, h0⟩ hV hηV h0
  have hP : G1 + G2 - G3 - G4 ∈ PrincK K F := by
    have h' := congrArg (fun z => ((Multiplicative.toAdd (jacPicEquiv K F z) : Pic0K K F) : PicK K F)) h
    simp only [_root_.map_mul, toAdd_mul, AddSubgroup.coe_add] at h'
    rw [h1.cls, h2.cls, h3.cls, h4.cls, clsK_sub, clsK_sub, clsK_sub, clsK_sub] at h'
    have h0 : clsK K F (G1 + G2 - G3 - G4) = 0 := by
      rw [clsK_sub, clsK_sub, clsK_add]
      calc clsK K F G1 + clsK K F G2 - clsK K F G3 - clsK K F G4 =
          -((clsK K F W0 - clsK K F G1 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) +
              (clsK K F W0 - clsK K F G2 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1))) -
            (clsK K F W0 - clsK K F G3 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) +
              (clsK K F W0 - clsK K F G4 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1)))) := by abel
        _ = 0 := by rw [h', sub_self, neg_zero]
    exact (QuotientAddGroup.eq_zero_iff _).1 h0
  refine ⟨hP, fun q => ?_, ?_⟩
  · simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sub, Pi.add_apply,
      Pi.sub_apply, Finsupp.coe_add, Finsupp.coe_sub]
    rw [Dc_kpt_eq hg P0 hW h1, Dc_kpt_eq hg P0 hW h2, Dc_kpt_eq hg P0 hW h3, Dc_kpt_eq hg P0 hW h4]
  · simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_sub, Pi.add_apply,
      Pi.sub_apply]
    rw [hgen h1.avoid, hgen h2.avoid, hgen h3.avoid, hgen h4.avoid]
    simp
