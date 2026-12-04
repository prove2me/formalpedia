-- Prove2me | solution 1 for GlobalTheory.theta_operators_at_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:33.829003+00:00
-- url     : https://prove2.me/submissions/7456166d-cd42-474b-879b-cf14a05be6cf

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_89.hex_47.Thm_GlobalTheory_ThetaTranslate_exists_normalisation
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_1c.hex_2b.Thm_GlobalTheory_ThetaTranslate_exists_isPhiTranslate
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_ThetaTranslate_exists_transport
import Theorems.hex_30.hex_da.Thm_GlobalTheory_values_at_translate
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_phiRel_transport_constFam
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_13.hex_00.Thm_GlobalTheory_ArcTransport_exists_transport
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar GlobalTheory.ThetaTranslate
namespace GlobalTheory
theorem _root_.solution (hG : GlobalFnsSt) (hK : KerPowSt) :
    (∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I)
      (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R)))
      [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ),
      1 ≤ k → ∀ (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A), QkToAkU U.toUnifPre F k p x →
      ∀ (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))), w.IsGen →
      (∃ v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k)), v.IsGen) ∧
      ∀ (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))), v.IsGen →
      (∀ t, ∃ s s' t', U.toUnifPre.ExpandsF F k w t s ∧ PhiRel D.toPre F k p v s s' ∧
        U.toUnifPre.ExpandsF F k w t' s') ∧
      (∃ θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := R) F), θ.pt = x ∧ ∀ t t' s s', U.toUnifPre.ExpandsF F k w t s →
        U.toUnifPre.ExpandsF F k w t' s' → (PhiRel D.toPre F k p v s s' ↔ IsActOf A.A A.L (k : ℤ) θ t t')) ∧
      ∀ (t₁ t₂ t₁' t₂' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F))) (s₁ s₂ s₁' s₂' : Fam D.toPre F k),
        U.toUnifPre.ExpandsF F k w t₁ s₁ → U.toUnifPre.ExpandsF F k w t₂ s₂ →
        PhiRel D.toPre F k p v s₁ s₁' → PhiRel D.toPre F k p v s₂ s₂' →
        U.toUnifPre.ExpandsF F k w t₁' s₁' → U.toUnifPre.ExpandsF F k w t₂' s₂' →
        ∀ (z : TFK (R := R) F ⟶ A.A) (a b : Fin 1 → A.L.ι),
          ⊤ ≤ (ptSecT A.A (z * x)).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U a →
          ⊤ ≤ (ptSecT A.A z).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U b →
          valF (F := F) (ptSecT A.A (z * x)).left _ (t₁.f a) * valF (F := F) (ptSecT A.A z).left _ (t₂'.f b) =
            valF (F := F) (ptSecT A.A (z * x)).left _ (t₂.f a) * valF (F := F) (ptSecT A.A z).left _ (t₁'.f b)) ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l)
      (O : Type) [CommRing O] (β : O →+* c.F) (k : Type) [Field k] (b : O →+* k) (a : ArcIn D l β k b)
      (P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})) [Module (𝓞 E) P.toPre.X]
      (oP : letI := H.starRing; P.toPre.OAct (𝓞 E)) (φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left)
      (he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
      (w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)) (e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X) (hW : WitData a P oP φ he w e)
      (F : Type) [Field F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
      (k₀ : Type) [Field k₀] [Algebra (FractionRing k) k₀], Function.Surjective (toF (R := k) k₀) →
      ∀ (f : k₀ →+* F) (j : ℕ) (hj : 1 ≤ j) (q₀ : QkPt a.D₀ k₀ j), (∀ z, (j : ℤ) ∣ a.be q₀.y z) →
      (∃ v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)), v₀.IsGen) ∧
      (∀ v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)), v₀.IsGen →
        ∀ α s₀, ∃! s₀', IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ s₀') ∧
      ∀ q : QkPt a.D₀ F j, QkExt f q₀ q →
        (IsAlgClosed F → (∀ x, algebraMap (FractionRing k) F (algebraMap k _ x) = constF k F x) →
          ∃ p : QkPt P.toPre F j, p.y = e q.y ∧ ∀ z, GenRel w (p.g.s (e z)) (q.g.s z)
            (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j))) ∧
        ∀ p : QkPt P.toPre F j, p.y = e q.y →
          (∀ z, GenRel w (p.g.s (e z)) (q.g.s z) (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j))) →
          ∀ (v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j)))
            (v : LB.Gen (LB.LinComb P.toPre.P.L (DegPre.lineφ P.toPre F p.g.b) (DegPre.lineε j))),
            v₀.IsGen → v.IsGen → ∃ κ : F, κ ≠ 0 ∧ GenRel (F := F) w v (LB.pullGen _ _ _ v₀ (spMap f)) κ ∧
              ∀ (α : a.D₀.X) (n : ℤ), j * n = a.be q₀.y α →
                ∀ (s₀ : SecBMod a.D₀ j α) (s₀' : SecBMod a.D₀ j (α + q₀.y)),
                  IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ s₀' →
                  PhiRel P.toPre F j p v (constFam hW F hG hj α s₀)
                    ((κ * toF (R := PowerSeries k) F PowerSeries.X ^ n) • constFam hW F hG hj (α + q₀.y) s₀') := by
  refine ⟨fun R _ _ I D A G _ _ U F _ _ k hk p x hx w hw => ⟨exists_normalisation k _, fun v hv =>
    values_at_translate hG hK U F hk p x hx w hw v hv⟩,
    fun E _ _ _ H D l c O _ β k _ b a P _ oP φ he w e hW F _ _ _ k₀ _ _ hk₀ f j hj q₀ hd =>
      ⟨exists_normalisation j _, fun v₀ hv₀ α s₀ => existsUnique_of_exists_of_unique
        (exists_isPhiTranslate hG hk₀ q₀ hv₀ α s₀) fun _ _ h h' => h.unique hG hv₀ h', fun q hq =>
        ⟨fun _ hF => exists_transport hW hF hG q (by rw [hq.1]; exact hd), fun p hy hp v₀ v hv₀ hv => ?_⟩⟩⟩
  obtain ⟨κ, h₁, h₂, h₃⟩ := phiRel_transport_constFam hG hW F f hj q₀ q p hq hy hp v₀ hv₀ v hv
  refine ⟨κ, h₁, h₂, fun α n hn s₀ s₀' h => ?_⟩
  have := h₃ α s₀ s₀' h
  rwa [← hn, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (by omega))] at this
end GlobalTheory
