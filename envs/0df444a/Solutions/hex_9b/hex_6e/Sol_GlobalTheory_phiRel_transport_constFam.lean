-- Prove2me | solution 1 for GlobalTheory.phiRel_transport_constFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:18.199633+00:00
-- url     : https://prove2.me/submissions/474318c1-ab4a-4f7d-8713-9eff5614d6b8

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_e6.hex_71.Thm_GlobalTheory_ThetaTranslate_exists_genRel_line
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaTranslate_phiRel_constFam
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
theorem _root_.solution (hG : GlobalFnsSt)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
    {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
    {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
    {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
    {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
    {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
    (F : Type) [Field F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
    {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀] (f : k₀ →+* F) {j : ℕ} (hj : 1 ≤ j)
    (q₀ : QkPt a.D₀ k₀ j) (q : QkPt a.D₀ F j) (p : QkPt P.toPre F j) (hq : QkExt f q₀ q) (hy : p.y = e q.y)
    (hp : ∀ z, GenRel w (p.g.s (e z)) (q.g.s z) (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j)))
    (v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j))) (hv₀ : v₀.IsGen)
    (v : LB.Gen (LB.LinComb P.toPre.P.L (DegPre.lineφ P.toPre F p.g.b) (DegPre.lineε j))) (hv : v.IsGen) :
    ∃ κ : F, κ ≠ 0 ∧ GenRel (F := F) w v (LB.pullGen _ _ _ v₀ (spMap f)) κ ∧
      ∀ (α : a.D₀.X) (s₀ : SecBMod a.D₀ j α) (s₀' : SecBMod a.D₀ j (α + q₀.y)),
        IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ s₀' →
        PhiRel P.toPre F j p v (constFam hW F hG hj α s₀)
          ((κ * toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q₀.y α / j)) •
            constFam hW F hG hj (α + q₀.y) s₀') := by
  have hm : p.g.b.left ≫ φ = spMap f ≫ q₀.g.b.left := ((hp 0).1 2).trans hq.2.1
  obtain ⟨κ, hκ⟩ := exists_genRel_line hW hm j hv hv₀
  refine ⟨κ, κ.ne_zero, hκ, fun α s₀ s₀' h₀ => ?_⟩
  have H := phiRel_constFam hW hG hj (hy.trans (congrArg e hq.1)) hm hv₀ hv hκ
    (ξ := Units.mk0 _ (toF_X_ne_zero (k := k) F) ^ (a.be q₀.y α / j)) (fun y J₀ J hJ₀ hJ => by
      refine (((ArcTransport.genRel_val ((isGen_iff w).1 hW.2.1) a.D₀.P.isLB P.toPre.P.isLB (p.g.isGen (e α))
        (q.g.isGen α) _).1 ?_).2 y J₀ J hJ₀ hJ).trans (congrArg _ ((val_corr hJ₀ (hq.2.2 α) (𝟙 _)).trans
          ((val_pull hJ₀ _ _ _).trans (congrArg (fun r => val (L := a.D₀.P.L) (q₀.g.s α) r y J₀)
            (Category.id_comp _)))))
      rw [Units.val_zpow_eq_zpow_val, ← hq.1]
      exact hp α) h₀
  rwa [Units.val_mul, Units.val_zpow_eq_zpow_val] at H
end GlobalTheory
