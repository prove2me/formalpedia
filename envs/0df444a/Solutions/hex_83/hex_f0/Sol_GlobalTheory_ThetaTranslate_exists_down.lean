-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:16.585661+00:00
-- url     : https://prove2.me/submissions/5a8affcb-2426-4c91-a2d9-235fec44f280

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_c4.hex_f3.Thm_GlobalTheory_ThetaTranslate_base_comm
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_ArcTransport_base_comm
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  {F : Type} [Field F] [Algebra (FractionRing (PowerSeries k)) F]
  {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀] {f : k₀ →+* F}
  {m : TF (R := PowerSeries k) F ⟶ P.toPre.P.A} {m₀ : TF (R := k) k₀ ⟶ a.D₀.P.A}
  (hm : m.left ≫ φ = spMap f ≫ m₀.left)
include hW hm
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution : ∃ h : (DegPre.BF P.toPre F).left ⟶ (DegPre.BF a.D₀ k₀).left,
    h ≫ (DegPre.prB a.D₀ k₀).left = (DegPre.prB P.toPre F).left ≫ φ ∧
    h ≫ (DegPre.trPt a.D₀ k₀ m₀).left = (DegPre.trPt P.toPre F m).left ≫ h ∧
    (DegPre.zF P.toPre F).left ≫ h = spMap f ≫ (DegPre.zF a.D₀ k₀).left := by
  let T : Over (Spec (CommRingCat.of k)) := Over.mk ((DegPre.BF P.toPre F).hom ≫ spMap (PowerSeries.C (R := k)))
  let σ : T ⟶ TF (R := k) k₀ := Over.homMk (strF P.toPre F ≫ spMap f) (by
    refine (Category.assoc _ _ _).trans ((congrArg (strF P.toPre F ≫ ·) (base_comm hW hm)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ spMap (PowerSeries.C (R := k))) (Over.w (fst (TF (R := PowerSeries k) F) P.toPre.P.A))))
  let h : T ⟶ DegPre.BF a.D₀ k₀ := lift σ (pushHom hW.1 _ (DegPre.prB P.toPre F))
  have h₁ : h ≫ fst _ _ = σ := lift_fst _ _
  have h₂ : h ≫ DegPre.prB a.D₀ k₀ = pushHom hW.1 _ (DegPre.prB P.toPre F) := lift_snd _ _
  have g₁ : h.left ≫ strF a.D₀ k₀ = strF P.toPre F ≫ spMap f := congrArg (fun q => q.left) h₁
  have g₂ : h.left ≫ (DegPre.prB a.D₀ k₀).left = (DegPre.prB P.toPre F).left ≫ φ := congrArg (fun q => q.left) h₂
  have h₃ : σ ≫ m₀ = pushHom hW.1 _ (fst (TF (R := PowerSeries k) F) P.toPre.P.A ≫ m) := Over.OverMorphism.ext (by
    show (strF P.toPre F ≫ spMap f) ≫ m₀.left = (strF P.toPre F ≫ m.left) ≫ φ
    rw [Category.assoc, Category.assoc, hm])
  have h₄ : h ≫ DegPre.trPt a.D₀ k₀ m₀ ≫ DegPre.prB a.D₀ k₀ =
      pushHom hW.1 _ (DegPre.trPt P.toPre F m ≫ DegPre.prB P.toPre F) := by
    rw [tr_pr, tr_pr, map_mul, MonObj.comp_mul, h₂, ← Category.assoc, h₁, h₃]
  have t₀ : (DegPre.trPt a.D₀ k₀ m₀).left ≫ strF a.D₀ k₀ = strF a.D₀ k₀ :=
    congrArg (fun q => q.left) (tr_fst a.D₀ k₀ m₀)
  have t₁ : (DegPre.trPt P.toPre F m).left ≫ strF P.toPre F = strF P.toPre F :=
    congrArg (fun q => q.left) (tr_fst P.toPre F m)
  have z₀ : (DegPre.zF a.D₀ k₀).left ≫ strF a.D₀ k₀ = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF a.D₀ k₀ ≫ _ = _)
  have z₁ : (DegPre.zF P.toPre F).left ≫ strF P.toPre F = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF P.toPre F ≫ _ = _)
  have y₀ : (DegPre.zF a.D₀ k₀).left ≫ (DegPre.prB a.D₀ k₀).left = (TF (R := k) k₀).hom ≫ eSec a.D₀.P.A :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.zF a.D₀ k₀ ≫ _ = _)
  have y₁ : (DegPre.zF P.toPre F).left ≫ (DegPre.prB P.toPre F).left =
      (TF (R := PowerSeries k) F).hom ≫ eSec P.toPre.P.A :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.zF P.toPre F ≫ _ = _)
  refine ⟨h.left, g₂, (isPullback_prB a.D₀ k₀).hom_ext ?_ ?_, (isPullback_prB a.D₀ k₀).hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, g₂, ← Category.assoc (DegPre.trPt P.toPre F m).left]
    exact congrArg (fun q => q.left) h₄
  · rw [Category.assoc, Category.assoc, t₀, g₁, ← Category.assoc, t₁]
  · rw [Category.assoc, Category.assoc, g₂, y₀, ← Category.assoc, y₁, Category.assoc, he, ← Category.assoc,
      ← base_comm hW hm]
    exact Category.assoc _ _ _
  · rw [Category.assoc, Category.assoc, g₁, z₀, ← Category.assoc, z₁]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
end GlobalTheory.ThetaTranslate
