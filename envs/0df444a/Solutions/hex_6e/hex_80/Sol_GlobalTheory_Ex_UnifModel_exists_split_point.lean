-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.exists_split_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:40.818013+00:00
-- url     : https://prove2.me/submissions/cded54db-55f9-4dd4-b1f8-1e51d8bd70ca

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_a0.hex_b2.Thm_GlobalTheory_Ex_UnifModel_polAt_of_point
import Theorems.hex_82.hex_81.Thm_GlobalTheory_Ex_UnifModel_exists_finset_point
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_Ex_UnifModel_exists_split
import Theorems.hex_19.hex_3b.Thm_GlobalTheory_Ex_UnifModel_epi_spMap
import Theorems.hex_2e.hex_85.Thm_GlobalTheory_Ex_UnifModel_exists_finiteType
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_0c.hex_19.Thm_GlobalTheory_model_point_extends
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W] [CharZero W] (F : Type) [Field F] [IsAlgClosed F] [Algebra W F]
    [FaithfulSMul W F] [Algebra.IsAlgebraic W F] (y : Sp F ⟶ Xo.XF c) (b : O →+* W)
    (hy : y ≫ Y.j ≫ Y.s = spMap (algebraMap W F) ≫ spMap b) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (f : W →+* V) (i : V →+* F)
      (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V)) (_ : SABMap t Y.t χ), IsAdicComplete (IsLocalRing.maximalIdeal V) V ∧
      f.Finite ∧ Function.Injective i ∧ (∀ x, i (f x) = algebraMap W F x) ∧ spMap i ≫ χ = y ≫ Y.j ∧
      GlobalTheory.LN.PolAt t (jK V) ∧ GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal V) := by
  obtain ⟨p, hp⟩ := exists_finiteType Xo c
  obtain ⟨s, hs⟩ := exists_finset_point p y
  obtain ⟨W₁, d₁, c₁, -, f₁, -, -, hW₁, -⟩ := exists_complete_dvr_finite_subalgebra W F s
  have i₁ : Function.Injective (algebraMap W₁ F) := Subtype.val_injective
  let β₁ : FractionRing W₁ →+* F := IsFractionRing.lift i₁
  have hβ₁ : ∀ x, β₁ (algebraMap W₁ _ x) = algebraMap W₁ F x := IsFractionRing.lift_algebraMap i₁
  obtain ⟨y₁, hy₁⟩ := hs _ β₁ fun x hx => by
    obtain ⟨u, hu, v, hv, h0, e⟩ := hW₁ x hx
    refine ⟨algebraMap W₁ _ ⟨u, hu⟩ / algebraMap W₁ _ ⟨v, hv⟩, ?_⟩
    rw [map_div₀, hβ₁, hβ₁]
    exact (div_eq_iff h0).2 e.symm
  have := epi_spMap β₁
  obtain ⟨χ₁, t₁, m₁, -, h₁, -⟩ := model_point_extends E H D l Xo c O β Y W₁ (FractionRing W₁)
    ((algebraMap W W₁).comp b) y₁ (by
      rw [← cancel_epi (spMap β₁), reassoc_of% hy₁, hy, ← Category.assoc, spMap_comp hβ₁,
        spMap_comp (d := (algebraMap W F).comp b) fun _ => rfl]
      exact (spMap_comp fun _ => rfl).symm)
  have : CharZero F := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective W F)
  have : Algebra.IsAlgebraic W₁ F := Algebra.IsAlgebraic.extendScalars (R := W)
    (FaithfulSMul.algebraMap_injective W W₁)
  obtain ⟨W₂, d₂, c₂, f₂, hsp⟩ := exists_split W₁ F t₁.G t₁.semi
  obtain ⟨PP', cub, sym, adj, prim, m₂, -⟩ := sabPull CubePf.cubePull (spMap (algebraMap W₁ W₂)) t₁
  obtain ⟨m, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₁ m₂
  have j₂ : Function.Injective ((algebraMap W₂ (FractionRing W₂)).comp (algebraMap W₁ W₂)) :=
    (IsFractionRing.injective W₂ _).comp fun _ _ h => i₁ (congrArg (fun z : W₂ => (z : F)) h)
  let gm₂ : FractionRing W₁ →+* FractionRing W₂ := IsFractionRing.lift j₂
  refine ⟨W₂, inferInstance, inferInstance, d₂, (algebraMap W₁ W₂).comp (algebraMap W W₁), algebraMap W₂ F,
    spMap (algebraMap W₁ W₂) ≫ χ₁, _, m, c₂,
    (RingHom.finite_algebraMap.2 f₂).comp (RingHom.finite_algebraMap.2 f₁), Subtype.val_injective, fun _ => rfl, ?_,
    polAt_of_point Y _ _ (spMap gm₂ ≫ y₁) ?_ _ m, hsp⟩
  · rw [← hy₁, Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc, spMap_comp hβ₁]
    exact congrArg (· ≫ χ₁) (spMap_comp fun _ => rfl)
  · rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc, spMap_comp (IsFractionRing.lift_algebraMap j₂)]
    exact congrArg (· ≫ χ₁) (spMap_comp fun _ => rfl)
end GlobalTheory.Ex.UnifModel
