-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:50:27.918965+00:00
-- url     : https://prove2.me/submissions/5e76ec4e-4882-45ed-97a7-5ebaa9e6715c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_ab.hex_4c.Thm_GlobalTheory_ArcPointDescent_exists_embedding
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_ArcPointDescent_sp_comp
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_d3.hex_b0.Thm_GlobalTheory_ArcPointDescent_frac_ext
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
variable {O' : Type} [CommRing O'] [IsDomain O'] {R₁ : Type} [CommRing R₁] [IsDomain R₁] {g : PowerSeries O' →+* R₁}
  {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c}
variable {W₀ : ValuationSubring ℂ} {Y : Model Xo c (c.V W₀).subtype} {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution (hg : g.Finite) (h : TraitData Y a g y₁) {V F : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    (hV : CDvr V) [Field F] [IsAlgClosed F] [Algebra V F] [FaithfulSMul V F] [Algebra.IsAlgebraic V F]
    (φ : PowerSeries O' →+* V) (hu : ¬ IsUnit (φ PowerSeries.X)) (ka : FractionRing R₁ →+* F)
    (hka : ∀ r, ka (algebraMap R₁ _ (g r)) = algebraMap V F (φ r)) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A) (α : V →+* A) (ψ : A →+* F) (ρ : R₁ →+* A)
      (χ : Sp A ⟶ Y.X), CDvr A ∧ α.Finite ∧ Function.Injective ψ ∧ (∀ v, ψ (α v) = algebraMap V F v) ∧
      (∀ r, ψ (ρ r) = ka (algebraMap R₁ _ r)) ∧ χ ≫ Y.s = spMap (α.comp (φ.comp PowerSeries.C)) ≫ spMap b ∧
      spMap ψ ≫ χ = spMap ka ≫ y₁ ≫ Y.j ∧
      Y.HasArcData a (IsLocalRing.maximalIdeal A) (α.comp (φ.comp PowerSeries.C)) (α (φ PowerSeries.X)) χ := by
  have Fi := FaithfulSMul.algebraMap_injective V F
  have ψi : Function.Injective (ka.comp (algebraMap R₁ (FractionRing R₁))) := ka.injective.comp (IsFractionRing.injective _ _)
  obtain ⟨W, _, _, _, α, ω, ρ, -, hW, αf, ωi, hα, hρ, -⟩ := exists_common hV g hg φ (ka.comp (algebraMap R₁ _)) hka
    g hg φ (ka.comp (algebraMap R₁ _)) hka
  have αi : Function.Injective α := fun x x' e => Fi (by rw [← hα, ← hα, e])
  have ρi : Function.Injective ρ := fun x x' e => ψi (by rw [← hρ, ← hρ, e])
  have hc : ∀ r, ρ (g r) = α (φ r) := fun r => ωi (by rw [hρ, hα, ← hka]; rfl)
  have αl : IsLocalHom α := αf.to_isIntegral.isLocalHom αi
  obtain ⟨gW, hgW⟩ := exists_frac ((algebraMap W (FractionRing W)).comp ρ) ((IsFractionRing.injective W _).comp ρi)
  obtain ⟨ωK, hωK⟩ := exists_frac ω ωi
  obtain ⟨χ, hs, hχ⟩ := exists_ext h hW ρ gW hgW
  obtain ⟨A, _, _, _, io, hA, ioi, iof, hd⟩ := (h.2 W hW ρ gW hgW χ hχ).2
    (by rw [hc]; exact fun hu' => hu (isUnit_of_map_unit α _ hu'))
  obtain ⟨ψ, hψi, hψ⟩ := exists_embedding io ioi iof ω ωi
  have e₁ : ρ.comp (g.comp PowerSeries.C) = α.comp (φ.comp PowerSeries.C) := RingHom.ext fun x => hc _
  rw [e₁] at hs hd
  rw [hc] at hd
  have e : ωK.comp gW = ka := frac_ext fun r => by
    rw [RingHom.comp_apply, hgW, RingHom.comp_apply, hωK, hρ, RingHom.comp_apply]
  refine ⟨A, inferInstance, inferInstance, inferInstance, io.comp α, ψ, io.comp ρ, spMap io ≫ χ, hA, iof.comp αf, hψi,
    fun v => (hψ _).trans (hα v), fun r => (hψ _).trans (hρ r), ?_, ?_, hd⟩
  · rw [Category.assoc, hs, ← Category.assoc, ← spMap_comp]
  · rw [← e, spMap_comp, Category.assoc, hχ, ← Category.assoc, ← Category.assoc, sp_comp hψ, sp_comp hωK]
end GlobalTheory.ArcPointDescent
