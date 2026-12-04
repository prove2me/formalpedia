-- Prove2me | solution 1 for GlobalTheory.ArcDataDescent.genRel_pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:57.928702+00:00
-- url     : https://prove2.me/submissions/1a690400-cdc3-4870-b105-ee7dff0462e4

import Mathlib
import Definitions.hex_54.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TranslationBySection
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfFieldExtension
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Theorems.hex_3e.hex_3d.Thm_GlobalTheory_ArcDataDescent_valF_pullGen
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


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
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {F F' : Type} [Field F] [Field F'] {B B₀ : Scheme.{0}} {M : LB B} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution (σ : F →+* F') {φ : B ⟶ B₀} (w : LB.Iso M (M₀.pull φ)) {pt : K → (Sp F ⟶ B)}
    {pt₀ : K → (Sp F ⟶ B₀)} (t : LB.Gen (LB.LinComb M pt ε)) (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)) (x : F) :
    GenRel w (LB.pullGen M pt ε t (spMap σ)) (LB.pullGen M₀ pt₀ ε t₀ (spMap σ)) (σ x) ↔ GenRel w t t₀ x := by
  have := ArcExt.epi_spMap σ
  have z : Sp F' := (default : PrimeSpectrum F')
  have e₁ : (∀ k, (spMap σ ≫ pt k) ≫ φ = spMap σ ≫ pt₀ k) ↔ ∀ k, pt k ≫ φ = pt₀ k :=
    forall_congr' fun k => by rw [Category.assoc, cancel_epi]
  refine (and_congr_left fun _ => e₁).trans (and_congr_right fun hp => forall_congr' fun j => forall_congr' fun j₀ => ?_)
  have e₂ : ∀ k, ⊤ ≤ (spMap σ ≫ pt k) ⁻¹ᵁ (LB.div (M₀.pull φ) M).U (fun _ => j₀ k, j k) ↔
      ⊤ ≤ pt k ⁻¹ᵁ (LB.div (M₀.pull φ) M).U (fun _ => j₀ k, j k) := fun k =>
    (top_le_iff_mem _ _ z).trans (top_le_iff_mem (pt k) _ (spMap σ z)).symm
  refine (imp_congr_left (forall_congr' e₂)).trans (imp_congr_right fun h => ?_)
  have h' := fun k => (top_le_iff_mem (pt k) _ (spMap σ z)).1 (h k)
  rw [valF_pullGen σ t j z fun k => (h' k).2, valF_pullGen σ t₀ j₀ z fun k => by
    rw [← hp k]; exact mem_pull.1 (h' k).1, ← σ.injective.eq_iff, map_mul, map_mul, map_prod]
  refine Eq.congr rfl (congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun k _ => ?_)) rfl)
  rw [map_zpow₀, ArcExt.valF_ext σ (pt k) _ (h k)]
end GlobalTheory.ArcDataDescent
