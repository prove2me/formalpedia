-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Reg.exists_torsion_point_reducing_to
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:58.223475+00:00
-- url     : https://prove2.me/submissions/21dcf9c4-f418-46f4-a87e-e746e39ce714

import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianTorsionFiniteAndMulNSurjective
import Definitions.hex_f6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLift
import Theorems.hex_ed.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_torsion_point_through
import Theorems.hex_e7.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_ker_ne_bot_of_finite
import Theorems.hex_cf.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_valuationSubring_of_ne_top
import Theorems.hex_dd.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_lift_atPrime
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_factor_of_finite
import Theorems.hex_a6.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_exists_geometric_closedPoint
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_abelian_torsion_finite_and_mulN_surjective
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_semiAbelian_torsion_finite_and_closedPoint_finiteOrder
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.Reg
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg
namespace GlobalTheory.CompanionTheory.Ar.Sl.Reg
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (G : Over (Sp (𝓞 L))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (w : G.left), IsClosed ({w} : Set G.left) → ∃ (N : ℕ) (O : ValuationSubring (AlgebraicClosure L)) (ρ : 𝓞 L →+* O) (y : Over.mk (spMap ρ) ⟶ G), 1 ≤ N ∧ y ^ N = 1 ∧ y.left (IsLocalRing.closedPoint O) = w ∧ ∀ a : 𝓞 L, ((ρ a : O) : AlgebraicClosure L) = algebraMap L (AlgebraicClosure L) (a : L) := by
  intro L _ _ G _ _ hG w hw
  have := hG.smooth
  have := hG.separated
  have := hG.quasiCompact
  let π : Sp (𝓞 L) ⟶ Sp ℤ := spMap (Int.castRingHom (𝓞 L))
  have : LocallyOfFiniteType π := by
    have h1 : (algebraMap ℤ (𝓞 L)).Finite := RingHom.finite_algebraMap.2 inferInstance
    rw [algebraMap_int_eq] at h1
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 h1.finiteType
  obtain ⟨hA, hB⟩ := GlobalTheory.semiAbelian_torsion_finite_and_closedPoint_finiteOrder
    GlobalTheory.abelian_torsion_finite_and_mulN_surjective.1
  obtain ⟨N, hN1, hN⟩ := hB (Sp (𝓞 L)) π G w hw
  have : Finite (G.left.residueField w) :=
    (GlobalTheory.jacobson_closedPoints_tools_int G.left (G.hom ≫ π)).2.1 w hw
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.left.fromSpecResidueField w ≫ G.hom)
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 L →+* G.left.residueField w, CommRingCat.ofHom a = ψ := ⟨ψ.hom, rfl⟩
  have hp0 : RingHom.ker a ≠ ⊥ := ker_ne_bot_of_finite L _ a
  have hpp : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
  have hpm : (RingHom.ker a).IsMaximal := hpp.isMaximal hp0
  obtain ⟨O, ρ, hρL, hρp⟩ := exists_valuationSubring_of_ne_top L (RingHom.ker a) hpp.ne_top
  obtain ⟨ρV, hρV⟩ := exists_lift_atPrime (RingHom.ker a) ρ hρp
  have hV : IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker a)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hp0 _
  obtain ⟨K, _, _, b, r, hb, hbk, hr⟩ := exists_geometric_closedPoint ρ
  obtain ⟨φ, hφ⟩ := exists_factor_of_finite a b (fun x hx => hbk x (hρp x hx))
  have hy₀ : (Spec.map (CommRingCat.ofHom φ) ≫ G.left.fromSpecResidueField w) ≫ G.hom = r ≫ spMap ρ := by
    rw [hb, Category.assoc, ← hψ, ← hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let yG : Over.mk (r ≫ spMap ρ) ⟶ G := Over.homMk _ hy₀
  have hyl : ∀ z, yG.left z = w := fun z =>
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
  have hyN : yG ^ N = 1 := hN K _ yG
    (Set.eq_singleton_iff_unique_mem.2 ⟨⟨IsLocalRing.closedPoint K, hyl _⟩, by rintro _ ⟨z, rfl⟩; exact hyl z⟩)
  obtain ⟨y, hy, hyw⟩ := exists_torsion_point_through (C := AlgebraicClosure L) G hG N
    (fun K _ _ G _ _ hE => hA K G hE N hN1) (algebraMap (𝓞 L) (Localization.AtPrime (RingHom.ker a))) ρV ρ hρV r hr yG hyN
  exact ⟨N, O, ρ, y, hN1, hy, hyw.trans (hyl _), hρL⟩
end GlobalTheory.CompanionTheory.Ar.Sl.Reg
