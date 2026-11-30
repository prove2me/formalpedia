-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaC.exists_unit_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:32.53267+00:00
-- url     : https://prove2.me/submissions/59221ff6-d867-4784-898e-a5ab65ceef1a

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_92.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtDivOfIsGenAt
import Theorems.hex_05.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_ValAt_one
import Theorems.hex_14.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_exists_section
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaC
theorem _root_.solution (hξ : IsCptGen ξ) {q : X} (h : genPt ξ ⤳ q) {a : Ω} (ha : unitAt ξ ⟨q, h⟩ a)
    (M : X.Opens) (hM : q ∈ M) :
    ∃ (N : X.Opens) (hq : q ∈ N) (v : Γ(X, N)), N ≤ M ∧ IsUnit v ∧
      genMap ξ ⟨q, h⟩ (X.presheaf.germ N q hq v) = a := by
  obtain ⟨N₁, h₁, v, l₁, e₁⟩ := exists_section h ha.2.1 M hM
  obtain ⟨N₂, h₂, w, l₂, e₂⟩ := exists_section h ha.2.2 M hM
  let i₁ : N₁ ⊓ N₂ ⟶ N₁ := homOfLE inf_le_left
  let i₂ : N₁ ⊓ N₂ ⟶ N₂ := homOfLE inf_le_right
  have hq : q ∈ N₁ ⊓ N₂ := ⟨h₁, h₂⟩
  have g₁ : X.presheaf.germ (N₁ ⊓ N₂) q hq (X.presheaf.map i₁.op v) = X.presheaf.germ N₁ q h₁ v :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have g₂ : X.presheaf.germ (N₁ ⊓ N₂) q hq (X.presheaf.map i₂.op w) = X.presheaf.germ N₂ q h₂ w :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have one : X.presheaf.germ (N₁ ⊓ N₂) q hq (X.presheaf.map i₁.op v * X.presheaf.map i₂.op w) =
      X.presheaf.germ (N₁ ⊓ N₂) q hq 1 := by
    apply hξ.inj ⟨q, h⟩
    rw [map_mul, g₁, g₂, map_mul, e₁, e₂, mul_inv_cancel₀ ha.1, map_one, map_one]
  obtain ⟨N₃, h₃, j₁, j₂, e₃⟩ := TopCat.Presheaf.germ_eq X.presheaf q hq hq _ _ one
  have hj : j₁ = j₂ := Subsingleton.elim _ _
  subst hj
  refine ⟨N₃, h₃, X.presheaf.map (j₁ ≫ i₁).op v, (leOfHom (j₁ ≫ i₁)).trans l₁, ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one (X.presheaf.map (j₁ ≫ i₂).op w) ?_
    rw [map_mul, map_one] at e₃
    simpa [op_comp, Functor.map_comp] using e₃
  · rw [TopCat.Presheaf.germ_res_apply, e₁]
end GlobalTheory.CompanionTheory.Ar.Flat.GagaC
