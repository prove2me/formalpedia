-- Prove2me | solution 1 for GlobalTheory.ZH.MinorModel.classical_points_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:56.823725+00:00
-- url     : https://prove2.me/submissions/ed149332-adb6-4654-acbf-f780a645c4f2

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsRegular
import Theorems.hex_2a.hex_a1.Thm_GlobalTheory_ZH_MinorModel_locallyOfFiniteType_int
import Theorems.hex_72.hex_67.Thm_GlobalTheory_ZH_MinorModel_flat_int
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_14.hex_8c.Thm_GlobalTheory_regular_of_bounded_at_padicAlgCl_points
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorModel
namespace GlobalTheory.ZH.MinorModel
theorem _root_.solution :
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [Algebra.FiniteType ℤ o] [CharZero Ω] (M : RatModel o Ω)
      (U₀ : M.Z.Opens), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z →
      ((∀ U₁ : M.Z.Opens, U₁ ≤ U₀ → (U₁ : Set M.Z).Nonempty → ∀ z : M.Z, IsClosed ({z} : Set M.Z) →
        (∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y) ∧
        ∀ φ ∈ M.ringOn U₁, (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y →
          ‖M.val (gPt p ≫ y) φ‖ ≤ 1) → φ ∈ M.O z) ∧ JacobsonSpace M.Z) := by
  intro o Ω _ _ _ _ _ M U₀ hn
  haveI := locallyOfFiniteType_int M
  haveI := flat_int M (M.s ≫ spMap (algebraMap ℤ o))
  refine ⟨fun U _ hU z hz => ⟨GlobalTheory.padicAlgCl_integral_points.1 M.Z (M.s ≫ spMap (algebraMap ℤ o)) z hz U hU,
    fun φ hφ hb => ?_⟩, (GlobalTheory.jacobson_closedPoints_tools_int M.Z (M.s ≫ spMap (algebraMap ℤ o))).1⟩
  obtain ⟨f, rfl⟩ := (RatModel.mem_ringOn_iff_exists hU).1 hφ
  obtain ⟨W, ψ, hzW, h⟩ := GlobalTheory.regular_of_bounded_at_padicAlgCl_points.1 M.Z (M.s ≫ spMap (algebraMap ℤ o)) z hz (hn z).2 U f hU
    fun p _ y h1 h2 => (RatModel.val_valF h2 f) ▸ hb p y ⟨h1, h2⟩
  have hWU := M.nonempty_inf ⟨z, hzW⟩ hU
  exact ⟨W, ψ, hzW, (M.valF_resG inf_le_left hWU ψ).symm.trans
    ((congrArg _ h).trans (M.valF_resG inf_le_right hWU f))⟩
end GlobalTheory.ZH.MinorModel
