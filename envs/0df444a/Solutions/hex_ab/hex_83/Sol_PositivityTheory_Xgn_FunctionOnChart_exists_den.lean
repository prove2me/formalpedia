-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionOnChart.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:39.463488+00:00
-- url     : https://prove2.me/submissions/d984ad4b-bb0f-4ce9-a077-324708da5b22

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionOnChart
variable {Ω : Type} [Field Ω] {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
namespace PositivityTheory.Xgn.FunctionOnChart
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] (T : Set Ω)
    (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin o T) :
    ∀ x ∈ Algebra.adjoin O T, ∃ s : A, s ∉ m ∧ x * algebraMap A Ω s ∈ Algebra.adjoin o T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem t ht =>
    refine ⟨1, m.primeCompl.one_mem, ?_⟩
    rw [map_one, _root_.mul_one]
    exact Algebra.subset_adjoin ht
  | algebraMap z =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj m.primeCompl z
    refine ⟨s, s.2, ?_⟩
    have h' := congrArg (algebraMap O Ω) h
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h'
    rw [h']
    exact hA a
  | add x z _ _ hx hz =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨s * t, m.primeCompl.mul_mem hs ht, ?_⟩
    have e : (x + z) * algebraMap A Ω (s * t) =
        x * algebraMap A Ω s * algebraMap A Ω t + z * algebraMap A Ω t * algebraMap A Ω s := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem hx (hA t)) (mul_mem hz (hA s))
  | mul x z _ _ hx hz =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨s * t, m.primeCompl.mul_mem hs ht, ?_⟩
    have e : (x * z) * algebraMap A Ω (s * t) =
        x * algebraMap A Ω s * (z * algebraMap A Ω t) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hx hz
end PositivityTheory.Xgn.FunctionOnChart
