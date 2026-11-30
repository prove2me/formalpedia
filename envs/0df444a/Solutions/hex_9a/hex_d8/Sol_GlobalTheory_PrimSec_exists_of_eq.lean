-- Prove2me | solution 1 for GlobalTheory.PrimSec.exists_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:27.544332+00:00
-- url     : https://prove2.me/submissions/ee81ed1f-604f-4cec-bb81-c51f61e9a1a0

import Mathlib
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingExistsAssociatedOfSumEqZero
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_PrimSec_app_cst
import Theorems.hex_95.hex_53.Thm_GlobalTheory_PrimSec_mem_basicOpen_cst
import Theorems.hex_5d.hex_6e.Thm_GlobalTheory_PrimSec_mem_basicOpen_iff
import Theorems.hex_55.hex_a4.Thm_GlobalTheory_PrimSec_exists_etale_chart
import Theorems.hex_c5.hex_69.Thm_GlobalTheory_PrimSec_isPrime_map
import Theorems.hex_ca.hex_6d.Thm_GlobalTheory_PrimSec_exists_numerator
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_PrimSec_app_injective
import Theorems.hex_95.hex_d6.Thm_GlobalTheory_PrimSec_nonempty_of_ne_zero
import Theorems.hex_1d.hex_a9.Thm_GlobalTheory_PrimSec_loc_ne_zero
import Theorems.hex_b6.hex_79.Thm_GlobalTheory_etale_mvPolynomial_exists_content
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrimSec
variable {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {X XK : Scheme.{0}} {f : X ⟶ Sp O} {j : XK ⟶ X} {fK : XK ⟶ Sp K}
  (H : IsPullback j fK f (spMap (algebraMap O K))) {M : LB X} (σ : LB.Sec (M.pull j))
include H
namespace GlobalTheory.PrimSec
theorem _root_.solution [Ring.DimensionLEOne O] [IsAlgClosed K] [Smooth f] [GeometricallyIntegral f]
    (hσ : ∃ i, σ.f i ≠ 0) (i : M.ι) {x : X} (hx : x ∈ M.U i)
    (hfx : f x = IsLocalRing.closedPoint O) :
    ∃ (V : X.Opens) (hV : V ≤ M.U i) (c : K) (b : Γ(X, V)), x ∈ V ∧ c ≠ 0 ∧
      (j.app V).hom b = AbLaw.cst fK (j ⁻¹ᵁ V) c * loc σ i hV ∧
      ∃ y ∈ X.basicOpen b, f y = IsLocalRing.closedPoint O := by
  haveI : IsIntegral XK := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨V, hV, hxV, hVU, n, φ, hφ, hφ'⟩ := exists_etale_chart f hx
  have hp := isPrime_map f hV hxV hfx
  have hinj := app_injective H V
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hne : Nonempty (j ⁻¹ᵁ V) :=
    nonempty_of_ne_zero (a := 1) fun h => one_ne_zero (hinj ((map_one _).trans (h.trans (map_zero _).symm)))
  haveI : IsDomain Γ(X, V) := hinj.isDomain _
  obtain ⟨π, b, hπ, hb⟩ := exists_numerator H hV (loc σ i hVU)
  have hπ' : algebraMap O K π ≠ 0 := fun h => hπ (IsFractionRing.injective O K (h.trans (map_zero _).symm))
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact mul_ne_zero ((map_ne_zero _).2 hπ') (loc_ne_zero σ hσ i hVU hne) hb.symm
  letI := (AbLaw.cst f V).toAlgebra
  letI := φ.toAlgebra
  haveI : IsScalarTower O (MvPolynomial (Fin n) O) Γ(X, V) := .of_algebraMap_eq' hφ.symm
  haveI : Algebra.Etale (MvPolynomial (Fin n) O) Γ(X, V) := hφ'
  obtain ⟨ρ, b', e, hb'⟩ := GlobalTheory.etale_mvPolynomial_exists_content O K n Γ(X, V) hp b hb0
  have hρ : algebraMap O K ρ ≠ 0 := fun h => hb0 (by
    rw [e, IsFractionRing.injective O K (h.trans (map_zero _).symm), map_zero, zero_mul])
  refine ⟨V, hVU, (algebraMap O K ρ)⁻¹ * algebraMap O K π, b', hxV, mul_ne_zero (inv_ne_zero hρ) hπ', ?_, ?_⟩
  · rw [map_mul, _root_.mul_assoc, ← hb, e, map_mul]
    change _ = _ * ((j.app V).hom (AbLaw.cst f V ρ) * _)
    rw [app_cst H.w, ← _root_.mul_assoc, ← map_mul, inv_mul_cancel₀ hρ, map_one, _root_.one_mul]
  · obtain ⟨y, hy⟩ := hV.isoSpec.hom.surjective
      (⟨(IsLocalRing.maximalIdeal O).map (AbLaw.cst f V), hp⟩ : PrimeSpectrum Γ(X, V))
    have hy' : (hV.primeIdealOf y).asIdeal = (IsLocalRing.maximalIdeal O).map (AbLaw.cst f V) :=
      congrArg PrimeSpectrum.asIdeal hy
    refine ⟨y.1, (mem_basicOpen_iff hV y b').2 (hy' ▸ hb'), ?_⟩
    refine PrimeSpectrum.ext (((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le (f y.1).isPrime.ne_top
      fun a ha => ?_).symm)
    by_contra h
    exact (mem_basicOpen_iff hV y _).1 ((mem_basicOpen_cst f V a y.2).2 h) (hy' ▸ Ideal.mem_map_of_mem _ ha)
end GlobalTheory.PrimSec
