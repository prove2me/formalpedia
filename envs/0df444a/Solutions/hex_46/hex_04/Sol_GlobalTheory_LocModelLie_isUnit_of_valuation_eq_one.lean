-- Prove2me | solution 1 for GlobalTheory.LocModelLie.isUnit_of_valuation_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:10.048183+00:00
-- url     : https://prove2.me/submissions/e9bf34fc-3f71-4246-be09-36bc7a5eef71

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrime
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.LocModelLie
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.LocModelLie
theorem _root_.solution (𝔭 : HeightOneSpectrum (𝓞 K))
    (hR : ∀ r : R, 𝔭.valuation K (algebraMap R K r) ≤ 1) {r : R} (hr : 𝔭.valuation K (algebraMap R K r) = 1) :
    IsUnit r := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu : ∀ u : Rˣ, 𝔭.valuation K (algebraMap R K u) = 1 := fun u => by
    refine eq_one_of_one_le_mul_left (hR (u : R)) (hR (u⁻¹ : Rˣ)) ?_
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hlt : 𝔭.valuation K (algebraMap R K ϖ) ≠ 1 := fun h1 => by
    have hall : ∀ s : R, s ≠ 0 → 𝔭.valuation K (algebraMap R K s) = 1 := fun s hs => by
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hϖ
      rw [map_mul, map_mul, map_pow, map_pow, hu, h1, one_pow, _root_.mul_one]
    obtain ⟨π, hπ⟩ := 𝔭.valuation_exists_uniformizer K
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) π
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_div, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    · rw [map_div₀, hall a ha, hall b (nonZeroDivisors.ne_zero hb), div_one, ← WithZero.exp_zero,
        WithZero.exp_inj] at hπ
      omega
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hr
    exact zero_ne_one hr
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
  rw [map_mul, map_mul, map_pow, map_pow, hu, _root_.one_mul] at hr
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  · exact absurd ((pow_eq_one_iff_of_nonneg zero_le hn.ne').1 hr) hlt
end GlobalTheory.LocModelLie
