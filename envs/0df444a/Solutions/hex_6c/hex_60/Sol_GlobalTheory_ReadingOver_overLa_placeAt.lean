-- Prove2me | solution 1 for GlobalTheory.ReadingOver.overLa_placeAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:14.899714+00:00
-- url     : https://prove2.me/submissions/89ffcdaf-fd78-4e2d-9030-a3f62a78c2a5

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_3b.hex_97.Thm_GlobalTheory_ReadingOver_inV_of_valV_le_one
import Theorems.hex_dd.hex_bf.Thm_GlobalTheory_ReadingOver_vV_zpow
import Theorems.hex_c4.hex_a0.Thm_GlobalTheory_ReadingOver_valV_le_one_of_inV
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
section Field
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (φ : F →+* ℂ_[p])
private theorem portHelperd45d1f3f438a [NumberField F] (a : 𝓞 F) : a ∈ (placeAt φ).asIdeal ↔ ‖φ (a : F)‖ < 1 := Iff.rfl
end Field
end GlobalTheory.GeoTie
end
end


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
section Field
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (φ : F →+* ℂ_[p])
private theorem portHelperf2883ea7c665 (a : 𝓞 F) : ‖φ (a : F)‖ ≤ 1 := by
  have hx : IsIntegral ℤ (φ (a : F)) := by
    convert map_isIntegral_int φ a.isIntegral_coe
    exact Subsingleton.elim _ _
  have h1 : IsIntegral (NormedField.valuation (K := ℂ_[p])).integer (φ (a : F)) := hx.tower_top
  have h3 : ‖φ (a : F)‖₊ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral h1
  exact_mod_cast h3
end Field
end GlobalTheory.GeoTie
end
end


section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ReadingOver
open GlobalTheory.GoodPts
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])
private theorem portHelper48799941cf78 {x : F} (hx : (placeAt φ).valuation F x ≤ 1) : ‖φ x‖ ≤ 1 := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (placeAt φ) x hx
  have hd : ‖φ ((d : 𝓞 F) : F)‖ = 1 := le_antisymm (GlobalTheory.GeoTie.portHelperf2883ea7c665 φ _) (not_lt.1 d.2)
  have h2 := congrArg (fun t => ‖φ t‖) hnd
  simp only [map_mul, norm_mul] at h2
  have h3 : ‖φ x‖ * ‖φ ((d : 𝓞 F) : F)‖ = ‖φ (n : F)‖ := h2
  rw [hd, mul_one] at h3
  rw [h3]; exact GlobalTheory.GeoTie.portHelperf2883ea7c665 φ n
end GlobalTheory.ReadingOver
end
end


section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ReadingOver
open GlobalTheory.GoodPts
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])
variable (T : CDVR)
variable {T}
private theorem portHelpere1897376ba6f {io : F →+* T.Fr} {k : T.Fr →+* ℂ_[p]} (hR : IsReading φ T io k) :
    ∃ e : ℕ, OverLa (placeAt φ) T.V io e := by
  set P := placeAt φ with hP
  have key : ∀ y : T.Fr, valV T.V y ≤ 1 ↔ ‖k y‖ ≤ 1 := fun y =>
    ⟨fun h => (hR.int y).2 (inV_of_valV_le_one T h), fun h => valV_le_one_of_inV T ((hR.int y).1 h)⟩
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  have hπ1 : P.intValuation π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hπn : ‖φ (π : F)‖ < 1 := (GlobalTheory.GeoTie.portHelperd45d1f3f438a φ π).1 ((P.intValuation_lt_one_iff_mem π).1 hπ1)
  have hπ0 : (π : F) ≠ 0 := by
    intro h
    have h' : π = 0 := by exact_mod_cast h
    rw [h', map_zero] at hπ
    exact WithZero.exp_ne_zero.symm hπ
  have hνπ : P.valuation F (π : F) = WithZero.exp (-1) := by
    rw [← hπ]; exact HeightOneSpectrum.valuation_of_algebraMap P π
  set x := io (π : F) with hx
  have hx0 : x ≠ 0 := (map_ne_zero io).2 hπ0
  have hkx : ‖k x‖ < 1 := by rw [hx, hR.comp]; exact hπn
  have hvx1 : valV T.V x < 1 := by
    refine lt_of_le_of_ne ((key x).2 hkx.le) fun h1 => ?_
    have h2 : valV T.V x⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
    have h3 := (key _).1 h2
    rw [map_inv₀, norm_inv] at h3
    have h4 : 0 < ‖k x‖ := norm_pos_iff.2 ((map_ne_zero k).2 hx0)
    exact absurd h3 (not_le.2 ((one_lt_inv₀ h4).2 hkx))
  have hvx : 0 < vV T.V x := by
    have h := (WithZero.log_lt_log (valV_ne_zero hx0) one_ne_zero).2 hvx1
    rw [WithZero.log_one] at h
    simp only [vV]; omega
  refine ⟨(vV T.V x).toNat, by omega, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [vV, vLa]
  set n := vLa P a with hn
  set b := a * (π : F) ^ (-n) with hb
  have hb0 : b ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hπ0)
  have hνa : P.valuation F a = WithZero.exp (-n) := by
    rw [hn, vLa, neg_neg, WithZero.exp_log ((P.valuation F).ne_zero_iff.2 ha)]
  have hνb : P.valuation F b = 1 := by
    rw [hb, map_mul, map_zpow₀, hνa, hνπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have hkb : ‖k (io b)‖ ≤ 1 := by rw [hR.comp]; exact GlobalTheory.ReadingOver.portHelper48799941cf78 φ hνb.le
  have hkb' : ‖k (io b)⁻¹‖ ≤ 1 := by
    rw [← map_inv₀, hR.comp]
    exact GlobalTheory.ReadingOver.portHelper48799941cf78 φ (by rw [map_inv₀, hνb, inv_one])
  have hvb1 : valV T.V (io b) = 1 := by
    have h1 := (key _).2 hkb
    have h2 := (key _).2 hkb'
    rw [map_inv₀] at h2
    have hv0 : valV T.V (io b) ≠ 0 := valV_ne_zero ((map_ne_zero io).2 hb0)
    have h3 : valV T.V (io b) * (valV T.V (io b))⁻¹ ≤ valV T.V (io b) * 1 := mul_le_mul_right h2 _
    rw [mul_inv_cancel₀ hv0, mul_one] at h3
    exact le_antisymm h1 h3
  have hvb : vV T.V (io b) = 0 := by simp [vV, hvb1]
  have hab : io a = io b * x ^ n := by
    rw [hx, ← map_zpow₀, ← map_mul, hb, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
  rw [hab, vV_mul ((map_ne_zero io).2 hb0) (zpow_ne_zero _ hx0), hvb, vV_zpow, Int.toNat_of_nonneg hvx.le]
  ring
end GlobalTheory.ReadingOver
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReadingOver
open GlobalTheory.GoodPts
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])
variable (T : CDVR)
variable {T}

theorem solution : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ_[p]) (T : CDVR)
    (io : F →+* T.Fr) (k : T.Fr →+* ℂ_[p]), IsReading φ T io k → ∃ e : ℕ, OverLa (placeAt φ) T.V io e := fun _ _ _ _ _ φ _ _ _ hR => GlobalTheory.ReadingOver.portHelpere1897376ba6f φ hR
