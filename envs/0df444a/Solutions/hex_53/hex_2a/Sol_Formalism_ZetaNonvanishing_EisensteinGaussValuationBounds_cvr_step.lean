-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:21:34.255204+00:00
-- url     : https://prove2.me/submissions/da8e4904-f54f-470c-9b41-5ac71e8480c8

import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_74.hex_3f.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_GaussRam
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f8.hex_df.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LemmaCRam
import Theorems.hex_e0.hex_99.Thm_Formalism_ZetaNonvanishing_EisensteinGaussValuationBounds_cvr_gaussV_letter
import Theorems.hex_fc.hex_e3.Thm_Formalism_NOK_gaussValC
import Theorems.hex_75.hex_b1.Thm_Formalism_NOK_gaussValMul
import Theorems.hex_74.hex_68.Thm_Formalism_NOK_gaussValUnit
import Theorems.hex_65.hex_22.Thm_Formalism_NOK_minLeGaussValAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply


section
namespace Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
private theorem gaussV_pow {x : ℝ} (hx : 0 < x) (f : PowerSeries O) (n : ℕ) :
    gaussV x (f ^ n) = n * gaussV x f := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact gaussValUnit O x hx.le 1 isUnit_one
  | succ n ih => rw [pow_succ, gaussValMul O x hx, ih, Nat.cast_succ, add_mul, one_mul]
private theorem gaussV_prod_range {x : ℝ} (hx : 0 < x) (f : ℕ → PowerSeries O) (n : ℕ) :
    gaussV x (∏ s ∈ Finset.range n, f s) = ∑ s ∈ Finset.range n, gaussV x (f s) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, Finset.sum_range_zero]
    exact gaussValUnit O x hx.le 1 isUnit_one
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, gaussValMul O x hx, ih]
private theorem gaussV_C_pow_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    gaussV x (PowerSeries.C (ϖ ^ n)) = n := by
  rw [gaussValC O x hx, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
  simp
end
end Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
end

set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (he : 1 ≤ e) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O)
    (hEis : ∀ s, EisE ϖ e (E s) (ℓ ^ s))
    (hu : ∀ s, IsUnit (u s)) {ell g a b₀ b₁ s₀ s₁ k : ℕ} (hs : s₀ < s₁)
    (hmem : PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀ ∈
      Ideal.span {PowerSeries.C (ϖ ^ k), (u s₁ * (E s₁ : PowerSeries O)) ^ b₁})
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ e)
    (hlt : (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ < b₁ * τ) :
    (k : ℝ) ≤ (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ0 : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hpow1 : (0:ℝ) < (ℓ:ℝ) ^ s₁ := pow_pos hℓ0 _
  have hpne : (ℓ:ℝ) ^ s₁ ≠ 0 := hpow1.ne'
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = τ / (ℓ:ℝ) ^ s₁ := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hxdef]; exact div_pos hτ0 hpow1
  have hxl : x * (ℓ:ℝ) ^ s₁ = τ := by rw [hxdef]; field_simp
  have key : (ℓ:ℝ) ^ s₀ * ℓ ≤ (ℓ:ℝ) ^ s₁ := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by exact_mod_cast hℓ1) hs
  have hM := gaussValMul O x hx
  have hF : ∀ s, gaussV x (u s * (E s : PowerSeries O)) ≤ (e : ℝ≥0∞) := by
    intro s
    rw [cvr_gaussV_letter hϖ he hx hℓ1 (E s) (u s) s (hEis s) (hu s), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hF1 : gaussV x (u s₁ * (E s₁ : PowerSeries O)) = ENNReal.ofReal τ := by
    rw [cvr_gaussV_letter hϖ he hx hℓ1 (E s₁) (u s₁) s₁ (hEis s₁) (hu s₁), hxl, min_eq_right hτ1]
  have hF0 : gaussV x (u s₀ * (E s₀ : PowerSeries O)) ≤ ENNReal.ofReal (τ / ℓ) := by
    rw [cvr_gaussV_letter hϖ he hx hℓ1 (E s₀) (u s₀) s₀ (hEis s₀) (hu s₀)]
    apply ENNReal.ofReal_le_ofReal
    refine (min_le_right _ _).trans ?_
    rw [le_div_iff₀ hℓ0, ← hxl, mul_assoc]
    exact mul_le_mul_of_nonneg_left key hx.le
  have hval : gaussV x (PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀) =
      (a : ℝ≥0∞) + 2 * ∑ s ∈ Finset.range ell, (g : ℝ≥0∞) * gaussV x (u s * (E s : PowerSeries O)) +
        b₀ * gaussV x (u s₀ * (E s₀ : PowerSeries O)) := by
    rw [hM (PowerSeries.C (ϖ ^ a) * (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2),
      hM (PowerSeries.C (ϖ ^ a)), gaussV_C_pow_irreducible hϖ hx.le]
    simp only [gaussV_pow hx, gaussV_prod_range hx, Nat.cast_ofNat]
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hmem
  have hlow := minLeGaussValAdd O x (c * PowerSeries.C (ϖ ^ k))
    (d * (u s₁ * (E s₁ : PowerSeries O)) ^ b₁)
  rw [hcd, hval] at hlow
  have hA : (k : ℝ≥0∞) ≤ gaussV x (c * PowerSeries.C (ϖ ^ k)) := by
    rw [hM, gaussV_C_pow_irreducible hϖ hx.le]; exact le_add_self
  have hB : ENNReal.ofReal (b₁ * τ) ≤ gaussV x (d * (u s₁ * (E s₁ : PowerSeries O)) ^ b₁) := by
    rw [hM, gaussV_pow hx, hF1, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact le_add_self
  have hτℓ : (0:ℝ) ≤ τ / ℓ := div_nonneg hτ0.le hℓ0.le
  have hup : (a : ℝ≥0∞) + 2 * ∑ s ∈ Finset.range ell, (g : ℝ≥0∞) * gaussV x (u s * (E s : PowerSeries O)) +
        b₀ * gaussV x (u s₀ * (E s₀ : PowerSeries O)) ≤
      ENNReal.ofReal ((a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ) := by
    calc _ ≤ (a : ℝ≥0∞) + 2 * ∑ s ∈ Finset.range ell, (g : ℝ≥0∞) * (e : ℝ≥0∞) +
          b₀ * ENNReal.ofReal (τ / ℓ) := by
          gcongr with s _
          all_goals first | exact hF s | exact hF0
      _ = ENNReal.ofReal ((a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ) := by
          have h1 : (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ =
              (a : ℝ) + ((2 * e * g * ell : ℕ) : ℝ) + b₀ * (τ / ℓ) := by push_cast; ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg _) hτℓ),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [ENNReal.ofReal_natCast]
          push_cast
          ring
  have hτℓ' : (0:ℝ) ≤ (b₀:ℝ) / ℓ * τ := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hℓ0.le) hτ0.le
  have hVr : (0:ℝ) ≤ (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ := by
    have : (0:ℝ) ≤ (a : ℝ) + 2 * e * g * ell := by positivity
    linarith
  have hlt' : ENNReal.ofReal ((a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ) < ENNReal.ofReal (b₁ * τ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
  have hfin : (k : ℝ≥0∞) ≤ ENNReal.ofReal ((a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ) := by
    rcases min_le_iff.mp (hlow.trans hup) with h | h
    · exact hA.trans h
    · exact absurd (hB.trans h) (not_le.mpr hlt')
  rw [← ENNReal.ofReal_natCast] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff hVr).mp hfin
end Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
