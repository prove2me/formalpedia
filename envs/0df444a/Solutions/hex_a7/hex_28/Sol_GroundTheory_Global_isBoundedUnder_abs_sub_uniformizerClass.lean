-- Prove2me | solution 1 for GroundTheory.Global.isBoundedUnder_abs_sub_uniformizerClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:46:53.602455+00:00
-- url     : https://prove2.me/submissions/2b4e2d6d-d98b-458d-8695-1dca02c3cca6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Theorems.hex_4c.hex_0c.Thm_GroundTheory_Global_finite_ramifiedPrimes
import Theorems.hex_84.hex_44.Thm_GroundTheory_Global_coeff_classChar
import Theorems.hex_23.hex_50.Thm_GroundTheory_Global_card_mul_primeIdealZetaSum_uniformizerClass_eq
import Theorems.hex_8c.hex_11.Thm_GroundTheory_Global_exists_norm_tsum_goodTerm_le
import Theorems.hex_07.hex_b6.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_apply
import Theorems.hex_07.hex_25.Thm_GroundTheory_Global_primeIdealZetaSum_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK
namespace GroundTheory.Global
theorem _root_.solution (hqs : Function.Surjective q) (c : G) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s ↦
      |({v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} : Set _).primeIdealZetaSum s -
        1 / Nat.card G * (univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s| := by
  classical
  set R := ramifiedPrimes q hq hK
  have hR := finite_ramifiedPrimes q hq hK
  have hb : ∀ φ : AddChar (Additive G) ℂ, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      φ ≠ 0 → ‖∑' v, goodTerm q hq hK φ s v‖ ≤ C := by
    intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, Eventually.of_forall fun _ h ↦ absurd hφ h⟩
    · obtain ⟨C, hC⟩ := exists_norm_tsum_goodTerm_le q hq hK hqs hφ
      exact ⟨C, hC.mono fun _ h _ ↦ h⟩
  choose C hC using hb
  have hall : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ φ : AddChar (Additive G) ℂ,
      φ ≠ 0 → ‖∑' v, goodTerm q hq hK φ s v‖ ≤ C φ :=
    eventually_all.2 hC
  set B := ∑ φ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ), C φ
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  refine isBoundedUnder_of_eventually_le (a := (B + R.ncard) / Nat.card G) ?_
  filter_upwards [hall, self_mem_nhdsWithin] with s hs hs1
  have hs1' : (1 : ℝ) < s := hs1
  set Q := ({v | v ∉ R ∧ uniformizerClass q v = c} : Set _).primeIdealZetaSum s
  set Z := (univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s

  have h0 : ∑' v, goodTerm q hq hK 0 s v = ((Rᶜ.primeIdealZetaSum s : ℝ) : ℂ) := by
    rw [Set.primeIdealZetaSum_def,
      tsum_subtype Rᶜ (fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
      Complex.ofReal_tsum]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ R
    · rw [goodTerm, indicator_of_notMem (not_not.2 hv), indicator_of_notMem (not_not.2 hv),
        Complex.ofReal_zero]
    · rw [goodTerm, indicator_of_mem (show v ∈ Rᶜ from hv), indicator_of_mem (show v ∈ Rᶜ from hv),
        HeckeCharacter.coeffTerm_apply, coeff_classChar q hq hK hv, AddChar.zero_apply,
        Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.cpow_neg,
        Complex.ofReal_natCast, one_div]
  have hid := card_mul_primeIdealZetaSum_uniformizerClass_eq q hq hK c hs1'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), AddChar.zero_apply, one_mul, h0] at hid

  have hcmp : |Nat.card G * Q - Rᶜ.primeIdealZetaSum s| ≤ B := by
    have e : (((Nat.card G * Q - Rᶜ.primeIdealZetaSum s : ℝ)) : ℂ) =
        ∑ φ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
          φ (-Additive.ofMul c) * ∑' v, goodTerm q hq hK φ s v := by
      push_cast
      rw [hid]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun φ hφ ↦ ?_)
    rw [norm_mul, norm_addChar_apply, one_mul]
    exact hs φ (Finset.ne_of_mem_erase hφ)
  have hunion : Z = R.primeIdealZetaSum s + Rᶜ.primeIdealZetaSum s := by
    rw [← primeIdealZetaSum_union disjoint_compl_right hs1', union_compl_self]
  have hR0 := R.primeIdealZetaSum_nonneg s
  have hR1 := Set.primeIdealZetaSum_le_card_of_finite hR (by linarith : (0 : ℝ) ≤ s)
  have key : |Nat.card G * Q - Z| ≤ B + R.ncard := by
    rw [hunion]
    calc |(Nat.card G : ℝ) * Q - (R.primeIdealZetaSum s + Rᶜ.primeIdealZetaSum s)|
        = |((Nat.card G : ℝ) * Q - Rᶜ.primeIdealZetaSum s) - R.primeIdealZetaSum s| := by
          ring_nf
      _ ≤ |(Nat.card G : ℝ) * Q - Rᶜ.primeIdealZetaSum s| + |R.primeIdealZetaSum s| :=
          abs_sub _ _
      _ ≤ B + R.ncard := add_le_add hcmp (by rw [abs_of_nonneg hR0]; exact hR1)
  have e2 : Q - 1 / Nat.card G * Z = (Nat.card G * Q - Z) / Nat.card G := by
    field_simp
  rw [e2, abs_div, abs_of_pos hG]
  exact div_le_div_of_nonneg_right key hG.le
end GroundTheory.Global
