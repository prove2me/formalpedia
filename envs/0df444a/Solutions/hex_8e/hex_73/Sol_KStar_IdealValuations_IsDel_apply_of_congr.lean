-- Prove2me | solution 1 for KStar.IdealValuations.IsDel.apply_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T17:28:23.278669+00:00
-- url     : https://prove2.me/submissions/89f875c7-6941-4889-a07f-652d561bba9c

import Definitions.hex_50.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitOfIsDecomp
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
import Theorems.hex_87.hex_d5.Thm_KStar_IdealValuations_IsDel_values
import Theorems.hex_84.hex_b0.Thm_KStar_IdealValuations_exists_unit_div_conj
import Theorems.hex_4d.hex_87.Thm_KStar_IdealValuations_exists_unit_locAt_iff
import Theorems.hex_19.hex_7f.Thm_KStar_IdealValuations_isResidue_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
omit [IsCMField K] in
private theorem delRay_count_eq_zero (w : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (α : Kˣ)
    (hα : (α : K) = (a : K)) (ha : a ∉ w.asIdeal) :
    FractionalIdeal.count K w
      ((toPrincipalIdeal (𝓞 K) K α : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  rw [← exists_unit_locAt_iff]
  have hu : IsUnit (algebraMap (𝓞 K) (locAt w.asIdeal) a) :=
    IsLocalization.map_units (M := w.asIdeal.primeCompl) (locAt w.asIdeal) ⟨a, ha⟩
  exact ⟨hu.unit, by rw [hα, hu.unit_spec]; rfl⟩
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
namespace KStar.IdealValuations
namespace IsDel
theorem _root_.solution {l M : ℕ} (hl : l.Prime) {ι : Type*} [Fintype ι]
    {B : MinusBasis K l ι} {v : HeightOneSpectrum (𝓞 K)}
    {om : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod (l ^ M))}
    {del : primeTo v →* Multiplicative (ZMod (l ^ M))} (hdel : IsDel B v om del)
    (a : 𝓞 K) (α : Kˣ) (hα : (α : K) = (a : K)) (r : (𝓞 K ⧸ v.asIdeal)ˣ)
    (hr : Ideal.Quotient.mk v.asIdeal a = r) (h1 : a - 1 ∈ (conjPrime v).asIdeal) :
    ∃ h : toPrincipalIdeal (𝓞 K) K α ∈ primeTo v, del ⟨_, h⟩ = om r := by
  have hav : a ∉ v.asIdeal := by
    intro h
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [hr] at h0
    exact r.ne_zero h0
  have hac : a ∉ (conjPrime v).asIdeal := by
    intro h
    apply (conjPrime v).isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using (conjPrime v).asIdeal.sub_mem h h1
  have hmem : toPrincipalIdeal (𝓞 K) K α ∈ primeTo v :=
    ⟨delRay_count_eq_zero v a α hα hav, delRay_count_eq_zero _ a α hα hac⟩
  refine ⟨hmem, ?_⟩
  set b : 𝓞 K := ringOfIntegersComplexConj K a with hb
  have hb1 : b - 1 ∈ v.asIdeal := by
    have h2 : ringOfIntegersComplexConj K (a - 1) ∈ v.asIdeal := h1
    rwa [map_sub, map_one] at h2
  have hbq : Ideal.Quotient.mk v.asIdeal b = 1 := by
    rw [← map_one (Ideal.Quotient.mk v.asIdeal)]
    exact Ideal.Quotient.eq.mpr hb1
  have hbv : b ∉ v.asIdeal := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h] at hbq
    exact zero_ne_one hbq
  have hbK : (b : K) = complexConj K (α : K) := by rw [hα]; rfl
  have hb0 : complexConj K (α : K) ≠ 0 := by simp
  obtain ⟨u, hu⟩ := exists_unit_div_conj v (α := α) hmem (one_mem _) (by simp)
  rw [(hdel.values hl).1 α hmem u hu]
  congr 1
  have hres : IsResidue v.asIdeal ((α : K) / complexConj K (α : K)) r :=
    ⟨a, b, hbv, by rw [hbK, div_mul_cancel₀ _ hb0, hα], by rw [hbq, mul_one, hr]⟩
  obtain ⟨y, hy, hy2⟩ := (isResidue_iff _ _ _).mp hres
  have hyu : y = (u : locAt v.asIdeal) := Subtype.ext (hy.trans hu.symm)
  rw [hyu] at hy2
  exact Units.ext hy2
end IsDel
end KStar.IdealValuations
