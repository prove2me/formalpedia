-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.isUnitSec_iff_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:31.164813+00:00
-- url     : https://prove2.me/submissions/161e7a34-d781-4e7c-8c89-4c058fdd1608

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_sub
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_cMon
import Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon
import Theorems.hex_e9.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_cMon_notMem
import Theorems.hex_45.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled_homog
import Theorems.hex_7a.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mem_of_aeval_eq_zero
import Theorems.hex_81.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_ne_zero
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_chart_form
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mem_of_local
import Theorems.hex_46.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_zpow_factor
import Theorems.hex_35.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_zpow_factor_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open UnitChart
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (f g : MRing ι) (df dg : K → ℕ) (_hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hf : IsMultiHomog f df) (hg : IsMultiHomog g dg) (hfn : f ∉ mCoordIdeal y) (hgn : g ∉ mCoordIdeal y) :
    IsUnitSec (mCoordIdeal y) f g ↔ ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ∈ chartRingZ y c ∧
      (aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)))⁻¹ ∈ chartRingZ y c := by
  classical
  have hA : aeval y f ≠ 0 := aeval_ne_zero hf hfn
  have hB : aeval y g ≠ 0 := aeval_ne_zero hg hgn
  constructor
  · intro hU c hc
    have hE0 : ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
    have hρ0 : aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hA hB) hE0
    let gens : (Σ k, ι k) → chartRingZ y c := fun p =>
      ⟨y p / y ⟨p.1, c p.1⟩, Algebra.subset_adjoin ⟨p, rfl⟩⟩
    have hD : ∀ x : MRing ι, ((aeval gens x : chartRingZ y c) : Ω) =
        aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) x := by
      intro x
      exact (comp_aeval_apply (R := ℤ) (S₁ := chartRingZ y c) (f := gens) (chartRingZ y c).val x).trans
        (congrArg (aeval · x) (funext fun p => by simp [gens, div_eq_mul_inv]))
    have hZ : ∀ x ∈ mCoordIdeal y, aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) x = 0 := by
      intro x hx
      rw [mCoordIdeal, RingHom.mem_ker] at hx
      have hx' : mConeMap y x = 0 := hx
      exact (aeval_scaled y (fun k => (y ⟨k, c k⟩)⁻¹) x).trans (by rw [hx', map_zero])
    have hW : ∀ q : Ideal (chartRingZ y c), q.IsPrime → ∃ u v : MRing ι, aeval gens u ∉ q ∧
        aeval gens v ∉ q ∧ u * f - v * g ∈ mCoordIdeal y := by
      intro q hq
      have hWp : (Ideal.comap (aeval gens : MRing ι →ₐ[ℤ] chartRingZ y c) q).IsPrime := inferInstance
      have hPW : mCoordIdeal y ≤ Ideal.comap (aeval gens : MRing ι →ₐ[ℤ] chartRingZ y c) q := by
        intro x hx
        rw [Ideal.mem_comap]
        have h0 : aeval gens x = 0 := Subtype.ext ((hD x).trans (hZ x hx))
        rw [h0]
        exact q.zero_mem
      have hrel : IsRelevant (Ideal.comap (aeval gens : MRing ι →ₐ[ℤ] chartRingZ y c) q) := by
        intro k
        refine ⟨c k, fun hX => hq.ne_top ((Ideal.eq_top_iff_one q).mpr ?_)⟩
        rw [Ideal.mem_comap, aeval_X] at hX
        have h1 : gens ⟨k, c k⟩ = 1 := Subtype.ext (div_self (hc k))
        rwa [h1] at hX
      exact hU _ hWp hPW hrel
    have hkey : ∀ u v : MRing ι, u * f - v * g ∈ mCoordIdeal y →
        aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) u *
          (aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) =
        aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) v := by
      intro u v huv
      have h0 := hZ _ huv
      rw [map_sub, map_mul, map_mul, aeval_scaled_homog y (fun k => (y ⟨k, c k⟩)⁻¹) hf,
        aeval_scaled_homog y (fun k => (y ⟨k, c k⟩)⁻¹) hg] at h0
      have h18 := zpow_factor_inv (a := df) (b := dg) (fun k => y ⟨k, c k⟩) hc
      have hTg : ∏ k, (y ⟨k, c k⟩)⁻¹ ^ dg k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (inv_ne_zero (hc k))
      have hBB : aeval y g / aeval y g = 1 := div_self hB
      apply mul_right_cancel₀ (mul_ne_zero hTg hB)
      linear_combination h0 +
        (aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) u * aeval y f) * h18 +
        (aeval (fun p : Σ k, ι k => y p * (y ⟨p.1, c p.1⟩)⁻¹) u * aeval y f *
          (∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) * ∏ k, (y ⟨k, c k⟩)⁻¹ ^ dg k) * hBB
    refine ⟨mem_of_local _ _ fun q hq => ?_, mem_of_local _ _ fun q hq => ?_⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := hW q hq
      refine ⟨aeval gens u, hu, ?_⟩
      rw [hD u, hkey u v huv, ← hD v]
      exact (aeval gens v).2
    · obtain ⟨u, v, hu, hv, huv⟩ := hW q hq
      refine ⟨aeval gens v, hv, ?_⟩
      rw [hD v, (mul_inv_eq_iff_eq_mul₀ hρ0).mpr (hkey u v huv).symm, ← hD u]
      exact (aeval gens u).2
  · intro hC W hWp hPW hrel
    have hrel' : ∀ k, ∃ i, (X ⟨k, i⟩ : MRing ι) ∉ W := hrel
    choose c hcW using hrel'
    have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 =>
      hcW k (hPW (mem_of_aeval_eq_zero (homog_X ⟨k, c k⟩) (by rw [aeval_X]; exact h0)))
    have hE0 : ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
    have hρ0 : aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hA hB) hE0
    obtain ⟨h1, h2⟩ := hC c hc
    obtain ⟨m, G, hG, eG⟩ := chart_form hc h1
    obtain ⟨m', G', hG', eG'⟩ := chart_form hc h2
    have hGW : G ∉ W := by
      intro hGmem
      apply cMon_notMem (W := W) hcW (m + m')
      have hmem : G * G' - cMon c (m + m') ∈ mCoordIdeal y := by
        apply mem_of_aeval_eq_zero (homog_sub (homog_mul hG hG') (homog_cMon c (m + m')))
        rw [map_sub, map_mul, aeval_cMon, ← eG, ← eG']
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        have hρρ := mul_inv_cancel₀ hρ0
        linear_combination ((∏ k, y ⟨k, c k⟩ ^ m k) * ∏ k, y ⟨k, c k⟩ ^ m' k) * hρρ
      have h3 := W.sub_mem (W.mul_mem_right G' hGmem) (hPW hmem)
      rwa [sub_sub_cancel] at h3
    refine ⟨cMon c (dg + m), G * cMon c df, cMon_notMem hcW _, ?_, ?_⟩
    · intro hv
      rcases hWp.mem_or_mem hv with h | h
      · exact hGW h
      · exact cMon_notMem hcW df h
    · have hd : (dg + m) + df = (m + df) + dg := by abel
      apply mem_of_aeval_eq_zero (homog_sub (homog_mul (homog_cMon c (dg + m)) hf)
        (by rw [hd]; exact homog_mul (homog_mul hG (homog_cMon c df)) hg))
      rw [map_sub, map_mul, map_mul, map_mul, aeval_cMon, aeval_cMon, ← eG]
      have h17 := zpow_factor (a := df) (b := dg) (fun k => y ⟨k, c k⟩) hc
      have hBB : aeval y g / aeval y g = 1 := div_self hB
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      linear_combination (-((∏ k, y ⟨k, c k⟩ ^ m k) * aeval y f)) * h17 -
        (aeval y f * (∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) * (∏ k, y ⟨k, c k⟩ ^ m k) *
          ∏ k, y ⟨k, c k⟩ ^ df k) * hBB
end GlobalTheory.CompanionTheory.Ar.Flat
