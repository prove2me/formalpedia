-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.value_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:14.487179+00:00
-- url     : https://prove2.me/submissions/c4687aea-80cc-4321-973a-edfd8ed34247

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_9a.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_exists_chart_eval
import Theorems.hex_37.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_aeval_ratio
import Theorems.hex_b1.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_prod_inv_pow
import Theorems.hex_5e.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_aeval_mem_of_ratio
import Theorems.hex_0f.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_ratMap_coe
import Theorems.hex_6d.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_ratMap_surjective
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
import Theorems.hex_7a.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mem_of_aeval_eq_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution {L : Type} [Field L] (O : ValuationSubring L) (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) (s : Ω)
    (hs : s ∈ chartLatNm y a τ) (z : (Σ k, ι k) → L) (hz : z ∈ ptsOver L (mCoordIdeal y)) (c : ∀ k, ι k)
    (hzc : ∀ k, z ⟨k, c k⟩ ≠ 0) (hO : ∀ p : Σ k, ι k, z p / z ⟨p.1, c p.1⟩ ∈ O) {v : L}
    (hv : HasVal y (fun k => (τ : ℤ) * a k) s z v) :
    v * ∏ k, z ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) ∈ O := by
  classical
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    have hmem : (X ⟨k, c k⟩ : MRing ι) ∈ mCoordIdeal y :=
      mem_of_aeval_eq_zero (homog_X (ι := ι) ⟨k, c k⟩) (by simpa using h0)
    have := hz.2 _ hmem
    exact hzc k (by simpa using this)
  obtain ⟨dg, dh, g, h, hg, hh, hd, hgh, hzh, hzg⟩ := hv
  have hyh : aeval y h ≠ 0 := fun h0 => hzh (hz.2 h (mem_of_aeval_eq_zero hh h0))
  obtain ⟨e, he⟩ := exists_chart_eval y c hyc z hz hzc
  set t : Ω := s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) with ht
  have hint : IsIntegral (chartRingZ y c) t := hs c hyc
  obtain ⟨P, hPm, hP⟩ := hint
  set T : L := v * ∏ k, z ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) with hT
  set hh' : chartRingZ y c := ratMap y c h with hhh
  set gg : chartRingZ y c := ratMap y c g with hgg
  have key : algebraMap (chartRingZ y c) Ω hh' * t = algebraMap (chartRingZ y c) Ω gg := by
    change (hh' : Ω) * t = (gg : Ω)
    rw [hhh, hgg, ratMap_coe, ratMap_coe, aeval_ratio y c hh, aeval_ratio y c hg, hgh, ht,
      ← prod_inv_pow (fun k => y ⟨k, c k⟩) hyc dg dh (fun k => (τ : ℤ) * a k) hd]
    ring
  have heh : e hh' = aeval z h * ∏ k, (z ⟨k, c k⟩)⁻¹ ^ dh k := by
    rw [hhh, he, aeval_ratio z c hh]
  have heg : e gg = aeval z g * ∏ k, (z ⟨k, c k⟩)⁻¹ ^ dg k := by
    rw [hgg, he, aeval_ratio z c hg]
  have hehne : e hh' ≠ 0 := by
    rw [heh]
    exact mul_ne_zero hzh (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (inv_ne_zero (hzc k)))
  have keyT : e hh' * T = e gg := by
    rw [heh, heg, hzg, hT, ← prod_inv_pow (fun k => z ⟨k, c k⟩) hzc dg dh (fun k => (τ : ℤ) * a k) hd]
    ring
  have hQ : Polynomial.eval gg (Polynomial.scaleRoots P hh') = 0 := by
    have h1 := Polynomial.scaleRoots_eval₂_mul (algebraMap (chartRingZ y c) Ω) t hh' (p := P)
    rw [key, Polynomial.eval₂_at_apply] at h1
    have h2 : Polynomial.eval₂ (algebraMap (chartRingZ y c) Ω) t P = 0 := hP
    rw [h2, mul_zero] at h1
    exact Subtype.ext (by simpa using h1)
  have hPT : Polynomial.eval₂ e T P = 0 := by
    have h1 := Polynomial.scaleRoots_eval₂_mul e T hh' (p := P)
    rw [keyT, Polynomial.eval₂_at_apply, hQ, map_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hehne)
  have hrange : ∀ r, e r ∈ O := by
    intro r
    obtain ⟨g', rfl⟩ := ratMap_surjective y c r
    rw [he]
    exact aeval_mem_of_ratio O _ hO g'
  let e' : chartRingZ y c →+* O := e.codRestrict O hrange
  have hTint : IsIntegral O T := by
    refine ⟨P.map e', hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPT
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hTint
  rw [← hr]
  exact r.2
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
