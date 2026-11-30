-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.hasVal_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:25.575865+00:00
-- url     : https://prove2.me/submissions/45ef1888-4eff-4850-ad4f-05e46111bfe9

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_d0.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_homog_pow__9e3b4b23b674
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_C
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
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
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution (y : (Σ k, ι k) → Ω) (a : K → ℤ) (u : Ω) (q m : ℕ) {𝕜 : Type} [Field 𝕜]
    (z : (Σ k, ι k) → 𝕜) {val : 𝕜} (hv : HasVal y a u z val) :
    HasVal y (fun k => (q : ℤ) * a k) ((m : Ω) * u ^ q) z ((m : 𝕜) * val ^ q) := by
  obtain ⟨dg, dh, g, h, hg, hh, hd, hgh, hzh, hzg⟩ := hv
  refine ⟨0 + q • dg, q • dh, C (m : ℤ) * g ^ q, h ^ q, homog_mul (homog_C _) (homog_pow' hg q),
    homog_pow' hh q, fun k => ?_, ?_, (by rw [map_pow]; exact pow_ne_zero _ hzh), ?_⟩
  · simp [hd k]
    ring
  · simp [hgh, mul_pow]
    ring
  · simp [hzg, mul_pow]
    ring
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
