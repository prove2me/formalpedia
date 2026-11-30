-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.aeval_chart_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:30:08.49264+00:00
-- url     : https://prove2.me/submissions/1773ff28-b1c5-4852-ba06-0f8ac55e7f94

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_form
import Theorems.hex_7a.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mem_of_aeval_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k)
    (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) (hP : ∀ f ∈ mCoordIdeal y, aeval z f = 0)
    (f : MRing ι) (h : aeval (chartVec y c) f = 0) : aeval (chartVec z c) f = 0 := by
  obtain ⟨d, G, hG, e₁, e₂⟩ := exists_form y z c hy hz f
  have h0 : aeval z G = 0 := hP G (mem_of_aeval_eq_zero hG (by rw [e₁, h, zero_mul]))
  rw [e₂] at h0
  exact (mul_eq_zero.1 h0).resolve_right (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hz k))
end GlobalTheory.CompanionTheory.Ar.ArchBd
