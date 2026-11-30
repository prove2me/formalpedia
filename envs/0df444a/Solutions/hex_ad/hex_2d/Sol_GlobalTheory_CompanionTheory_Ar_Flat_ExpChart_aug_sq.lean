-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.aug_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:34.966805+00:00
-- url     : https://prove2.me/submissions/6054b95d-4e5e-4473-8b9c-38c7576a816f

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_53.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_sub_const_mem_span_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution {a : J1 g} (h : Chart.jetAug ℂ (Fin g) 1 a = 0) : a ^ 2 = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 := Chart.sub_const_mem_span_X (R := ℂ) p
  have h0 : MvPolynomial.aeval (fun _ : Fin g => (0 : ℂ)) p = 0 := h
  rw [h0, map_zero, sub_zero] at h1
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow h1 2)
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
