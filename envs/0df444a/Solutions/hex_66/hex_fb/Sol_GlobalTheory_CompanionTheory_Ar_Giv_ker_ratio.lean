-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.ker_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:51.868368+00:00
-- url     : https://prove2.me/submissions/aa73cd85-dee0-4a0e-8da8-a56bea528729

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
import Theorems.hex_cc.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_homog_poly
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_seg_eq_mul
import Theorems.hex_a6.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_form_mem_mCoordIdeal_iff
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_aeval_segForm
import Theorems.hex_18.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_eval_map_int
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_segForm_multiHomog
import Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_aeval_const_mul
import Theorems.hex_e9.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_eval_map_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.SegreChart (segForm aeval_segForm segForm_multiHomog)
open GlobalTheory.CompanionTheory.Ar.SncRes.SegreForm (aeval_const_mul)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (y : (Σ k, ι k) → Ω) {N : ℕ} (E : Fin (N + 1) ≃ ((k : K) → ι k)) (c₀ : Fin (N + 1))
    (hc : ∀ k, y ⟨k, E c₀ k⟩ ≠ 0) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y))
    (hz0 : (∏ k, z ⟨k, E c₀ k⟩) ≠ 0) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (hP : aeval (fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) P = 0) :
    aeval (fun j => (∏ k, z ⟨k, E j k⟩) / ∏ k, z ⟨k, E c₀ k⟩) P = 0 := by
  have h0 : (∏ k, y ⟨k, E c₀ k⟩) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc k
  obtain ⟨m, n, H, hm, hH, e⟩ := exists_homog_poly c₀ P
  have e₁ := e Ω (fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) (div_self h0)
  have e₂ := e ℂ (fun j => (∏ k, z ⟨k, E j k⟩) / ∏ k, z ⟨k, E c₀ k⟩) (div_self hz0)
  rw [hP, mul_zero] at e₁
  have hy : aeval y (segForm E H) = 0 := by
    rw [aeval_segForm, seg_eq_mul y E c₀ h0, aeval_const_mul hH, e₁, mul_zero]
  have hmem : segForm E H ∈ mCoordIdeal y := (form_mem_mCoordIdeal_iff y (segForm_multiHomog E hH)).2 hy
  have hZ := hz.2 _ hmem
  rw [GlobalTheory.CompanionTheory.Ar.SegreChart.eval_map_int, aeval_segForm, seg_eq_mul z E c₀ hz0, aeval_const_mul hH] at hZ
  have h2 := (mul_eq_zero.1 hZ).resolve_left (pow_ne_zero _ hz0)
  rw [e₂] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hm)
end GlobalTheory.CompanionTheory.Ar.Giv
