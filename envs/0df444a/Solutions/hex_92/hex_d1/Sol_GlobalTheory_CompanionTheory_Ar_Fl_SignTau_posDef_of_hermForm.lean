-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.SignTau.posDef_of_hermForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:08.818244+00:00
-- url     : https://prove2.me/submissions/8d313066-6669-4eb3-a554-ab3c239e58f0

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Definitions.hex_e4.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PeriodGramHermitianSignature
import Theorems.hex_b1.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_SignTau_star_hermForm
import Theorems.hex_dc.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_hermForm_eq_sum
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.SignTau
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Fl.SignTau
theorem _root_.solution {g : ℕ} {M : Matrix (Fin g) (Fin g) ℂ} (hM : M.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm M z z).re) : M.PosDef := by
  refine ⟨hM, fun x hx => ?_⟩
  have hx' : star (⇑x) ≠ 0 := by
    intro h0
    apply hx
    ext i
    simpa using congrFun h0 i
  have h1 := hpos (star ⇑x) hx'
  have h2 : (starRingEnd ℂ) (hermForm M (star ⇑x) (star ⇑x)) = hermForm M (star ⇑x) (star ⇑x) :=
    star_hermForm hM _ _
  have h3 : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      ∑ i, ∑ j, star (x i) * M i j * x j := by
    rw [Finsupp.sum_fintype x (fun i xi => x.sum fun j xj => star xi * M i j * xj)
      (fun i => by simp [Finsupp.sum])]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finsupp.sum_fintype x (fun j xj => star (x i) * M i j * xj) (fun j => by simp)
  have h4 : ∑ i, ∑ j, star (x i) * M i j * x j = hermForm M (star ⇑x) (star ⇑x) := by
    rw [hermForm_eq_sum]
    simp
  rw [h3, h4, Complex.lt_def]
  exact ⟨by simpa using h1, by simp [Complex.conj_eq_iff_im.mp h2]⟩
end GlobalTheory.CompanionTheory.Ar.Fl.SignTau
