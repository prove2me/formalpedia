-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.matrix_eq_zero_of_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:44.769995+00:00
-- url     : https://prove2.me/submissions/ad78a746-1d51-4809-809e-89026c3ffcc9

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Theorems.hex_dc.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_hermForm_eq_sum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
theorem _root_.solution {g : ℕ} {La : Type} [AddCommGroup La] (P : La →+ (Fin g → ℂ))
    (hs : Submodule.span ℝ (Set.range P) = ⊤) (T : Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ x y, (hermForm T (P x) (P y)).im = 0) : T = 0 := by
  have h1 : ∀ (z : Fin g → ℂ) y, (hermForm T z (P y)).im = 0 := by
    intro z y
    have hz : z ∈ Submodule.span ℝ (Set.range P) := hs ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨x, rfl⟩ := hz; exact h x y
    | zero => simp [hermForm_eq_sum]
    | add a b _ _ ha hb =>
      have : hermForm T (a + b) (P y) = hermForm T a (P y) + hermForm T b (P y) := by
        simp only [hermForm_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [this, Complex.add_im, ha, hb, add_zero]
    | smul c a _ ha =>
      have : hermForm T (c • a) (P y) = (c : ℂ) * hermForm T a (P y) := by
        simp only [hermForm_eq_sum, Pi.smul_apply, Finset.mul_sum, Complex.real_smul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this, Complex.im_ofReal_mul, ha, mul_zero]
  have h2 : ∀ (z w : Fin g → ℂ), (hermForm T z w).im = 0 := by
    intro z w
    have hw : w ∈ Submodule.span ℝ (Set.range P) := hs ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨y, rfl⟩ := hw; exact h1 z y
    | zero => simp [hermForm_eq_sum]
    | add a b _ _ ha hb =>
      have : hermForm T z (a + b) = hermForm T z a + hermForm T z b := by
        simp only [hermForm_eq_sum, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
      rw [this, Complex.add_im, ha, hb, add_zero]
    | smul c a _ ha =>
      have : hermForm T z (c • a) = (c : ℂ) * hermForm T z a := by
        simp only [hermForm_eq_sum, Pi.smul_apply, Finset.mul_sum, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this, Complex.im_ofReal_mul, ha, mul_zero]
  ext j k
  have e1 : hermForm T (Pi.single j 1) (Pi.single k 1) = T j k := by
    simp [hermForm_eq_sum, Pi.single_apply]
  have e2 : hermForm T (Pi.single j Complex.I) (Pi.single k 1) = Complex.I * T j k := by
    simp [hermForm_eq_sum, Pi.single_apply]
  have a1 := h2 (Pi.single j 1) (Pi.single k 1)
  have a2 := h2 (Pi.single j Complex.I) (Pi.single k 1)
  rw [e1] at a1
  rw [e2] at a2
  apply Complex.ext
  · simpa using a2
  · simpa using a1
end GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
