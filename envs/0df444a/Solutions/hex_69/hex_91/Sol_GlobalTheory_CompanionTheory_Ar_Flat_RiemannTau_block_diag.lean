-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.block_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:29.730572+00:00
-- url     : https://prove2.me/submissions/ce35cc4c-9dfc-4ca9-bdab-d092593bfd49

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Theorems.hex_73.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_matrix_eq_zero_of_im
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_im_twist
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
theorem _root_.solution (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ))
    (hlin : ∀ (a : 𝓞 E) x i, P (a • x) i = ty i (a : E) * P x i)
    (hs : Submodule.span ℝ (Set.range P) = ⊤) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hEF : ∀ x y, (hermForm Hm (P x) (P y)).im = D.EF x y) (j k : Fin g) (hjk : ty j ≠ ty k) :
    Hm j k = 0 := by
  by_contra hne
  apply hjk
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) ?_
  ext a
  have h := matrix_eq_zero_of_im P hs _ (im_twist D ty P hlin Hm hEF a)
  have h2 := congrFun (congrFun h j) k
  simp only [Matrix.of_apply, Matrix.zero_apply, mul_eq_zero, hne, or_false] at h2
  exact sub_eq_zero.1 h2
end GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
