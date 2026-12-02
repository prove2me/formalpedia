-- Prove2me | solution 1 for DeGiorgi.essInf_neg_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:59.704364+00:00
-- url     : https://prove2.me/submissions/d04d7fd6-4fe5-4d30-9978-bf84a397dab3

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ}
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) u)
    (hneg_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae μ) (fun x => -u x))
    (hneg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun x => -u x)) :
    essInf (fun x => -u x) μ = - essSup u μ := by
  haveI : NeZero μ := ⟨hμ⟩
  haveI : (ae μ).NeBot := Measure.ae.neBot
  dsimp [essSup, essInf]
  exact
    (OrderIso.limsup_apply (β := ℝ) (γ := ℝᵒᵈ) (f := ae μ) (u := u) (g := OrderIso.neg ℝ)
      hu_bdd_above hu_bdd_below.isCoboundedUnder_le
      hneg_bdd_below hneg_bdd_above.isCoboundedUnder_ge).symm
end DeGiorgi
