-- Prove2me | solution 2 for PositivityTheory.Xgp.per_cell.der_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:49:48.397825+00:00
-- url     : https://prove2.me/submissions/5ac47e80-0bf2-4ab4-a8ca-c1ace4412b2d

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_f1.hex_1d.Thm_PositivityTheory_Xgp_per_cell_der_pow
import Theorems.hex_4f.hex_8d.Thm_ReciprocityTheory_AnForm_P_cellMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
variable {N : ℕ}
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution (a b : Fin N) : HasFDerivAt (fun z => cellMat N z a b) (ent a b) 0 := by
  simp only [cellMat_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ =>
    (der_pow k a b).const_mul ((k.factorial : ℂ)⁻¹)
  refine HasFDerivAt.congr_fderiv h (Eq.symm ?_)
  by_cases hN : 1 < N
  · rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_range.2 hN) h)]
    simp
  · have h0 : ent a b = 0 := by
      have : ¬ b < a := by
        have := a.2
        have := b.2
        rw [Fin.lt_def]
        omega
      simp [ent, this]
    simp [h0]
end PositivityTheory.Xgp.per_cell
