-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeIntegralChart_proof_2785da411e10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:28.504917+00:00
-- url     : https://prove2.me/submissions/be9c46b5-2216-43fa-8c4d-a7d9c208e294

import Mathlib
import Definitions.hex_e5.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartArea
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_60.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart
import Theorems.hex_f8.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff
import Theorems.hex_e0.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_41.hex_03.Thm_P2M_GroundTheory_Heights__Heights_ObjectsHeight_ofPointMatrix_fsLog_1e3034da99c3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsSheet sheetDensity ptsIntegralAt pot)
namespace GroundTheory.Heights₂.Heights
namespace ConeIntegralChart
theorem _root_.solution (hA : ConeChartArea.Statement) (hB : ChartGramMA.Statement)
    (hI : ConeChartIntegrable.Statement) : ConeIntegralChart.Statement := by
  intro n e S hS P u Ψ hP hu hΨ
  rw [hA n e S hS P Ψ _ hP hΨ (measurable_fsLog _ u)
    (fun c z hc => FsLogSmul.proof n _ u z c hc) (hI n e _ P u hP hu)]
  unfold ptsIntegralAt
  congr 1
  funext y
  refine finsum_mem_congr rfl fun w _ => ?_
  unfold chartGramDensity sheetDensity
  by_cases hγ : ∃ γ, IsSheet P Ψ y w γ
  · simp only [dif_pos hγ]
    have hev := hγ.choose_spec.2
    have hg : fsLog (ObjectsHeight.ofPointMatrix S hS) u (fun i => hγ.choose y ⟨(), i⟩) =
        IndefiniteRowSideFullHecke.ArithBezout.logFormNorm S hS u (hγ.choose y) := by
      rw [ObjectsHeight.ofPointMatrix_fsLog]
    have hpot : (fun (j : Fin e) y' =>
        pot (fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS) j (hγ.choose y')) =
        fun _ y' => Real.log ‖WithLp.toLp 2 (S *ᵥ fun i => hγ.choose y' ⟨(), i⟩)‖ := by
      funext j y'
      simp only [pot, hermLine_h_eq]
    rw [hg, hpot, hB e n _ y ?_ ?_]
    · filter_upwards [hev] with y' hy'
      refine differentiableAt_pi.2 fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_pi.1 hy'.1 ⟨(), j⟩).const_mul _
    · obtain ⟨i, hi⟩ := hev.self_of_nhds.2.1.1 ()
      intro h0
      have h1 := Matrix.mulVec_injective_iff_isUnit.mpr hS (h0.trans (Matrix.mulVec_zero S).symm)
      exact hi (congrFun h1 i)
  · simp only [dif_neg hγ]
end ConeIntegralChart
end GroundTheory.Heights₂.Heights
