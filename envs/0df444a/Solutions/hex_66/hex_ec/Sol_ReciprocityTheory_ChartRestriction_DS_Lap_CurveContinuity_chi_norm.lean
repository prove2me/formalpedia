-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.chi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:08:51.874541+00:00
-- url     : https://prove2.me/submissions/9315d096-29a3-4359-bf8e-a85e8e85d4da

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_82.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_hcTypeW_uRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
theorem _root_.solution (hB : IsBData z c u π μW μN) {h : Mat k r} (hh : h ∈ UWset k r z) (m : Mat k r) (ξ : Vp) :
    ‖chiInv (Formalism.MainNotions.S.psiGen k r z c) π h m ξ‖ = ‖ξ‖ := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  have hU := hcTypeW_uRep k r z u Vp π hz hT hπ
  unfold chiInv Formalism.MainNotions.S.psiGen
  rw [norm_smul, norm_star, Complex.norm_exp_I_mul_ofReal, one_mul,
    hU.2.1 _ ((Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z).inv_mem _ hh)]
end ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
