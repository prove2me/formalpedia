-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Conductor.mem_chartRingQ_of_mem_chartRingZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:02.905977+00:00
-- url     : https://prove2.me/submissions/ba07cb16-d20b-445d-9753-d86720699c97

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_7e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShift
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conductor
namespace GlobalTheory.CompanionTheory.Conductor
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {x : Ω}
    (hx : x ∈ chartRingZ y c) : x ∈ chartRingQ y c := by
  unfold chartRingZ at hx
  unfold chartRingQ
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [eq_intCast (algebraMap ℤ Ω) r]
    exact intCast_mem _ r
  | add u v _ _ hu hv => exact add_mem hu hv
  | mul u v _ _ hu hv => exact mul_mem hu hv
end GlobalTheory.CompanionTheory.Conductor
