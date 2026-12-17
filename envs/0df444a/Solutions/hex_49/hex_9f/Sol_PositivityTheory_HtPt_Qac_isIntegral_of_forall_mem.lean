-- Prove2me | solution 1 for PositivityTheory.HtPt.Qac.isIntegral_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:03.162486+00:00
-- url     : https://prove2.me/submissions/b5e478c5-8dbe-4546-929d-65eaf17b22ac

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_c8.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieMultComp
import Definitions.hex_9b.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QacInt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qac
namespace PositivityTheory.HtPt.Qac
theorem _root_.solution {L : Type} [Field L] [NumberField L] (a : L)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      a ∈ Localization.subalgebra.ofField L _ v.asIdeal.primeCompl_le_nonZeroDivisors) : IsIntegral ℤ a := by
  have hb : a ∈ (⊥ : Subalgebra (𝓞 L) L) := by
    rw [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot (𝓞 L) L, Algebra.mem_iInf]
    exact h
  obtain ⟨b, rfl⟩ := Algebra.mem_bot.1 hb
  exact b.isIntegral_coe
end PositivityTheory.HtPt.Qac
