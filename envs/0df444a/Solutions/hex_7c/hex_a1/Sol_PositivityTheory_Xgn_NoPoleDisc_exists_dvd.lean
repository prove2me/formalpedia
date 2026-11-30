-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.exists_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:38:52.946989+00:00
-- url     : https://prove2.me/submissions/dab609e4-0d4a-441a-a9b6-cdedeeb3b73e

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.NoPoleDisc
theorem _root_.solution {P B : Type} [CommRing P] [IsDomain P] [CommRing B] [IsDomain B] [Algebra P B]
    [Algebra.QuasiFinite P B] {c : B} (hc : c ≠ 0) : ∃ q : P, q ≠ 0 ∧ c ∣ algebraMap P B q := by
  by_contra h
  push Not at h
  obtain ⟨Q, hQ, h1, h2⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {c})
    ((nonZeroDivisors P).map (algebraMap P B)) (by
      rw [Set.disjoint_left]
      rintro _ hx ⟨q, hq, rfl⟩
      exact h q (nonZeroDivisors.ne_zero hq) (Ideal.mem_span_singleton.1 hx))
  have h3 : Q.under P = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    by_contra h0
    exact Set.disjoint_left.1 h2 hq ⟨q, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩
  have h4 : (⊥ : Ideal B) = Q := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := P) ⊥ Q bot_le
    (le_antisymm (Ideal.comap_mono bot_le) (h3 ▸ bot_le))
  exact hc (by simpa [← h4] using h1)
end PositivityTheory.Xgn.NoPoleDisc
