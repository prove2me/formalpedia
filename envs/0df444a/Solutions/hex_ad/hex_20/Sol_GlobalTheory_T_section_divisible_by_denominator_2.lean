-- Prove2me | solution 2 for GlobalTheory.T.section_divisible_by_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:49.715352+00:00
-- url     : https://prove2.me/submissions/ccca47ba-918a-4c12-ad21-0ad6762e21fe

import Mathlib
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominator
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominatorStatement
import Theorems.hex_4c.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_section_dvd_of_torsVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (n : ℕ) (s : Out.H0 D.t.PP.L n) (d : 𝓞 L), d ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP s y N T → IsIntegral ℤ (T / c d ^ (N ^ 2))) → ∃ s' : Out.H0 D.t.PP.L n, ∀ j, s.f j = constFn D.t.G.hom _ d * s'.f j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal | exact GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal <;> assumption)
end _root_.GlobalTheory.T
