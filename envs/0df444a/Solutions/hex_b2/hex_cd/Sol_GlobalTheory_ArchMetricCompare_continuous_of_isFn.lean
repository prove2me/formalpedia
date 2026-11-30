-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.continuous_of_isFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:33.873884+00:00
-- url     : https://prove2.me/submissions/3565e7dc-2a9c-4a97-932f-22246dfb479c

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L M : LB A.left} {g : ℕ}
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {u : HolUnif A L g} (hL : L.IsLB) {s : L.Sec} {θ : (Fin g → ℂ) → ℂ} (hs : u.IsFn s θ) :
    Continuous θ := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨i, hi⟩ := exists_chart_at hL (u.ex z).left
  have hn := (u.hol (L.U i) 0).1.mem_nhds hi
  refine ((((u.hol _ (s.f i)).2.differentiableAt hn).continuousAt).div
    ((u.fr_hol i).differentiableAt hn).continuousAt (u.fr_ne i z hi)).congr ?_
  filter_upwards [hn] with y hy
  exact (div_eq_iff (u.fr_ne i y hy)).2 (hs i y hy)
end GlobalTheory.ArchMetricCompare
