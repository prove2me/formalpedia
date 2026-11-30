-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.integrableOn_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:43.170679+00:00
-- url     : https://prove2.me/submissions/0a5a069e-b3ad-453e-bb03-51d88adfe14a

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_a7.hex_8c.Thm_GlobalTheory_ArchMetricCompare_volume_ne
import Theorems.hex_b2.hex_cd.Thm_GlobalTheory_ArchMetricCompare_continuous_of_isFn
import Theorems.hex_be.hex_f1.Thm_GlobalTheory_ArchMetricCompare_weight_periodic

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
theorem _root_.solution {u : HolUnif A L g} (hL : L.IsLB) {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
    (h : u.IsAH Hm χ) {s : L.Sec} {θ : (Fin g → ℂ) → ℂ} (hs : u.IsFn s θ) {Fd : Set (Fin g → ℂ)}
    (hF : IsAddFundamentalDomain u.Λ Fd volume) :
    IntegrableOn (fun z => ‖θ z‖ ^ 2 * Real.exp (-Real.pi * hermSq Hm z)) Fd volume := by
  have := u.discrete
  have : IsZLattice ℝ u.Λ := ⟨u.full⟩
  have hθ := continuous_of_isFn hL hs
  have hc : Continuous fun z => ‖θ z‖ ^ 2 * Real.exp (-Real.pi * hermSq Hm z) := by
    simp only [hermSq, dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨C, hC⟩ := (IsZLattice.isCompact_range_of_periodic u.Λ _ hc
    (fun z l hl => weight_periodic hL h hs ⟨l, hl⟩ z)).isBounded.exists_norm_le
  exact Measure.integrableOn_of_bounded (volume_ne u hF).2 hc.aestronglyMeasurable
    (Eventually.of_forall fun z => hC _ ⟨z, rfl⟩)
end GlobalTheory.ArchMetricCompare
