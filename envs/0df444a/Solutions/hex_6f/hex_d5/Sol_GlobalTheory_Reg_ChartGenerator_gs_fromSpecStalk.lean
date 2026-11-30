-- Prove2me | solution 1 for GlobalTheory.Reg.ChartGenerator.gs_fromSpecStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:21.931064+00:00
-- url     : https://prove2.me/submissions/be0b1ed7-50e6-4615-9d44-0b829635cea6

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_Reg_ChartGenerator_fromSpecStalk_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames
variable {X Z : Scheme.{0}}
namespace GlobalTheory.Reg.ChartGenerator
theorem _root_.solution (x : X) {U : X.Opens} (hx : x ∈ U) (r : Z ⟶ Sp (X.presheaf.stalk x)) (z : Z)
    (a : Γ(X, U)) : gs (r ≫ X.fromSpecStalk x) z U a = cst r z (gs (𝟙 X) x U a) := by
  have hm := fromSpecStalk_mem x hx (r z)
  rw [← gs_pull r _ z U hm, Scheme.fromSpecStalk_app hx, cst, gs_eq (𝟙 X) x U hx]
  exact gs_res r z le_top hm _
end GlobalTheory.Reg.ChartGenerator
