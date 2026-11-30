-- Prove2me | solution 1 for GlobalTheory.Reg.ChartGenerator.flat_fromSpecStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:46:51.444598+00:00
-- url     : https://prove2.me/submissions/9cd1b190-dbb3-4f72-8c5a-bd72d58dbb83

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
theorem _root_.solution (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := X.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance
end GlobalTheory.Reg.ChartGenerator
