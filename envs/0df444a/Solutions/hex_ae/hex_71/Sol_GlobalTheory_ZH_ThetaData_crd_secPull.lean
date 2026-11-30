-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaData.crd_secPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:38.879145+00:00
-- url     : https://prove2.me/submissions/a132218c-a53e-4993-b33e-787912591c7d

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPullbackNonzeroOnClosedFibreStatement
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistSections
import Theorems.hex_73.hex_54.Thm_GlobalTheory_ZH_ThetaData_valR_eq_gs
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_43.hex_63.Thm_GlobalTheory_gs_chartSec
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ThetaData
namespace GlobalTheory.ZH.ThetaData
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {Y Y' : Scheme.{0}} {A : LB Y}
    (h : Y' ⟶ Y) {J : Type} (s : J → A.Sec) (x : Sp R ⟶ Y') (v : J → R)
    (H : Crd A s (x ≫ h) v) : Crd (A.pull h) (fun j => secPull (s j) h) x v := by
  obtain ⟨l, c, hl, hv⟩ := H
  have m' := (CrdCalc.top_le_iff _ _).1 hl
  have m : x (IsLocalRing.closedPoint R) ∈ (A.pull h).U (fun _ => l) := mem_pull.2 m'
  refine ⟨fun _ => l, c, (CrdCalc.top_le_iff _ _).2 m, fun j => ?_⟩
  rw [hv, valR_eq_gs x _ m, valR_eq_gs _ _ m']
  exact congrArg (fun q => (c : R) * (stalkClosedPointIso (CommRingCat.of R)).hom.hom q)
    (gs_chartSec (GlobalTheory.chartPullPull A h) (s j) x _ (fun _ => l) m).symm
end GlobalTheory.ZH.ThetaData
