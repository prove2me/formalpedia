-- Prove2me | solution 1 for PositivityTheory.Xgn.TestOrderSections.extSp_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:27:21.427656+00:00
-- url     : https://prove2.me/submissions/d24400a5-36d5-4f5d-9aaf-907bda9b06d4

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_0d.hex_da.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsIntegrallyClosedOfDenom
import Definitions.hex_6a.hex_05.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderRetractRestrictionStatement
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_5d.hex_c8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestOrderSections
import Theorems.hex_62.hex_eb.Thm_PositivityTheory_Xgn_TestOrderSections_mem_extSp
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestOrderSections
open ReciprocityTheory.PGsh.L2
variable {R : Type} [CommRing R] {C : Type} [Field C] {RC : Type} [CommRing RC] [Algebra RC C]
variable {N : Type} [AddCommGroup N]
namespace PositivityTheory.Xgn.TestOrderSections
theorem _root_.solution (φ : R →+* C) {A : Subalgebra R (Multiplicative N → R)} (α : N → N)
    (hα : ∀ g ∈ A, (fun t => g (Multiplicative.ofAdd (α (Multiplicative.toAdd t)))) ∈ A) :
    ∀ h ∈ extSp RC φ A, (fun x => h (α x)) ∈ extSp RC φ A := by
  intro h hh
  have : extSp RC φ A ≤ (extSp RC φ A).comap (LinearMap.funLeft RC C α) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    exact mem_extSp φ (hα g hg)
  exact this hh
end PositivityTheory.Xgn.TestOrderSections
