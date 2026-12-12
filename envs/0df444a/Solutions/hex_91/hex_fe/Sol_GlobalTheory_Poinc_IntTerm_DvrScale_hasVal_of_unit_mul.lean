-- Prove2me | solution 1 for GlobalTheory.Poinc.IntTerm.DvrScale.hasVal_of_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:47.487224+00:00
-- url     : https://prove2.me/submissions/c9cfeb6a-2bc0-44da-9979-7b99ed87c7ca

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFrameOne
import Definitions.hex_0e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsValuationClosure
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_14.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValOfUnitMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntTerm GlobalTheory.Poinc.IntTerm.DvrScale
open GlobalTheory.TorusExt GlobalTheory.ZH.TestVal GlobalTheory.ThetaDvr.Scale
open Classical
namespace GlobalTheory.Poinc.IntTerm.DvrScale
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] {ϖ : V} (u : Vˣ) {r : V} {n : ℤ}
    (h : HasVal ϖ (algebraMap V (FractionRing V) ((u : V) * r)) n) :
    HasVal ϖ (algebraMap V (FractionRing V) r) n := by
  obtain ⟨u', hu'⟩ := h
  refine ⟨u' * u⁻¹, ?_⟩
  have e1 : algebraMap V (FractionRing V) r =
      algebraMap V (FractionRing V) ((u⁻¹ : Vˣ) : V) * algebraMap V (FractionRing V) ((u : V) * r) := by
    rw [← map_mul, ← _root_.mul_assoc, Units.inv_mul, _root_.one_mul]
  rw [e1, hu', Units.val_mul, map_mul]
  ring
end GlobalTheory.Poinc.IntTerm.DvrScale
