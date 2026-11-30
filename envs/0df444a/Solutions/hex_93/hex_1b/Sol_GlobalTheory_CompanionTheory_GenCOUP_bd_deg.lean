-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.bd_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:08.312011+00:00
-- url     : https://prove2.me/submissions/66bfcf4d-af1d-44db-b5aa-750fdacaa4c6

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_76.hex_c7.Thm_GlobalTheory_CompanionTheory_GenCOUP_deg_iff
import Theorems.hex_43.hex_16.Thm_CompanionTheory_D_LK_differential_bounded_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) {j : ℕ} {x : Cn n V} (h : CompanionTheory.RgExh.U.Deg (j + 1) x) :
    CompanionTheory.RgExh.U.Deg j (bd (allT n) E x) :=
  (deg_iff _ _).2 ((differential_bounded_support n (allT n) V E).1 ∅ j x ((deg_iff _ _).1 h))
end GlobalTheory.CompanionTheory.GenCOUP
