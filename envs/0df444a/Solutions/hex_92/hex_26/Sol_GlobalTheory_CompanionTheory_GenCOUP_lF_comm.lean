-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.lF_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:02.073297+00:00
-- url     : https://prove2.me/submissions/a61293ca-e50b-4718-9f11-70560d7b0731

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_CompanionTheory_GenCOUP_bd_supp
import Theorems.hex_73.hex_b0.Thm_GlobalTheory_CompanionTheory_GenCOUP_lF_supp
import Theorems.hex_5d.hex_9f.Thm_GlobalTheory_CompanionTheory_GenCOUP_bd_eq
import Theorems.hex_ad.hex_30.Thm_GlobalTheory_CompanionTheory_GenCOUP_comm_U
import Theorems.hex_6f.hex_71.Thm_GlobalTheory_CompanionTheory_GenCOUP_lF_eq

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
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n} (hpq : lev p = lev q)
    {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E) {x : Cn n V} (hx : SuppIn (inU lev) x) :
    lF E p q (bd (allT n) E x) = bd (allT n) E (lF E p q x) := by
  rw [lF_eq E (bd_supp lev E hx), bd_eq E (lF_supp E hpq hx), lF_eq E hx, bd_eq E hx]
  exact LinearMap.congr_fun (comm_U hlev hpq hE).eq x
end GlobalTheory.CompanionTheory.GenCOUP
