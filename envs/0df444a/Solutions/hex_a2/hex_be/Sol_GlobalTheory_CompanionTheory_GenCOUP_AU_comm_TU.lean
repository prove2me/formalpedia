-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.AU_comm_TU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:05:18.968162+00:00
-- url     : https://prove2.me/submissions/411836b5-bb76-4784-9e38-fe470a62b781

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_a2.hex_df.Thm_GlobalTheory_CompanionTheory_GenCOUP_cubic_comm
import Theorems.hex_7c.hex_1a.Thm_GlobalTheory_CompanionTheory_GenCOUP_struct_id
import Theorems.hex_73.hex_34.Thm_CompanionTheory_D_LK_Car_ann_ann
import Theorems.hex_57.hex_5c.Thm_CompanionTheory_D_LK_Car_ann_cre
import Theorems.hex_aa.hex_35.Thm_CompanionTheory_D_LK_Car_cre_cre
import Theorems.hex_fe.hex_d0.Thm_GlobalTheory_CompanionTheory_ChainCAR_ann_ann
import Theorems.hex_10.hex_eb.Thm_GlobalTheory_CompanionTheory_ChainCAR_ann_cre
import Theorems.hex_19.hex_ca.Thm_GlobalTheory_CompanionTheory_ChainCAR_cre_cre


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
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) :
    Commute (AU V lev p q) (TU V lev) :=
  cubic_comm (fun i : Pos n => (ann i : Module.End ℂ (Cn n V))) cre (fun i j => ann_ann i j) (fun i j => cre_cre i j)
    (fun i j => ann_cre i j) (cU lev p q) (tU lev) (struct_id hlev hpq)
end GlobalTheory.CompanionTheory.GenCOUP
