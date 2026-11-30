-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.Dl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:25.62952+00:00
-- url     : https://prove2.me/submissions/6818c168-1b3b-4273-b209-ce0025760cca

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_31.hex_e1.Thm_GlobalTheory_CompanionTheory_LeviChain_lift_mem
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_mem
import Theorems.hex_2a.hex_38.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_mem
import Theorems.hex_d6.hex_f9.Thm_GlobalTheory_CompanionTheory_LeviChain_Dl_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}
namespace GlobalTheory.CompanionTheory.LeviChain
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (hx : x ∈ SU V lev) : Dl lev E x ∈ SU V lev := by
  rw [Dl_apply]
  exact add_mem (sum_mem fun a _ => sum_mem fun b _ => lift_mem _ (cT_mem a b hx))
    (sum_mem fun a _ => sum_mem fun b _ => sum_mem fun e _ => dT_mem a e (cT_mem b e (cT_mem a b hx)))
end GlobalTheory.CompanionTheory.LeviChain
