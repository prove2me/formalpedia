-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.cT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:57.674775+00:00
-- url     : https://prove2.me/submissions/98f95dce-3eb5-451e-a5d7-342fcf5d9a83

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_ae.hex_42.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_pos
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_neg
import Theorems.hex_10.hex_0a.Thm_GlobalTheory_CompanionTheory_LeviChain_ann_mem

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
theorem _root_.solution (a b : Fin n) (hx : x ∈ SU V lev) : cT lev a b x ∈ SU V lev := by
  by_cases h : tau lev a b
  · rw [cT_pos h]; exact ann_mem _ hx
  · rw [cT_neg h]; exact zero_mem _
end GlobalTheory.CompanionTheory.LeviChain
