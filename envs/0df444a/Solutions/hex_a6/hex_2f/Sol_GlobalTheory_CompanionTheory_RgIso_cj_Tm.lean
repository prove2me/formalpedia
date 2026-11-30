-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgIso.cj_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:47:48.93816+00:00
-- url     : https://prove2.me/submissions/a16aa79b-a71c-49dc-b166-3b84197cc0d5

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
import Theorems.hex_b3.hex_b1.Thm_GlobalTheory_CompanionTheory_RgIso_cj_algebraMap
import Theorems.hex_d2.hex_d0.Thm_GlobalTheory_CompanionTheory_RgIso_cj_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgIso
theorem _root_.solution {X Y : GMod n} (e : X.V ≃ₗ[ℂ] Y.V) (he : ∀ a b x, e (X.E a b x) = Y.E a b (e x)) (u : ℂ)
    (a b : Fin n) : cj e (Tm X.E u a b) = Tm Y.E u a b := by
  unfold Formalism.REAL.Tm
  rw [map_add, cj_E e he]
  split_ifs
  · rw [cj_algebraMap]
  · rw [map_zero]
end GlobalTheory.CompanionTheory.RgIso
