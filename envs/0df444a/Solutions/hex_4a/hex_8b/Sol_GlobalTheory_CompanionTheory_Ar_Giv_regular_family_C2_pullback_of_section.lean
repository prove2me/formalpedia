-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.regular_family_C2_pullback_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:29.364205+00:00
-- url     : https://prove2.me/submissions/ecd3ee8a-7ede-44de-ac24-eaef4c82c814

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isOpen_compl_bdry
import Theorems.hex_eb.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Giv_regular_family_C2_pullback_of_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (A : FinHolAtlas e X) (A' : FinHolAtlas e' X') (h : X' → X) (hh : HoloMap A' A h)
    (L : LocPot X) (s : X → X → ℂ) (ph : X → ℝ) (phT : ℝ → X → ℝ) (hs : IsSection A L s)
    (hph : A.SmoothOn (bdry s)ᶜ ph)
    (hT : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), A.Smooth (phT t))
    (hC : IsRegFamilyC2 A s ph phT) :
    IsRegFamilyC2 A' (fun x y => s (h x) (h y)) (ph ∘ h) (fun t => phT t ∘ h) :=
  regular_family_C2_pullback_of_open A A' h hh s ph phT (isOpen_compl_bdry hs) hph hT hC
end GlobalTheory.CompanionTheory.Ar.Giv
