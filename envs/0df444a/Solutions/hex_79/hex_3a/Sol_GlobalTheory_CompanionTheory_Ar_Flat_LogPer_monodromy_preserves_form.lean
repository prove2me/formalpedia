-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LogPer.monodromy_preserves_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:34:40.551839+00:00
-- url     : https://prove2.me/submissions/82743aa3-95b8-4090-8f10-9bdb72db99f4

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_53.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConjugateLogPeriods
import Definitions.hex_72.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExists
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPer_add_single_mem_logCover
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPer_expCover_add_single
import Theorems.hex_87.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPer_exists_mem_logCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPer
open GroundTheory.Heights₂.Heights.Regular
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.LogPer
theorem _root_.solution (L : Flat.LogPeriods n a g Λ) (i : Fin a) (x y : Λ) :
    L.E (L.T i x) (L.T i y) = L.E x y := by
  obtain ⟨w, hw⟩ := exists_mem_logCover L.a_le
  have h1 := L.im _ (add_single_mem_logCover L.a_le hw i) x y
  rw [L.mono i w hw, L.mono i w hw, expCover_add_single, L.im w hw] at h1
  exact_mod_cast h1
end GlobalTheory.CompanionTheory.Ar.Flat.LogPer
