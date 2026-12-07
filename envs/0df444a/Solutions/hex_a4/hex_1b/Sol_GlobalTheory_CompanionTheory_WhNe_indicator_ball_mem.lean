-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhNe.indicator_ball_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:53.667416+00:00
-- url     : https://prove2.me/submissions/b4dabaa4-e46c-44be-9096-54bbbb1e7822

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Theorems.hex_82.hex_02.Thm_GroundTheory_LocalField_indicator_valBall_zero_mem_schwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhNe
theorem _root_.solution :
    (valBall F 0 : Set F).indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhat F :=
  indicator_valBall_zero_mem_schwartzBruhat
end GlobalTheory.CompanionTheory.WhNe
