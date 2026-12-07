-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:05.707166+00:00
-- url     : https://prove2.me/submissions/994cdefd-1357-4550-8470-c3ddd2b115db

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_32.hex_a6.Thm_GlobalTheory_CompanionTheory_RankinStepC_reps_exists
import Theorems.hex_2d.hex_77.Thm_GlobalTheory_CompanionTheory_RankinStepC_reps_card
import Theorems.hex_30.hex_09.Thm_GlobalTheory_CompanionTheory_RankinStepC_sum_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution : Ad3.R.C1 := by
  unfold Ad3.R.C1 Ad3.R.ForF
  intro F _ _ _ _ _ _ ψ _
  beta_reduce
  refine ⟨reps_exists, fun ϖ B hB => reps_card hB, ?_⟩
  intro ω n f hn hker hf ϖ B ϖ' B' hB hB' x d hx g
  exact sum_step ω f hn hker hf hB hB' hx g
end GlobalTheory.CompanionTheory.RankinStepC
