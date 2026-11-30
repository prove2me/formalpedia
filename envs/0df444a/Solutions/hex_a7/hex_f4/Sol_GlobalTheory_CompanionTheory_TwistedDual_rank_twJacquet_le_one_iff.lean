-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwistedDual.rank_twJacquet_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:44.397112+00:00
-- url     : https://prove2.me/submissions/c5d5dc0a-8a92-4232-a5b1-5398ff75a82c

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Theorems.hex_f6.hex_ca.Thm_GlobalTheory_CompanionTheory_TwistedDual_rank_le_one_iff_rank_dual_le_one
import Theorems.hex_2f.hex_41.Thm_GlobalTheory_CompanionTheory_TwistedDual_equivariantFunctionals_eq_dualAnnihilator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedDual
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.TwistedDual
theorem _root_.solution (ρ : Representation ℂ G V) (N : Subgroup G) (θ : N →* ℂˣ) :
    Module.rank ℂ (TwJacquet ρ N θ) ≤ 1 ↔
      Module.rank ℂ (GroundTheory.Automorphic.Whittaker.equivariantFunctionals ρ
        (fun u : N => ((θ u : ℂˣ) : ℂ))) ≤ 1 := by
  rw [equivariantFunctionals_eq_dualAnnihilator,
    ← (twKer ρ N θ).dualQuotEquivDualAnnihilator.rank_eq]
  exact rank_le_one_iff_rank_dual_le_one _
end GlobalTheory.CompanionTheory.TwistedDual
