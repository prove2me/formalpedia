-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.cons_isPsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:07:07.861868+00:00
-- url     : https://prove2.me/submissions/bbd3628b-5944-4bdf-8d35-1e1eabd92029

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernLevineNirenberg
theorem _root_.solution {n : ℕ} (A : FinHolAtlas (n + 1) X) (P : LocPot X)
    (τ : Fin n → LocPot X) (hP : IsPsh A P) (hτ : ∀ i, IsPsh A (τ i)) :
    ∀ i, IsPsh A ((Fin.cons P τ : Fin (n + 1) → LocPot X) i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hP
  · simpa using hτ j
end GlobalTheory.ChernLevineNirenberg
