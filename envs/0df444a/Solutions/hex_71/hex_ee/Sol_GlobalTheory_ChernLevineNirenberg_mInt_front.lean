-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.mInt_front
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:13:04.194928+00:00
-- url     : https://prove2.me/submissions/c173669e-9a68-4485-b86b-2de65f2cf3eb

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm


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
theorem _root_.solution {n : ℕ} (A : FinHolAtlas (n + 1) X) (Φ : Fin (n + 1) → LocPot X)
    (k : Fin (n + 1)) (g : X → ℝ) :
    mInt A Φ g = mInt A (Fin.cons (Φ k) (Fin.tail (Φ ∘ Equiv.swap 0 k))) g := by
  rw [← mIntSymm A Φ (Equiv.swap 0 k) g]
  congr 1
  conv_lhs => rw [← Fin.cons_self_tail (Φ ∘ Equiv.swap 0 k)]
  simp [Equiv.swap_apply_left]
end GlobalTheory.ChernLevineNirenberg
