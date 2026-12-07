-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.val_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:10.425211+00:00
-- url     : https://prove2.me/submissions/280c4547-a14f-4576-8d53-09fb1e608906

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_70.hex_75.Thm_GlobalTheory_CompanionTheory_RankinStepC_congruence_subgroup_entry_valuations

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
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) F} {d : Fˣ} (h : GammaZeroLevelMembership n x d) {β : F}
    (hβ : β ∈ 𝒪[F]) : valuation F (x 1 0 * β + x 1 1) = 1 := by
  obtain ⟨-, h11, -, -, h10⟩ := congruence_subgroup_entry_valuations hn h
  rw [Valuation.map_add_eq_of_lt_right _ ?_, h11]
  rw [h11, map_mul]
  exact (mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 hβ)).trans_lt h10
end GlobalTheory.CompanionTheory.RankinStepC
