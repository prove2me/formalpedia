-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.exists_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:01.842555+00:00
-- url     : https://prove2.me/submissions/aa3a3e66-aaab-4c63-bf04-0e8a7cbd831e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution {B : Set (Fin 2 → F)} (hB : IsCompact B) :
    ∃ n : ℤ, B ⊆ Set.pi Set.univ fun _ => (valBall F n : Set F) := by
  have hmono : Monotone fun m : ℕ =>
      Set.pi Set.univ fun _ : Fin 2 => (valBall F (-(m : ℤ)) : Set F) := by
    intro m m' h r hr i hi
    exact valBall_antitone (by omega) (hr i hi)
  obtain ⟨m, hm⟩ := hB.elim_directed_cover
    (fun m : ℕ => Set.pi Set.univ fun _ : Fin 2 => (valBall F (-(m : ℤ)) : Set F))
    (fun m => isOpen_set_pi Set.finite_univ fun _ _ => isOpen_valBall _)
    (fun r _ => by
      obtain ⟨m₀, h₀⟩ := exists_mem_valBall_neg_nat (r 0)
      obtain ⟨m₁, h₁⟩ := exists_mem_valBall_neg_nat (r 1)
      refine Set.mem_iUnion.mpr ⟨max m₀ m₁, fun i _ => ?_⟩
      fin_cases i
      · exact valBall_antitone (by omega) h₀
      · exact valBall_antitone (by omega) h₁)
    hmono.directed_le
  exact ⟨_, hm⟩
end GlobalTheory.CompanionTheory.RankinKernel
