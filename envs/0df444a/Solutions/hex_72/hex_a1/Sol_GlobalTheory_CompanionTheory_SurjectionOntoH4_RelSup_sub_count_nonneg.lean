-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.sub_count_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:26.924993+00:00
-- url     : https://prove2.me/submissions/7ef67ecb-3352-49af-af84-51b09d07b4c6

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_08.hex_36.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_count_self
import Theorems.hex_a5.hex_21.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_count_none

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {a : ℕ} {f : Fin a → E n d} (hf : Function.Injective f) (e : E n d) (x : ℤ)
    (h0 : 0 ≤ x) (h1 : (∃ i, f i = e) → 1 ≤ x) : 0 ≤ x - ∑ i, (if f i = e then (1 : ℤ) else 0) := by
  by_cases h : ∃ i, f i = e
  · have hx := h1 h
    obtain ⟨i, rfl⟩ := h
    rw [count_self hf]
    omega
  · push_neg at h
    rw [count_none h]
    omega
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
