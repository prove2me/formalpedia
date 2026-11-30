-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.coord_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:42.449342+00:00
-- url     : https://prove2.me/submissions/d1508858-f59a-422e-a291-36b735e422f0

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan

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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {a : ℕ} (c₀ : Gam n d) (c : Fin a → Gam n d) (e : E n d) (h₀ : 0 ≤ c₀ e) (h : ∀ i, 0 ≤ c i e) :
    0 ≤ (c₀ + ∑ i, c i) e ∧ ∀ i, c i e ≠ 0 → 0 < (c₀ + ∑ i, c i) e := by
  have h1 : (c₀ + ∑ i, c i) e = c₀ e + ∑ i, c i e := by simp [Finset.sum_apply]
  rw [h1]
  refine ⟨add_nonneg h₀ (Finset.sum_nonneg fun i _ => h i), fun i hi => ?_⟩
  have h2 : c i e ≤ ∑ i, c i e := Finset.single_le_sum (f := fun i => c i e) (fun i _ => h i) (Finset.mem_univ i)
  have h3 : 0 < c i e := lt_of_le_of_ne (h i) (Ne.symm hi)
  omega
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
