-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColStep.Conj.sum_colGeR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T13:53:24.869903+00:00
-- url     : https://prove2.me/submissions/c6c20a5e-b4b9-4187-a1c2-298d5b7af0ac

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c3.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColGeR
import Definitions.hex_57.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBlockEmbeddingConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin GlobalTheory.CompanionTheory.TyFin.ColStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.ColStep GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
theorem _root_.solution {d j : ℕ} (hj : j < d) (r : Fin j → K) (M : Matrix (Fin d) (Fin d) K) :
    ∑ i, ∑ l, colGeR K d j r i l * M i l =
      ∑ i, ∑ l, colGeE K d (j + 1) i l * M i l +
        ∑ k : Fin j, r k * M (Fin.castLE hj.le k) ⟨j, hj⟩ := by
  simp only [colGeR, add_mul, Finset.sum_add_distrib]
  congr 1
  symm
  refine Fintype.sum_of_injective (Fin.castLE hj.le) (Fin.castLE_injective hj.le) _ _ ?_ ?_
  · intro a ha
    have ha' : ¬ (a : ℕ) < j := fun hlt => ha ⟨⟨a, hlt⟩, by ext; simp⟩
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [ha']
  · intro k
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin d)]
    · simp
    · intro l _ hl
      have : ¬ (l : ℕ) = j := fun e => hl (Fin.ext e)
      simp [this]
    · simp
end GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
