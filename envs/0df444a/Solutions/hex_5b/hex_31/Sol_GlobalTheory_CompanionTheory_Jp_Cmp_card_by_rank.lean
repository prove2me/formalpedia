-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.card_by_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:53.383553+00:00
-- url     : https://prove2.me/submissions/b7af44d4-5bf0-48c5-b45b-4354d91168b6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_a9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionUniqueUpToParabolicStatement
import Definitions.hex_72.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugationStatement
import Definitions.hex_d7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueUpperUnipotentLiftStatement
import Definitions.hex_95.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeftStatement
import Definitions.hex_bf.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorankStatement
import Definitions.hex_6f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidueStatement
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslationStatement
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRightStatement
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlockStatement
import Definitions.hex_3c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRankStatement
import Definitions.hex_80.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetryStatement
import Definitions.hex_2e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactnessStatement
import Theorems.hex_25.hex_da.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_cnt_half
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_cnt_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Cmp
namespace GlobalTheory.CompanionTheory.Jp.Cmp
theorem _root_.solution {k : Type} [Field k] [Fintype k] (n ρ : ℕ) :
    Nat.card {g : GL (Ix n) k // (dBlk g).rank = ρ} =
      Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = ρ} *
        (Nat.card {g : GL (Ix n) k // lowerLeftBlock g = 0 ∧ dBlk g = 1} *
          (Fintype.card k ^ (n * ρ) * ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j))) := by
  classical
  let e : {g : GL (Ix n) k // (dBlk g).rank = ρ} ≃
      Σ D : {D : Matrix (Fin n) (Fin n) k // D.rank = ρ}, {g : GL (Ix n) k // dBlk g = D.1} :=
    { toFun := fun g => ⟨⟨dBlk g.1, g.2⟩, ⟨g.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩
      left_inv := fun g => rfl
      right_inv := by
        rintro ⟨⟨D, hD⟩, ⟨g, hg⟩⟩
        dsimp only at hg
        subst hg
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (g := fun _ => Nat.card {g : GL (Ix n) k // lowerLeftBlock g = 0 ∧ dBlk g = 1} *
          (Fintype.card k ^ (n * ρ) * ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j)))
    (fun D _ => by rw [cnt_half, cnt_cols k n ρ D.1 D.2])]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
end GlobalTheory.CompanionTheory.Jp.Cmp
