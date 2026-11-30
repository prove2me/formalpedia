-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:52.684359+00:00
-- url     : https://prove2.me/submissions/faf2e57b-92ce-4a4c-842f-5dfde5a6b23e

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_0c.hex_02.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_isUnit_det_of_res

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
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O : Type} [CommRing O] [IsLocalRing O]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (G : GL ι (IsLocalRing.ResidueField O)) :
    ∃ P : GL ι O, P.1.map (IsLocalRing.residue O) = G.1 := by
  choose X hX using fun i j => IsLocalRing.residue_surjective (G.1 i j)
  have hXm : Matrix.map (X : Matrix ι ι O) (IsLocalRing.residue O) = G.1 :=
    Matrix.ext fun i j => hX i j
  exact ⟨Matrix.nonsingInvUnit _ (GlobalTheory.CompanionTheory.Jp.Hgt.isUnit_det_of_res _ G hXm), hXm⟩
end GlobalTheory.CompanionTheory.Jp.Hgt
