-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.exists_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:21:14.373156+00:00
-- url     : https://prove2.me/submissions/6462ef43-cf4d-4598-b680-60905b482025

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_completion
import Theorems.hex_0c.hex_02.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_isUnit_det_of_res
import Theorems.hex_93.hex_7c.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_lift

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
theorem _root_.solution (M : Matrix (Fin n) (Ix n) O)
    (hM : LinearIndependent (IsLocalRing.ResidueField O) (fun j c => IsLocalRing.residue O (M j c))) :
    ∃ κ : GL (Ix n) O, ∀ j c, κ.1 (Sum.inr j) c = M j c := by
  obtain ⟨G, hG⟩ := GlobalTheory.CompanionTheory.Jp.Hgt.exists_completion _ hM
  obtain ⟨P, hP⟩ := GlobalTheory.CompanionTheory.Jp.Hgt.exists_lift G
  let X : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) O :=
    Matrix.of (Sum.elim (fun i => P.1 (Sum.inl i)) M)
  have hX : X.map (IsLocalRing.residue O) = G.1 := by
    ext i c
    rcases i with i | j
    · show IsLocalRing.residue O (P.1 (Sum.inl i) c) = G.1 (Sum.inl i) c
      exact congrFun (congrFun hP (Sum.inl i)) c
    · show IsLocalRing.residue O (M j c) = G.1 (Sum.inr j) c
      exact (hG j c).symm
  exact ⟨Matrix.nonsingInvUnit X (GlobalTheory.CompanionTheory.Jp.Hgt.isUnit_det_of_res X G hX), fun j c => rfl⟩
end GlobalTheory.CompanionTheory.Jp.Hgt
