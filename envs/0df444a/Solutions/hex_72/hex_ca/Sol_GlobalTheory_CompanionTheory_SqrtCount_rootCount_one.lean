-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.rootCount_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:25.158971+00:00
-- url     : https://prove2.me/submissions/9e3577ec-773a-40f3-a9fe-42657f6c8e08

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution (n : ℤ) : rootCount n 1 = 1 := by
  have : Unique {x : ZMod 1 // x ^ 2 = (n : ZMod 1)} :=
    ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [rootCount]
  exact Nat.card_unique
end GlobalTheory.CompanionTheory.SqrtCount
