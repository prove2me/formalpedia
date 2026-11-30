-- Prove2me | solution 1 for GlobalTheory.T.piece_localization_at_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:33.995061+00:00
-- url     : https://prove2.me/submissions/4ec00420-63b5-424a-9fd9-4f1b118bd689

import Mathlib
import Definitions.hex_21.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElement
import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Theorems.hex_c1.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_exists_basicOpen_piece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (U : X.Opens) (R : Subring Ω) (a : Ω), IsCptGen ξ → IsPiece ξ U R → a ∈ R → a ≠ 0 → ∃ U' : X.Opens, IsPiece ξ U' (locSub R a) ∧ ∀ q : Cpt ξ, q.1 ∈ U' ↔ q.1 ∈ U ∧ unitAt ξ q a := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_basicOpen_piece | exact GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_basicOpen_piece | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_basicOpen_piece <;> assumption)
end _root_.GlobalTheory.T
