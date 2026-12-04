-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.comp_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:07.656508+00:00
-- url     : https://prove2.me/submissions/32493d30-eb4f-4e97-8e3e-53e3ca2c4fd5

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_CompanionTheory_PosYGlobal_iso_sup
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_CompanionTheory_PosYGlobal_sle_of_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') {e f : Fin m → SignType}
    (h : Wof e ≤ perpD (conjE E) d (Wof f)) : Comp e f := by
  obtain ⟨g, hg, -⟩ := hu _ (iso_sup (hiso e) (hiso f) h)
  have h1 : SLe e g := sle_of_le hiso hu hmeet (hg ▸ le_sup_left)
  have h2 : SLe f g := sle_of_le hiso hu hmeet (hg ▸ le_sup_right)
  exact fun i hi hj => (h1 i hi).symm.trans (h2 i hj)
end GlobalTheory.CompanionTheory.PosYGlobal
