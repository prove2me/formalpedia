-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.iso_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:23.497284+00:00
-- url     : https://prove2.me/submissions/cf901925-0aae-450d-bdb5-ecb084fe9e71

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_c4.hex_06.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_flip
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_sup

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
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : IsoStab d A) (hB : IsoStab d B)
    (h : A ≤ perpD (conjE E) d B) : IsoStab d (A ⊔ B) := by
  have hS : Stb d (A ⊔ B) := stb_sup hA.1 hB.1
  refine ⟨hS, sup_le ?_ ?_⟩
  · exact perpD_flip hA.1 (sup_le hA.2 (perpD_flip hB.1 h))
  · exact perpD_flip hB.1 (sup_le h hB.2)
end GlobalTheory.CompanionTheory.PosYGlobal
