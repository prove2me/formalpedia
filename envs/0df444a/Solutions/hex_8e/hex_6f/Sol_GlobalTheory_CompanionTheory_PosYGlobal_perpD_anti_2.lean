-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.perpD_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:25.693148+00:00
-- url     : https://prove2.me/submissions/ddf3598e-9a19-498f-91e9-6443560c3016

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_2c.hex_a8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_mem_perpD_iff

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
theorem _root_.solution (d : GL (Fin n) E) {A B : Submodule E (Fin n → E)} (h : A ≤ B) :
    perpD (conjE E) d B ≤ perpD (conjE E) d A := fun v hv =>
  (mem_perpD_iff d A v).2 fun x hx => (mem_perpD_iff d B v).1 hv x (h hx)
end GlobalTheory.CompanionTheory.PosYGlobal
