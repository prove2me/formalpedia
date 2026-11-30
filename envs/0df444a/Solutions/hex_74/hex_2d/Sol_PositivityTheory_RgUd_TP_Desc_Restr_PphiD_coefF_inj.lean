-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.PphiD.coefF_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:16.415627+00:00
-- url     : https://prove2.me/submissions/833851d1-c5e1-4ae7-af32-b5285f3a6aab

import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
import Definitions.hex_3a.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FinrankImg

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiD
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB PositivityTheory.RgUd.TP.Desc.Restr.PphiC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [Fact p.Prime] [CharP k p]
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiD
theorem _root_.solution {m : ℕ} {w w' : Fin m × Fin d → k} (h : coefF B w = coefF B w') : w = w' := by
  funext x
  obtain ⟨l, j⟩ := x
  have h1 : (fun j => w (l, j)) = fun j => w' (l, j) := by
    rw [← B.uniq (fun j => w (l, j)), ← B.uniq (fun j => w' (l, j))]
    exact congrArg B.cF (congrFun h l)
  exact congrFun h1 j
end PositivityTheory.RgUd.TP.Desc.Restr.PphiD
