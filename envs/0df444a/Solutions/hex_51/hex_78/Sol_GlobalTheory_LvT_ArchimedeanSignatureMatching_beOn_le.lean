-- Prove2me | solution 1 for GlobalTheory.LvT.ArchimedeanSignatureMatching.beOn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:40.707727+00:00
-- url     : https://prove2.me/submissions/a2f0ca19-75c9-4fb1-a0f7-2f6289c7a477

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
namespace GlobalTheory.LvT
namespace ArchimedeanSignatureMatching
theorem _root_.solution {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) :
    X.fm.beOn τ ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd (Nm_succ D.R) (lamTr X τ) (sgTr X τ) := by
  obtain ⟨-, -, ⟨f, hf, hne⟩, -⟩ := h τ
  have hf' : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ) := by rw [← delSq_lamTr X ℂ τ]; exact hf
  have h0 : f ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  rw [P.beOn_eq τ]
  unfold opNorm
  refine csSup_le ⟨_, ⟨f, ⟨hf', h0⟩, rfl⟩⟩ ?_
  rintro _ ⟨g, ⟨hg, hg0⟩, rfl⟩
  exact h.quot_le τ hg hg0
end ArchimedeanSignatureMatching
end GlobalTheory.LvT
