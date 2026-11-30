-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SameWord.sameTops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:59.026143+00:00
-- url     : https://prove2.me/submissions/27e0796e-1a45-4f25-a844-7c96b052f53d

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
namespace SameWord
theorem _root_.solution {D D' : D7} {u : D.what₂.Word} {u' : D'.what₂.Word} (h : SameWord D u D' u') : SameTops D D' := by
  have key : ∀ (R R' : Ranks), R = R' → ∀ (g : R.Psi) (g' : R'.Psi) (t : R.A) (t' : R'.A),
      (g : R.GG) = R.tau1 t → (g' : R'.GG) = R'.tau1 t' → t.val = t'.val → HEq g g' := by
    rintro R _ rfl g g' t t' e e' ht
    obtain rfl : t = t' := Formalism.HC.Frame.A.val_injective _ ht
    exact heq_of_eq (Subtype.ext (e.trans e'.symm))
  have key2 : ∀ (R R' : Ranks), R = R' → ∀ (p : HCParam R) (p' : HCParam R'), HEq p p' → ∀ (k : 0 < R.k) (k' : 0 < R'.k),
      p.u ⟨0, k⟩ = p'.u ⟨0, k'⟩ ∧ p.u ⟨R.k - 1, by omega⟩ = p'.u ⟨R'.k - 1, by omega⟩ := by
    rintro R _ rfl p p' e k k'
    obtain rfl := eq_of_heq e
    exact ⟨rfl, rfl⟩
  intro τ τ' t t' k k' e e' ht
  have := key2 _ _ h.host.R_eq _ _ (h.hc_eq τ τ' (key _ _ h.host.R_eq _ _ _ _ e e' ht)) k k'
  rw [D.hcW_first u τ k, D'.hcW_first u' τ' k', D.hcW_last u τ k, D'.hcW_last u' τ' k'] at this
  exact this
end SameWord
end GlobalTheory.Core.Rk
