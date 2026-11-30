-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.card_tuples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:14.561055+00:00
-- url     : https://prove2.me/submissions/b420bab7-3e63-444d-ac4b-626d7be33349

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (r g : ℕ) (hr : 0 < r) : Nat.card {P : Fin r → ℕ // ∑ i, P i = g} = sdXi r g := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin r) g), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  unfold sdXi
  rw [show r + g - 1 = g + r - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)
end Formalism.MainNotions.ColumnSystems.Pf
