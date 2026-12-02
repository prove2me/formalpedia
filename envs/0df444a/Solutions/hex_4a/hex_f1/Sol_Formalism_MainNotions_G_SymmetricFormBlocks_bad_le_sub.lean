-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.bad_le_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:22.177154+00:00
-- url     : https://prove2.me/submissions/d314923f-3a33-407d-83bb-ad7ee367a478

import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (be : V → V → ℚ_[p]) (L L₁ : Submodule ℤ_[p] V) (hle : L₁ ≤ L) (D : ℤ) (n₁ : ℕ)
    (hn : Module.finrank ℤ_[p] L₁ = n₁)
    (hb : BddAbove {n | ∃ x y : Fin n → V, (∀ i, x i ∈ L) ∧ (∀ i, y i ∈ L) ∧
      ∀ i k, be (x i) (y k) = if i = k then (p : ℚ_[p]) ^ D else 0}) :
    Formalism.GM.M.bad p be L D ≤ (Module.finrank ℤ_[p] L - n₁) + Formalism.GM.M.bad p be L₁ D := by
  have hgc : Formalism.GM.M.goodCount p be L₁ D ≤ Formalism.GM.M.goodCount p be L D := by
    unfold Formalism.GM.M.goodCount
    apply csSup_le_csSup hb
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · rintro n ⟨x, y, hx, hy, h⟩
      exact ⟨x, y, fun i => hle (hx i), fun i => hle (hy i), h⟩
  unfold Formalism.GM.M.bad
  rw [hn]
  omega
end Formalism.MainNotions.G.SymmetricFormBlocks
