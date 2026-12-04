-- Prove2me | solution 1 for Formalism.L2.Col.nz_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:15.116469+00:00
-- url     : https://prove2.me/submissions/865cb798-ffa3-4632-b7ea-fddcb35ec204

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_6c.hex_19.Thm_Formalism_L2_Col_nz_perm_of_le
import Theorems.hex_fc.hex_5e.Thm_Formalism_L2_Col_nz_fine
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {r : ℕ} {bl : List ℕ} (s : Equiv.Perm (Fin n)) (u : Fin n → κ) (hu : ∀ b, u b ≠ 0)
    (M : GL (Fin n) κ) (hM : ∀ a b, M.1 a b = if a = s b then u b else 0) (hm : M ∈ uniUT n κ r bl) :
    (∀ b : Fin n, b.val < r → s b = b) ∧ (∀ b : Fin n, b.val < r → u b = 1) ∧
      ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val := by
  have h1 : ∀ b : Fin n, fine r bl (s b).val ≤ fine r bl b.val := by
    intro b
    by_contra hc
    have := mem_btG.mp hm.1 (s b) b (Nat.not_le.mp hc)
    rw [hM, if_pos rfl] at this
    exact hu b this
  obtain ⟨h2, h3⟩ := nz_fine s (nz_perm_of_le (φ := fun b => fine r bl b.val) s h1)
  refine ⟨h2, fun b hb => ?_, h3⟩
  have := hm.2 b hb
  rwa [hM, if_pos (h2 b hb).symm] at this
end Formalism.L2.Col
