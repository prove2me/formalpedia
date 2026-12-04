-- Prove2me | solution 1 for Formalism.L2.Col.owedC_chr_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:10.750155+00:00
-- url     : https://prove2.me/submissions/6e53c53f-f615-48c8-8e55-38a03da76e85

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Theorems.hex_88.hex_e1.Thm_Formalism_L2_Col_owedC_res_intCast
import Theorems.hex_a2.hex_1e.Thm_Formalism_L2_Col_owedC_zpow_emod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable {A : Type} [CommRing A] [Finite A] {p : ℕ}
variable {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (hp : p.Prime) (h : Nat.card A = p) {ζ : K} (hζ : ζ ^ p = 1) (a : ℤ) :
    owedC_chr hp h hζ (a : A) = ζ ^ a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have e : owedC_chr hp h hζ (a : A) = AddChar.zmodChar p hζ (owedC_res hp h (a : A)) := rfl
  rw [e, owedC_res_intCast, AddChar.zmodChar_apply, ← owedC_zpow_emod hζ a, ← ZMod.val_intCast, zpow_natCast]
end Formalism.L2.Col
