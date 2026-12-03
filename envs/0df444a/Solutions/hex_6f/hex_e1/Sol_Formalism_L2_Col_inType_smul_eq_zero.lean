-- Prove2me | solution 1 for Formalism.L2.Col.inType_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:43.676263+00:00
-- url     : https://prove2.me/submissions/d329874f-14cb-4b23-9006-2a825ba48ac9

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P : Ideal (𝓞 E)} {s : List ℕ} {r : 𝓞 E} (hr : r ∈ P ^ s.sum) (x : inType P s) :
    r • x = 0 := by
  funext i
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x i)
  rw [Pi.smul_apply, ← hy, Pi.zero_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (List.le_sum_of_mem (List.get_mem s i)) hr)
end Formalism.L2.Col
