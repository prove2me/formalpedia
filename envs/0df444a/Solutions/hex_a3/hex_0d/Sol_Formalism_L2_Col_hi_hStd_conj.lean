-- Prove2me | solution 1 for Formalism.L2.Col.hi_hStd_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:47.74416+00:00
-- url     : https://prove2.me/submissions/c1d93514-3759-456a-90ac-e46c9cbe0141

import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Theorems.hex_07.hex_93.Thm_Formalism_L2_Col_wmp_hStd_osmul_left
import Theorems.hex_03.hex_20.Thm_Formalism_L2_Col_wmp_hStd_osmul_right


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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a : 𝓞 E} (ha : cO E a = a) (m x : Sp E n) :
    hStd E n (a • m) x = hStd E n m (a • x) := by
  rw [wmp_hStd_osmul_left, wmp_hStd_osmul_right, ha]
end Formalism.L2.Col
