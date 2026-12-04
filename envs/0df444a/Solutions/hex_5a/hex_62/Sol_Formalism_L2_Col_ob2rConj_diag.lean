-- Prove2me | solution 1 for Formalism.L2.Col.ob2rConj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:55.690397+00:00
-- url     : https://prove2.me/submissions/c3f7fe14-0e36-45de-ac11-049e60e11d9f

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_Col_ob2rConj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} (hq0 : (q : E) ≠ 0) {L : Matrix (Fin (n + c)) (Fin (n + c)) E} {l : Fin (n + c)} (h : L l l = 1) :
    ob2rConj q n c L l l = 1 := by
  rw [ob2rConj_apply, h, mul_one, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
end Formalism.L2.Col
