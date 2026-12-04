-- Prove2me | solution 1 for Formalism.L2.Col.ob2rConj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:49:34.445706+00:00
-- url     : https://prove2.me/submissions/5a2912d5-eab1-4627-92ec-f2970acaebc3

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
theorem _root_.solution {n c : ℕ} {L : Matrix (Fin (n + c)) (Fin (n + c)) E} {l s : Fin (n + c)} (h : L l s = 0) : ob2rConj q n c L l s = 0 := by
  rw [ob2rConj_apply, h, mul_zero, zero_mul]
end Formalism.L2.Col
