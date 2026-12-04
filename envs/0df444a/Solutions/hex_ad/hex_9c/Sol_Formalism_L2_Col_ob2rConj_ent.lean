-- Prove2me | solution 1 for Formalism.L2.Col.ob2rConj_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:56.294614+00:00
-- url     : https://prove2.me/submissions/b00fdbbd-f705-4ffe-ae73-5a370634bf14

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
theorem _root_.solution (hq0 : (q : E) ≠ 0) {n c : ℕ} (L : Matrix (Fin (n + c)) (Fin (n + c)) E) (l s : Fin (n + c)) :
    ob2rConj q n c L l s * (q : E) ^ (LocE.scE n (fun i => i + 1) s.1 - LocE.scE n (fun i => i + 1) l.1) = L l s := by
  rw [ob2rConj_apply, zpow_sub₀ hq0]
  have h1 : (q : E) ^ LocE.scE n (fun i => i + 1) l.1 ≠ 0 := zpow_ne_zero _ hq0
  have h2 : (q : E) ^ LocE.scE n (fun i => i + 1) s.1 ≠ 0 := zpow_ne_zero _ hq0
  field_simp
end Formalism.L2.Col
