-- Prove2me | solution 1 for Formalism.L2.G.Cmp.even_block_row_action_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:38.77315+00:00
-- url     : https://prove2.me/submissions/d4f57515-7106-4295-a9b9-b2a4ec35350b

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Theorems.hex_4a.hex_8e.Thm_Formalism_L2_G_Cmp_eval_rowAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {K : Type} [Field K] {k n : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (g : Matrix (Fin k) (Fin k) K) (e : ℤ) (f : MvPolynomial (Fin k × Fin k) K)
    (z : Matrix (Fin k) (Fin k) K) :
    z.det ^ e * eval (fun x => z x.1 x.2) (g.det ^ (-e) • rowAct K g⁻¹ f) =
      (g⁻¹ * z).det ^ e * eval (fun x => (g⁻¹ * z) x.1 x.2) f := by
  rw [MvPolynomial.smul_eval, eval_rowAct, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    mul_zpow, _root_.inv_zpow']
  ring
end Formalism.L2.G.Cmp
