-- Prove2me | solution 1 for Formalism.L2.DIV.ps_nfL_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:47:02.786939+00:00
-- url     : https://prove2.me/submissions/f11e69e5-1762-490d-8558-f214c17f75e9

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_ab.hex_10.Thm_Formalism_GradedWeylDivisibility_fockHerm
import Theorems.hex_7c.hex_82.Thm_Formalism_L2_Col_nfL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (F F' : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    star (Formalism.L2.Col.nfL lam F F') = Formalism.L2.Col.nfL lam F' F := by
  rw [Formalism.L2.Col.nfL_apply, Formalism.L2.Col.nfL_apply, Formalism.L2.Forms.nfAll, Formalism.L2.Forms.nfAll, star_div₀,
    ← Formalism.GradedWeylDivisibility.fockHerm, star_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  exact (Formalism.GradedWeylDivisibility.fockHerm _ _ _).symm
end Formalism.L2.DIV
