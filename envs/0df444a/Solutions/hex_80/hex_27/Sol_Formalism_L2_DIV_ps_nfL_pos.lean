-- Prove2me | solution 1 for Formalism.L2.DIV.ps_nfL_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:04:34.64108+00:00
-- url     : https://prove2.me/submissions/f317348b-07ad-444f-b130-f3426a807098

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_b0.hex_e8.Thm_Formalism_L2_DIV_ps_fockF_pos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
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
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (F : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (hF : F ≠ 0) : 0 < Formalism.L2.Col.nfL lam F F := by
  rw [Formalism.L2.Col.nfL_apply, Formalism.L2.Forms.nfAll]
  refine div_pos (ps_fockF_pos F hF) (Finset.prod_pos fun τ _ => ?_)
  exact ps_fockF_pos _ (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl _)
end Formalism.L2.DIV
