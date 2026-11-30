-- Prove2me | solution 1 for Formalism.L2.Col.map_extNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:17:34.545616+00:00
-- url     : https://prove2.me/submissions/baae3a05-219f-418f-82ac-901b9cb5af39

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_d9.hex_7b.Thm_Formalism_L2_Col_map_fockS
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Col_map_extremal
import Theorems.hex_8a.hex_9f.Thm_Formalism_L2_Col_star_coeff_extremal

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
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (s : K →+* ℂ) (lam : ι → DomWeight n) :
    s (extNorm K lam) = ∏ τ, fockF (extremal ℂ n (lam τ)) (extremal ℂ n (lam τ)) := by
  unfold extNorm
  rw [map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_fockS s _ _ (star_coeff_extremal s (lam τ)), map_extremal]
end Formalism.L2.Col
