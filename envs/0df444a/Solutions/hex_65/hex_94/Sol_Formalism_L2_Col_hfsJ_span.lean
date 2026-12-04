-- Prove2me | solution 1 for Formalism.L2.Col.hfsJ_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:55.850594+00:00
-- url     : https://prove2.me/submissions/748cc278-08c4-4742-b89f-e4df74cd05d2

import Mathlib
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Theorems.hex_90.hex_51.Thm_Formalism_L2_Col_hfsJ_li

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {σ : Type} [Fintype σ] {n : ℕ} (lam : σ → DomWeight n)
namespace Formalism.L2.Col
theorem _root_.solution (F : CoefFrame ι) : ⊤ ≤ Submodule.span L (Set.range fun i => hfsJ ι lam (bVV K lam i)) := by
  classical
  haveI : FiniteDimensional L (VV L lam) := Module.Basis.finiteDimensional_of_finite (bVV L lam)
  rw [(hfsJ_li ι lam F).span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (bVV L lam)).symm]
end Formalism.L2.Col
