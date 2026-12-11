-- Prove2me | solution 1 for Formalism.L2.Col.hs_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:00:10.818357+00:00
-- url     : https://prove2.me/submissions/ed52f7db-a8d6-4dc3-aaf4-3ae9eef9e5d2

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (g e : UF E N) (w : Sp E N) : g.1 ((g⁻¹ * e * g⁻¹⁻¹).1 (g.1.symm w)) = e.1 w := by
  rw [inv_inv]
  show g.1 (g.1.symm (e.1 (g.1 (g.1.symm w)))) = e.1 w
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end Formalism.L2.Col
