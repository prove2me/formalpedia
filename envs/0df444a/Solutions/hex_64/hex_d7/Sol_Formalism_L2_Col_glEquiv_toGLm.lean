-- Prove2me | solution 1 for Formalism.L2.Col.glEquiv_toGLm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:44.638909+00:00
-- url     : https://prove2.me/submissions/149fc626-7133-45ca-9afc-6bd9c5fa3577

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_3d.hex_e0.Thm_P2M_Formalism_UG_P_glEquiv_apply__d9aedd7a5d31


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ga : Sp E n ≃ₗ[E] Sp E n) : Formalism.UG.glEquiv (toGLm E n ga) = ga := by
  ext x
  rw [Formalism.UG.P.glEquiv_apply', toGLm_mulVec]
end Formalism.L2.Col
