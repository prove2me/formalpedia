-- Prove2me | solution 1 for Formalism.L2.Col.mhl_intAt_iff_of_prV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:40:36.325944+00:00
-- url     : https://prove2.me/submissions/5e83ae53-7cb5-4834-8682-0e55492da519

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_30.hex_30.Thm_Formalism_L2_Col_mhl_intAt_of_prV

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {P : Pl E} (hov : IsOver v P) {a b : E ⊗[F] Formalism.L2.Herm.Af F}
    (h : prV (E := E) v a = prV (E := E) v b) : IntAtA P a ↔ IntAtA P b :=
  ⟨mhl_intAt_of_prV hov h, mhl_intAt_of_prV hov h.symm⟩
end Formalism.L2.Col
