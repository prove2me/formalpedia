-- Prove2me | solution 1 for Formalism.L2.Col.CoefPk.finrank_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:45:04.129193+00:00
-- url     : https://prove2.me/submissions/09108bf0-0600-4bcc-86ed-da8dbe51bfa2

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_5b.hex_e7.Thm_Formalism_L2_Col_CoefPk_V_nontrivial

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
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
namespace CoefPk
theorem _root_.solution {X : Fields} {D : Type} (C : CoefPk X n D) : 0 < Module.finrank X.K C.V := by
  have := C.V_nontrivial
  have : Module.Finite X.K C.V := Module.Finite.of_basis C.bV
  exact Module.finrank_pos
end CoefPk
end Formalism.L2.Col
