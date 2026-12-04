-- Prove2me | solution 1 for Formalism.L2.Col.stdNabH_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:51:09.146754+00:00
-- url     : https://prove2.me/submissions/2d14dd01-92cd-4c1c-b9ab-f07934fa2ca7

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_fa.hex_65.Thm_Formalism_L2_Col_formH_good
import Theorems.hex_5e.hex_48.Thm_Formalism_L2_Col_stdNabL_isLattice
import Theorems.hex_01.hex_c3.Thm_Formalism_L2_Col_stdPair_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)
theorem solution : (stdNabH K lam).Good := by
  exact formH_good _ _ (stdPair_pos K lam) (stdNabL_isLattice K lam)
