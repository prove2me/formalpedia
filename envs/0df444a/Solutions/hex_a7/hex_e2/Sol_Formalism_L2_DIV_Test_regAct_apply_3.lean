-- Prove2me | solution 3 for Formalism.L2.DIV.Test.regAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:54.0959+00:00
-- url     : https://prove2.me/submissions/000d0033-b35d-4dbf-a019-2dec55ba0335

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test
open Formalism.DivisionValues
variable (K : Type) [Field K] [NumberField K] [StarRing K] (G : Type) [Group G] [Fintype G]
theorem solution (t : G) (f : (regCSD K G).Forms) (c : G) :
    ((regAct K G t f).1 : G → K) c = (f.1 : G → K) (c * t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
