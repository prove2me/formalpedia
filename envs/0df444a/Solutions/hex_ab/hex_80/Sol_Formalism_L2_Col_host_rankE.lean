-- Prove2me | solution 1 for Formalism.L2.Col.host_rankE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:59.282856+00:00
-- url     : https://prove2.me/submissions/de026e1e-dbc8-41de-ae52-0bb68cc8e3cd

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_a2.hex_25.Thm_Formalism_L2_Col_finrank_EQ
import Theorems.hex_03.hex_5c.Thm_Formalism_L2_Col_finrank_FQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
include T
namespace Formalism.L2.Col
theorem _root_.solution :
    letI : Algebra H.FQ H.EQ := (inclusion H.FQ_le_EQ).toRingHom.toAlgebra
    Module.finrank H.FQ H.EQ = 2 := by
  let _ : Algebra H.FQ H.EQ := (inclusion H.FQ_le_EQ).toRingHom.toAlgebra
  have h := Module.finrank_mul_finrank ℚ H.FQ H.EQ
  rw [finrank_FQ T, finrank_EQ T, show 4 * R.ord = 2 * R.ord * 2 by ring] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos two_pos R.ord_pos) h
end Formalism.L2.Col
