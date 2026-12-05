-- Prove2me | solution 1 for Formalism.L2.KerInert.basisInv_of_unitSubst
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:44:34.171169+00:00
-- url     : https://prove2.me/submissions/1863af5e-e1f7-46a5-b33f-dfae404c6f5f

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Theorems.hex_4c.hex_85.Thm_Formalism_L2_KerInert_basisInv_of
import Theorems.hex_8e.hex_ee.Thm_Formalism_L2_KerInert_orthonormal_change_unitary_integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
theorem solution (hU : UnitSubst) : BasisInv := by
  exact basisInv_of orthonormal_change_unitary_integral hU
