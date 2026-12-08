-- Prove2me | solution 1 for Formalism.L2.KerInert.curve_lattice_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:15.739512+00:00
-- url     : https://prove2.me/submissions/82e6fd83-dbca-4d34-a716-396dbf2a7baf

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_12.hex_61.Thm_Formalism_L2_KerInert_tie_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.FrobeniusOrbits
open Formalism.L2.Th1.H (cmL CmOK)
namespace Formalism.L2.KerInert
theorem _root_.solution : CurveTie := by
  intro D cc δ hcc hodd hδ
  exact tie_host D.host cc δ hcc hodd hδ
end Formalism.L2.KerInert
