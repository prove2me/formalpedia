-- Prove2me | solution 1 for Formalism.L2.KerInert.quadK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:32:28.138277+00:00
-- url     : https://prove2.me/submissions/860b0785-e8d5-40bc-8d9c-f79d61e596fa

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_6b.hex_bd.Thm_P2M_Formalism_L2_KerInert_adjGen_top__fc6bc8f01c56
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
variable {R : Ranks}
namespace Formalism.L2.KerInert
theorem _root_.solution (H : Host R) :
    PI.ClassNumImQ.QuadData H.d ↥H.K (IntermediateField.AdjoinSimple.gen ℚ (H.sqd)) := by
  obtain ⟨-, hdp, -, hd16, -⟩ := H.hyp
  refine ⟨hdp, by omega, by omega, ?_, adjGen_top' H.sqd⟩
  exact Subtype.ext H.sqd_sq
end Formalism.L2.KerInert
