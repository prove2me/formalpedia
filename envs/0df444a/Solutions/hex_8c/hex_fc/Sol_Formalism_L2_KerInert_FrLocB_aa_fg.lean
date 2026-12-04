-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.aa_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:44.022486+00:00
-- url     : https://prove2.me/submissions/4515186f-5118-47ea-a903-2ed63f4fb018

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution (D : D7) : (AAs D).toAddSubgroup.FG := by
  haveI := FractionalIdeal.isNoetherian D.host.AA0
  have h1 : (AAs D).FG := (Submodule.fg_top _).1 (IsNoetherian.noetherian ⊤)
  have h2 := h1.restrictScalars (R := ℤ)
  exact (Submodule.fg_iff_addSubgroup_fg _).1 h2
end Formalism.L2.KerInert.FrLocB
