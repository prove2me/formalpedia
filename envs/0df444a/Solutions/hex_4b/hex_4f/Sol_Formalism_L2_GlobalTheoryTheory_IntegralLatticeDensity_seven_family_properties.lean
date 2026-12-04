-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.seven_family_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:42:45.590163+00:00
-- url     : https://prove2.me/submissions/1bb9944d-01ff-49db-b064-635684fecae4

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Theorems.hex_89.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_vector_family_iff_parts
import Theorems.hex_db.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_link_holds
import Theorems.hex_33.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_link_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : SevenFamilyProperties := by
  intro D cc hcc δ hδ B hS C χ hχ ⟨r1, r2, r3, r4, r5, r6, r7⟩
  have hT := theta_link_holds D cc hcc δ hδ B hS χ hχ
  exact ⟨(theta_vector_family_iff_parts D _ _).2 ⟨vector_link_holds D cc hcc δ hδ B hS χ hχ, r1⟩, ⟨hT.1, r2, r3, hT.2⟩, r4, r5, r6, r7⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
