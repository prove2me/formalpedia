-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.norm_one_unit_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:22.574709+00:00
-- url     : https://prove2.me/submissions/b39daac0-416e-4139-9efb-2683ba594f85

import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Theorems.hex_13.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_span
import Theorems.hex_5f.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_cS_span
import Theorems.hex_e7.hex_ae.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_cS_span
import Theorems.hex_2b.hex_f8.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_cS_span
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution : NormOneUnitIdeal D := by
  intro z
  refine ⟨CU.cS D (Submodule.span (𝓞 D.host.E) {(z : D.host.E)}), fun x => Iff.rfl, ?_⟩
  rw [CU.cS_span, Submodule.span_mul_span, Set.singleton_mul_singleton, Submodule.one_eq_span]
  congr 2
  rw [← Formalism.BasicNotions.Examples₂.star_eq_conj D.host (z : D.host.E)]
  exact z.2.2
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
