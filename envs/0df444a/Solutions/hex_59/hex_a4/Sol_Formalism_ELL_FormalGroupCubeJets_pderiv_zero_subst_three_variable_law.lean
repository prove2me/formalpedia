-- Prove2me | solution 1 for Formalism.ELL.FormalGroupCubeJets.pderiv_zero_subst_three_variable_law
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:36:09.452338+00:00
-- url     : https://prove2.me/submissions/45c2a94d-2aed-425c-aa4a-555d55de2914

import Mathlib
import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_29.hex_15.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsCube
import Theorems.hex_59.hex_a6.Thm_Formalism_ELL_FormalGroupCubeJets_rti
import Theorems.hex_6f.hex_64.Thm_Formalism_ELL_FormalGroupCubeJets_constantCoeff_two_variable_law
import Theorems.hex_c0.hex_35.Thm_Formalism_ELL_FormalGroupCubeJets_pderiv_two_variable_law_other
import Theorems.hex_3d.hex_39.Thm_Formalism_ELL_FormalGroupCubeJets_three_variable_law_eq_subst_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupCubeJets
open MvPowerSeries Formalism.G Formalism.G.LogCR Formalism.G.LogP
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable (F : FormalGroup (unitBall K))
namespace Formalism.ELL.FormalGroupCubeJets
theorem _root_.solution (ψ : PowerSeries K) : Dj F 0 (ψ.subst (F3 F)) = (invD F ψ).subst (F3 F) := by
  rw [three_variable_law_eq_subst_first]
  exact rti F ψ (constantCoeff_two_variable_law F 1 2) 0 (pderiv_two_variable_law_other F 1 2 0 (by decide) (by decide))
end Formalism.ELL.FormalGroupCubeJets
