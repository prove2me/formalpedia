-- Prove2me | solution 1 for PI.VolStabSW.muInvInf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:31:19.547876+00:00
-- url     : https://prove2.me/submissions/90f80cc9-ea8d-4b26-94c8-a04f6e89a8b2

import Mathlib
import Definitions.hex_b8.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoFibInv
import Definitions.hex_db.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMuInv
import Theorems.hex_9b.hex_91.Thm_PI_VolStabSW_TopoMuInv_selfDual_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabSW
theorem _root_.solution (hU : SdUniq) : MuInvInf := by
  intro F E _ _ _ _ _ σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ μinf hμ h
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  exact (hU F E σ hCM M J hJ ha hc a ha1 ha2 X0 hT hdet ψ hψ).1 _ _
    (TopoMuInv.selfDual_map (Ainf F) σ J (psiInf F ψ) μinf hμ h) hμ
end PI.VolStabSW
