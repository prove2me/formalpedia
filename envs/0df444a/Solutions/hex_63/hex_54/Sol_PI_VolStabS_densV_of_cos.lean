-- Prove2me | solution 1 for PI.VolStabS.densV_of_cos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:51.033682+00:00
-- url     : https://prove2.me/submissions/7e9c73a4-68c3-442a-8b63-a56e2d4f56b9

import Mathlib
import Definitions.hex_11.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCos
import Definitions.hex_2b.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSt
import Theorems.hex_fa.hex_c2.Thm_PI_VolStabS_densV_of
import Theorems.hex_f0.hex_08.Thm_PI_VolStabS_densVLC_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Topology
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution (hT : TensAll) (hNA : TensNA) (hC : DensVCs) : DensV :=
  densV_of hT hNA (densVLC_of hT hNA hC)
end PI.VolStabS
