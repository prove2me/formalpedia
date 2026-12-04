-- Prove2me | solution 1 for Formalism.IndefR.Fin.phiE_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:33:53.70337+00:00
-- url     : https://prove2.me/submissions/c79cd684-7bdf-491a-aec9-f1e8381d57b3

import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Theorems.hex_ef.hex_d9.Thm_Formalism_IndefR_Fin_sglV_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution {v w : HeightOneSpectrum (𝓞 D.host.F)} (h : v ≠ w) : phiE (D := D) v 1 * phiE w 1 = 0 := by
  unfold phiE
  rw [← map_mul]
  have : sA v 1 * sA w 1 = 0 := Prod.ext (by show (0 : Ainf D.host.F) * 0 = 0; rw [mul_zero]) (sglV_orth h)
  rw [this, map_zero]
end Formalism.IndefR.Fin
