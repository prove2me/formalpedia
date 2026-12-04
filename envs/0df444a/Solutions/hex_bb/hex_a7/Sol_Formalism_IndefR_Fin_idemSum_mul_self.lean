-- Prove2me | solution 1 for Formalism.IndefR.Fin.idemSum_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:46:01.341338+00:00
-- url     : https://prove2.me/submissions/469fc64f-438c-4bd9-8c4a-93f6ee99b52d

import Definitions.hex_62.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FrameInt
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_d3.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartSplitIdem
import Theorems.hex_ac.hex_9d.Thm_Formalism_IndefR_Fin_idemSum_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} (he : IsIdemSum e P) : e * e = e := by
  classical
  obtain ⟨es, hes, hsum, horth⟩ := idemSum_orth P e he
  rw [hsum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hji => (horth i hi j hj (Ne.symm hji)).1) (fun h => absurd hi h)]
  exact (hes i hi).1
end Formalism.IndefR.Fin
