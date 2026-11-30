-- Prove2me | solution 1 for Formalism.IndefR.Fin.phiE_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:01:39.714333+00:00
-- url     : https://prove2.me/submissions/32fb91c0-7772-43ca-a9e8-e22bdc078a1e

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_01.Thm_Formalism_IndefR_Fin_sA_smul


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
variable {D : D7} (v : HeightOneSpectrum (𝓞 D.host.F))
namespace Formalism.IndefR.Fin
theorem _root_.solution (f : D.host.F) (a : v.adicCompletion D.host.F) :
    algebraMap D.host.F (AE D) f * phiE v a = phiE v (algebraMap D.host.F (v.adicCompletion D.host.F) f * a) := by
  unfold phiE
  rw [← sA_smul, map_mul, ← IsScalarTower.algebraMap_apply]
end Formalism.IndefR.Fin
