-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.eDy_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:27:40.456705+00:00
-- url     : https://prove2.me/submissions/65520882-08c9-4011-92e9-cc730af6d0cf

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (h2 : (2 : 𝓞 D.host.F) ∉ v.asIdeal) : eDy (D := D) v = 0 := by
  unfold eDy; rw [if_neg h2]
end Formalism.IndefR.Fin.VacEx
