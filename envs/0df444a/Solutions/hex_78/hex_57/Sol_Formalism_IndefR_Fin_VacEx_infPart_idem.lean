-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.infPart_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:32.675242+00:00
-- url     : https://prove2.me/submissions/b099c607-1e61-4a9f-b2ef-3cfc72efde66

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_b4.hex_7f.Thm_Formalism_IndefR_Fin_VacEx_infPart_placeIdem
import Theorems.hex_f7.hex_b5.Thm_Formalism_IndefR_Fin_VacEx_idem_mul_eps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (he : e * e = e)
    (hc : e * cA D e = 0) (hε : IsPlaceIdem D v ε) (hs : e + cA D e = algebraMap (AF D.host.F) (AE D) ε) :
    infPart D e = 0 := by
  rw [← idem_mul_eps he hc hs, map_mul, infPart_placeIdem hε, mul_zero]
end Formalism.IndefR.Fin.VacEx
