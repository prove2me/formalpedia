-- Prove2me | solution 1 for Formalism.IndefR.Fin.lsd_tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:46:21.191816+00:00
-- url     : https://prove2.me/submissions/ea5130c5-914b-40cc-af39-3428abdaed96

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_58.hex_48.Thm_Formalism_IndefR_Fin_lsd_smul_pairA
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
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
namespace Formalism.IndefR.Fin
theorem _root_.solution (r : D.host.F) (α : Af D.host.F) (e : D.host.E) :
    pairA D.host.F 0 (algebraMap D.host.F (Af D.host.F) r * α) ⊗ₜ[D.host.F] e =
      pairA D.host.F 0 α ⊗ₜ[D.host.F] (algebraMap D.host.F D.host.E r * e) := by
  rw [← lsd_smul_pairA, TensorProduct.smul_tmul, Algebra.smul_def]
end Formalism.IndefR.Fin
