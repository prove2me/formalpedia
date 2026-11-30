-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.star_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:01.703083+00:00
-- url     : https://prove2.me/submissions/109af4e4-a4b5-4d03-a387-be0a5110c609

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution {x : D.host.E} (hx : x ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) :
    star x ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
  obtain ⟨o, rfl⟩ := hx
  have hi : IsIntegral ℤ (star ((o : 𝓞 D.host.E) : D.host.E)) := by
    have := (RingOfIntegers.isIntegral_coe o).map (starRingEnd D.host.E).toIntAlgHom
    convert this using 1
    rfl
  exact ⟨⟨_, hi⟩, rfl⟩
end Formalism.IndefR.Fin.PDB
