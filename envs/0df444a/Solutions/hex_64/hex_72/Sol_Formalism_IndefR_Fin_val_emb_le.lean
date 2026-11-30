-- Prove2me | solution 1 for Formalism.IndefR.Fin.val_emb_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:00:25.842577+00:00
-- url     : https://prove2.me/submissions/48d153a0-95a1-4d1c-946b-fed106680673

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt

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
theorem _root_.solution (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F) (x : 𝓞 D.host.E) :
    Valued.v (ι (x : D.host.E)) ≤ 1 := by
  have hx : IsIntegral ℤ (ι (x : D.host.E)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) (ι : D.host.E →+* v.adicCompletion D.host.F)
      (RingHom.ext_int _ _) (NumberField.RingOfIntegers.isIntegral_coe x)
  have h2 : IsIntegral (v.adicCompletionIntegers D.host.F) (ι (x : D.host.E)) := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  rw [← hy]
  exact y.2
end Formalism.IndefR.Fin
