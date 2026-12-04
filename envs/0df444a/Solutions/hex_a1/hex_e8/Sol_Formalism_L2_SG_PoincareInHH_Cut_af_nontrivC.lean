-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.af_nontrivC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:37.087328+00:00
-- url     : https://prove2.me/submissions/6bd0c0e8-b71e-4b81-8af2-2b2a206568d5

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (F : Type) [Field F] [NumberField F] : Nontrivial (Af F) := by
  first
  | infer_instance
  | (unfold Af; infer_instance)
  | (obtain ⟨p, hp0, hp⟩ := (Ring.not_isField_iff_exists_prime).1 (NumberField.RingOfIntegers.not_isField F)
     let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨p, hp, hp0⟩
     refine ⟨⟨0, 1, fun h => ?_⟩⟩
     have h' := congrArg (fun z : Af F => (z : ∀ w, IsDedekindDomain.HeightOneSpectrum.adicCompletion F w) v) h
     first
     | exact (zero_ne_one (α := IsDedekindDomain.HeightOneSpectrum.adicCompletion F v)) h'
     | exact zero_ne_one h')
end Formalism.L2.SG.PoincareInHH.Cut
