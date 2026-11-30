-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Rt.locType_of_tiesLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:25:16.450185+00:00
-- url     : https://prove2.me/submissions/36a98e65-fb9e-43b5-b2fa-17e9a345c6e9

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
import Theorems.hex_3b.hex_37.Thm_DiscreteGroups_sglob_DzType_Rt_locType_of_serParamLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.SerSys
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.factTypePrime
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzType.Rt
theorem _root_.solution {D : D7} {L : ∀ k, LabelDatum (D.host.g k)} {S : ∀ k, Sys (D.host.g k)} {rc : Corr D}
    (hL : LabTie D L) (hS : ∀ k, (S k).IsOf (L k)) (hC : LocComp D rc) (hP : LabParamLe D.R.nV D L rc) :
    LocType D S :=
  locType_of_serParamLe hC fun k v => by
    rw [← (hL k).1, show (S k).e = eSerC (L k) from funext fun n => funext (hS k n)]
    exact hP k v
end DiscreteGroups.sglob.DzType.Rt
