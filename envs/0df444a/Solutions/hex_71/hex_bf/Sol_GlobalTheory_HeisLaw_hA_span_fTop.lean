-- Prove2me | solution 1 for GlobalTheory.HeisLaw.hA_span_fTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:52.529696+00:00
-- url     : https://prove2.me/submissions/8c83d070-24c3-4c6e-b5fd-af079462d242

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_14.hex_6c.Thm_GlobalTheory_HeisLaw_hA_span_of
import Theorems.hex_d2.hex_c8.Thm_GlobalTheory_HeisLaw_hD_e_fTop
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution {v} (hv : v ∈ spanLt B d.e (d.ρ - 1)) : hA B v (vecA B d.fTop) = 0 :=
  hA_span_of d hv fun l hl => by rw [hA_vec, hD_e_fTop, if_neg (by omega), map_zero]
end GlobalTheory.HeisLaw
