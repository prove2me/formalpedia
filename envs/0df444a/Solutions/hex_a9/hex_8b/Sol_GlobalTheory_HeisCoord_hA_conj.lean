-- Prove2me | solution 1 for GlobalTheory.HeisCoord.hA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:40.581147+00:00
-- url     : https://prove2.me/submissions/1fe2ac7f-cd83-4699-969e-be1cad892b1c

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_27.hex_77.Thm_GlobalTheory_HeisCoord_hA_mt
import Theorems.hex_db.hex_28.Thm_GlobalTheory_HeisCoord_actV_conj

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
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.HeisCoord
theorem _root_.solution {g : GA D B} (n : GA D B) {v w : B.V} (hv : Formalism.L2.Theta.mt B g *ᵥ vecA B v = vecA B v)
    (hw : Formalism.L2.Theta.mt B g *ᵥ vecA B w = vecA B w) :
    hA B (actV B (g * n * g⁻¹) v) (vecA B w) = hA B (actV B n v) (vecA B w) := by
  rw [actV_conj n hv]
  conv_lhs => rw [← hw]
  exact hA_mt B g _ _
end GlobalTheory.HeisCoord
