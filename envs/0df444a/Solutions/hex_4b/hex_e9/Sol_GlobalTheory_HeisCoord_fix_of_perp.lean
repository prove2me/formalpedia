-- Prove2me | solution 1 for GlobalTheory.HeisCoord.fix_of_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:17:29.02484+00:00
-- url     : https://prove2.me/submissions/dd1b7ae1-5501-4080-94e0-6776f4de847b

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation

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
theorem _root_.solution {g : GA D B} {h : GA D A} (hg : EmbRel B A ι g h) {v : B.V} (hv : ∀ x, B.hD v (ι x) = 0) :
    Formalism.L2.Theta.mt B g *ᵥ vecA B v = vecA B v := by
  refine hg.2 (BesselCompare.co B v) ?_
  funext i
  rw [BesselCompare.frameMat_eq, BesselCompare.cT_mulVec]
  exact hv _
end GlobalTheory.HeisCoord
