-- Prove2me | solution 1 for GlobalTheory.HeisCoord.exists_rat_hA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:36.912936+00:00
-- url     : https://prove2.me/submissions/c82fb9d2-8515-4fbf-a762-f2d724513fa6

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_71.hex_f2.Thm_GlobalTheory_HeisCoord_exists_rat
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
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
namespace GlobalTheory.HeisCoord
theorem _root_.solution {B : HSp D} {γ : GA D B} (hγ : γ ∈ GQ B) (x y : B.V) :
    ∃ s, hA B (actV B γ x) (vecA B y) = incA D s := by
  obtain ⟨x', h⟩ := exists_rat hγ x
  exact ⟨_, by rw [h, BesselCompare.hA_vec]⟩
end GlobalTheory.HeisCoord
