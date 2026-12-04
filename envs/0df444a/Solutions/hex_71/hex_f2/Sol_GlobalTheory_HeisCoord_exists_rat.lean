-- Prove2me | solution 1 for GlobalTheory.HeisCoord.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:17:25.533073+00:00
-- url     : https://prove2.me/submissions/80aeb680-286b-4cc3-abf3-ab56f8ebb35e

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_BesselChar_mulVec_map
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_BesselCompare_co_surj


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
theorem _root_.solution {B : HSp D} {γ : GA D B} (hγ : γ ∈ GQ B) (x : B.V) : ∃ x', actV B γ x = vecA B x' := by
  obtain ⟨γ', -, h⟩ := hγ
  have hm : Formalism.L2.Theta.mt B γ = (γ' : Matrix (Fin B.rank) (Fin B.rank) D.host.E).map (incA D) :=
    (congrArg Units.val h).symm
  obtain ⟨v, hv⟩ := BesselCompare.co_surj B
    ((γ' : Matrix (Fin B.rank) (Fin B.rank) D.host.E) *ᵥ BesselCompare.co B x)
  refine ⟨v, ?_⟩
  have := BesselChar.mulVec_map (incA D) (γ' : Matrix (Fin B.rank) (Fin B.rank) D.host.E) (BesselCompare.co B x)
  rw [← hv] at this
  unfold actV
  rw [hm]
  exact this
end GlobalTheory.HeisCoord
