-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_tsum_sumElim_7581867ebae1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:59.430824+00:00
-- url     : https://prove2.me/submissions/8ca266e4-6e31-45df-b913-ceb205ca6e51

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {f : ((ι ⊕ κ) → K) → ℂ} (hf : Summable fun ξ ↦ ‖f ξ‖) :
    ∑' ξ, f ξ = ∑' c : ι → K, ∑' η : κ → K, f (Sum.elim c η) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ K
  have h1 : Summable fun p : (ι → K) × (κ → K) ↦ f (e.symm p) :=
    (e.symm.summable_iff.mpr hf.of_norm)
  rw [← e.symm.tsum_eq, h1.tsum_prod' fun c ↦ h1.prod_factor c]
  rfl
end GroundTheory.Heights₂.Theta
