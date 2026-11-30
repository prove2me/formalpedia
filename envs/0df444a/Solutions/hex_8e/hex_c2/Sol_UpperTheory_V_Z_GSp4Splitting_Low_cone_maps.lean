-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.cone_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:53.40373+00:00
-- url     : https://prove2.me/submissions/8d7d0c68-4aaa-489f-af27-820de355b61f

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Theorems.hex_ce.hex_dc.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_sets
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution {α : Type} (T : Finset α) (f g : α → Fin n) (hf : Set.InjOn f T) (hg : Set.InjOn g T)
    (h : ∀ p ∈ T, (∀ q ∈ T, g q ≠ f p) → ∀ q ∈ T, (∀ p ∈ T, f p ≠ g q) → f p < g q) :
    Cone (∑ p ∈ T, (ev (f p) - ev (g p))) := by
  rw [sum_sub_distrib, ← sum_image (f := ev) hf, ← sum_image (f := ev) hg]
  refine cone_sets _ _ (by rw [card_image_of_injOn hf, card_image_of_injOn hg]) ?_
  intro x hx hx' y hy hy'
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
  exact h p hp (fun q hq e => hx' (mem_image.2 ⟨q, hq, e⟩)) q hq fun p hp e => hy' (mem_image.2 ⟨p, hp, e⟩)
end UpperTheory.V.Z.GSp4Splitting.Low
