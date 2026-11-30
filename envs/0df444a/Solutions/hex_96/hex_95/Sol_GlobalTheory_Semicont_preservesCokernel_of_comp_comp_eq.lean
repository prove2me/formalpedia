-- Prove2me | solution 1 for GlobalTheory.Semicont.preservesCokernel_of_comp_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:00.988232+00:00
-- url     : https://prove2.me/submissions/0a7ede8f-d03f-489b-ba16-5c45281585ba

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
namespace GlobalTheory.Semicont
theorem _root_.solution {X Y : C} (f : X ⟶ Y) [HasCokernel f] (u : Y ⟶ X)
    (hu : f ≫ u ≫ f = f) : PreservesColimit (parallelPair f 0) F := by
  let t : cokernel f ⟶ Y := cokernel.desc f (𝟙 Y - u ≫ f) (by simp [Preadditive.comp_sub, hu])
  have h1 : cokernel.π f ≫ t = 𝟙 Y - u ≫ f := cokernel.π_desc _ _ _
  have h2 : t ≫ cokernel.π f = 𝟙 _ := by
    rw [← cancel_epi (cokernel.π f)]
    simp [reassoc_of% h1, Preadditive.sub_comp]
  have : Epi (F.map (cokernel.π f)) :=
    (SplitEpi.mk (f := F.map (cokernel.π f)) (F.map t) (by rw [← F.map_comp, h2, F.map_id])).epi
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    ((isColimitMapCoconeCoforkEquiv' F (cokernel.condition f)).symm
      (CokernelCofork.IsColimit.ofπ' _ (by rw [← F.map_comp, cokernel.condition, F.map_zero])
        fun k hk => ⟨F.map t ≫ k, ?_⟩))
  rw [← F.map_comp_assoc, h1, F.map_sub, F.map_id, F.map_comp, Preadditive.sub_comp,
    Category.assoc, hk, comp_zero, sub_zero, Category.id_comp]
end GlobalTheory.Semicont
