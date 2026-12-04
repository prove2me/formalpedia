-- Prove2me | solution 1 for GlobalTheory.NL.XNTransfer.image_map_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:13:49.654611+00:00
-- url     : https://prove2.me/submissions/fb80c69d-4eb7-4147-b7e9-1eb32093eba1

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SepOfHausdorff
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseField
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.XNTransfer
namespace GlobalTheory.NL.XNTransfer
theorem _root_.solution {O R M : Type} [CommRing O] [AddCommGroup R] [Module O R] [AddCommGroup M]
    [Module O M] (S : Set (R ⊗[O] M)) :
    (TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearEquiv.refl O M).toLinearMap) '' S = S := by
  have : TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearEquiv.refl O M).toLinearMap = LinearMap.id :=
    TensorProduct.map_id
  rw [this]
  exact Set.image_id S
end GlobalTheory.NL.XNTransfer
