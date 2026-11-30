-- Prove2me | solution 1 for GlobalTheory.res_cor_H1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:58:11.280793+00:00
-- url     : https://prove2.me/submissions/814cc06e-715d-4599-982b-4b317a4c695e

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
import Theorems.hex_ec.hex_0f.Thm_GlobalTheory_InducedSectionsSpanStatement_coreCor_of_isOpen
import Theorems.hex_69.hex_27.Thm_GlobalTheory_InducedSectionsSpanStatement_inclusion_GK_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.Loc
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    LiftingTheory.adm20 D HW F := by
  intro D HW F l _ K K' _ hle LL
  haveI := K.2
  haveI := K'.2
  have hidx := InducedSectionsSpanStatement.inclusion_GK_index K K' hle
  have hpos : 0 < Module.finrank ℚ_[l] ↥K.1 := Module.finrank_pos
  have hpos' : 0 < Module.finrank ℚ_[l] ↥K'.1 := Module.finrank_pos
  have hg : Module.finrank ℚ_[l] ↥K.1 / Module.finrank ℚ_[l] ↥K'.1
      = (Subgroup.inclusion hle).range.index := by
    rw [← hidx, Nat.mul_div_cancel _ hpos']
  haveI : (Subgroup.inclusion hle).range.FiniteIndex := ⟨fun h => by
    rw [h, zero_mul] at hidx; omega⟩
  rw [hg]
  refine InducedSectionsSpanStatement.coreCor_of_isOpen _ _ _ _ (Topology.IsEmbedding.inclusion hle) ?_ ?_
  · rw [Subgroup.inclusion_range]
    exact (IntermediateField.fixingSubgroup_isOpen K.1).preimage continuous_subtype_val
  · intro g b
    rw [(D.loc l).PD_actB, (D.loc l).PD_actB]
    rfl
end GlobalTheory
