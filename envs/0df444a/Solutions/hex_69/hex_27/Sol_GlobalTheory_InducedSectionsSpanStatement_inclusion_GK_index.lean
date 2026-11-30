-- Prove2me | solution 1 for GlobalTheory.InducedSectionsSpanStatement.inclusion_GK_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:46:04.107183+00:00
-- url     : https://prove2.me/submissions/0ace317d-f65e-46f5-9089-eb79ca1b687c

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
import Theorems.hex_1b.hex_66.Thm_GlobalTheory_InducedSectionsSpanStatement_GK_index_eq_finrank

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
open GlobalTheory GlobalTheory.InducedSectionsSpanStatement
open Formalism.BasicNotions.Loc
namespace GlobalTheory.InducedSectionsSpanStatement
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K K' : FinExt l) (hle : GK K ≤ GK K') :
    (Subgroup.inclusion hle).range.index * Module.finrank ℚ_[l] ↥K'.1
      = Module.finrank ℚ_[l] ↥K.1 := by
  rw [Subgroup.inclusion_range, ← GK_index_eq_finrank, ← GK_index_eq_finrank]
  exact Subgroup.relIndex_mul_index hle
end GlobalTheory.InducedSectionsSpanStatement
