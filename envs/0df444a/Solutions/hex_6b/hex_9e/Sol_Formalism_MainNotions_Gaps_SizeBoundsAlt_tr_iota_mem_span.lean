-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_iota_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:11:42.769771+00:00
-- url     : https://prove2.me/submissions/edaa7945-d5cd-4349-9c5b-55d0f130de82

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_f0.hex_11.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_iota_smul_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution [FiniteDimensional K V] (Hm : Herm N2 dH) (f : V) :
    tr_iota Hm f ∈ Submodule.span ℝ (Set.range fun p : Fin (finrank K V) × Fin (finrank ℚ K) =>
      tr_iota Hm ((Module.finBasis ℚ K p.2) • (Module.finBasis K V p.1))) := by
  set b := Module.finBasis K V
  set ω := Module.finBasis ℚ K
  rw [← b.sum_repr f, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hcc : b.repr f j = ∑ i, ((ω.repr (b.repr f j) i : ℚ) : K) * ω i := by
    conv_lhs => rw [← ω.sum_repr (b.repr f j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [hcc, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul, tr_iota_smul_rat]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
