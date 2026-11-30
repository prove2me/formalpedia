-- Prove2me | solution 1 for Formalism.DimensionVariation.coupled_bound_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:26:38.016313+00:00
-- url     : https://prove2.me/submissions/cfce8984-2963-4290-98d5-e2cd36dcd9d1

import Mathlib
import Definitions.hex_93.hex_da.Def_Formalism_ThetaSupremumBounds_StatementCB
import Definitions.hex_4e.hex_3c.Def_Formalism_ThetaSupremumBounds_DivIneqRecordTwoConst6
import Definitions.hex_dd.hex_66.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DescendedNorm
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Theorems.hex_34.hex_5d.Thm_Formalism_DimensionVariation_sharp_norm
import Theorems.hex_23.hex_51.Thm_Formalism_DimensionVariation_sharp_entries
import Theorems.hex_d5.hex_41.Thm_Formalism_DimensionVariation_coupled_product
import Theorems.hex_13.hex_6c.Thm_Formalism_DimensionVariation_coupled_norm
import Theorems.hex_aa.hex_13.Thm_Formalism_DimensionVariation_sharp_cost
import Theorems.hex_f9.hex_a1.Thm_Formalism_DimensionVariation_path_sum_alt
import Theorems.hex_9e.hex_a9.Thm_Formalism_DimensionVariation_column_paths

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open scoped Real
open Formalism Formalism.DimensionVariation
open Formalism.LatticeIndexTer (ph)
open Formalism.DivisionValues (fnorm chainFun chainMat)
open CB
namespace Formalism.DimensionVariation
theorem _root_.solution : LemmaCB :=
  ⟨sharp_entries, coupled_product, path_sum_alt, column_paths, sharp_norm,
    coupled_norm, sharp_cost⟩
end Formalism.DimensionVariation
