-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.coe_prod_sfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:05:21.323156+00:00
-- url     : https://prove2.me/submissions/92ee66af-161f-43d9-a769-aa1dbe743b66

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (α : Fin (WeightFamilies.dimY D j) → ℕ) :
    ((∏ i, sfr X la w i.succ ^ α i : ↥(Frac0 X la w)) : Lw X la w) = frac X la w (∑ i, α i) (secPow X la w α) := by
  show (Frac0 X la w).val (∏ i, sfr X la w i.succ ^ α i) = _
  rw [frac_apply, secPow, map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, ← mul_pow]
  show frac X la w 1 (sec X la w i.succ) ^ α i = _
  rw [frac_apply, pow_one]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
