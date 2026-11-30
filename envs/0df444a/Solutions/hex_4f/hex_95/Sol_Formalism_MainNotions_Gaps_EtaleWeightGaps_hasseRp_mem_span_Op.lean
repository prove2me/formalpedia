-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_span_Op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:05.453616+00:00
-- url     : https://prove2.me/submissions/fefbbe1f-a1b7-4622-84d5-63b6b2f9d6d2

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_7d.hex_23.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_smul_Op
import Theorems.hex_5e.hex_b6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_of_isCst
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {T : Set (Rp X la N)} (hT : ∀ t ∈ T, Tay.IsCst (tayRp X la N) t) {x : Rp X la N}
    (hx : x ∈ Submodule.span (Op X la N) T) (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β x ∈ Submodule.span (Op X la N) T := by
  induction hx using Submodule.span_induction generalizing β with
  | mem t ht =>
    rw [hasseRp_of_isCst X la (hT t ht)]
    split_ifs
    · exact Submodule.subset_span ht
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx β) (hy β)
  | smul k x _ hx =>
    rw [hasseRp_smul_Op]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hx q.2)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
