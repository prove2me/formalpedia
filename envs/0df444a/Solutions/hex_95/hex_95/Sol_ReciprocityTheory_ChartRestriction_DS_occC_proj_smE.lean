-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.occC_proj_smE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:47:22.412289+00:00
-- url     : https://prove2.me/submissions/7dcf0644-0b6f-46ec-9cc1-8ca799415517

import Definitions.hex_fa.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccATensWordMem
import Definitions.hex_59.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccBLowKShiftF
import Definitions.hex_8d.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccurrencePhiSmoothL2
import Definitions.hex_61.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccCExistsPs
import Theorems.hex_45.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_projection_commutes_derived_action
import Theorems.hex_20.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_projection_preserves_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam lam' : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {T' : S7.KType ε (lowK ε lam')}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}
  {v₀ : T.V} {v₀' : T'.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap' : StdGap ε lam') (hP' : IsPsiFor ε lam' T' Ψ') (hv₀' : v₀' ≠ 0) (x : smD ε (rreg ε))
    (a b : Fin n) :
    ((smE ε (rreg ε) a b ⟨((Hlam ε Ψ' v₀').orthogonalProjectionOnto (x : L2 ε) : L2 ε),
        occC_proj_smD hgap' hP' hv₀' x x.2⟩ : smD ε (rreg ε)) : L2 ε) =
      ((Hlam ε Ψ' v₀').orthogonalProjectionOnto ((smE ε (rreg ε) a b x : smD ε (rreg ε)) : L2 ε) : L2 ε) := by
  exact projection_commutes_derived_action hgap' hP' hv₀' x (projection_preserves_smooth hgap' hP' hv₀' _ x.2) a b
end ReciprocityTheory.ChartRestriction.DS
