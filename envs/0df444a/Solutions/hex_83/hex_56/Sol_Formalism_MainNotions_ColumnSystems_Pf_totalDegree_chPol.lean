-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.totalDegree_chPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:09:19.979403+00:00
-- url     : https://prove2.me/submissions/b05c68e0-fa9b-4e78-a6dc-02d33b6fe36b

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {K : Type*} [CommSemiring K] (LL : ChainLetters N) (y : MvPolynomial (Fin N × Fin r) K)
    (hy : y ∈ chPol K r LL) : y.totalDegree ≤ ∑ a, LL.deg a := by
  unfold chPol Pol at hy
  rw [MvPolynomial.mem_restrictSupport_iff] at hy
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have h := hy (Finset.mem_coe.2 hm)
  have h' : ∀ i, multideg m i = LL.deg i := h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => h' i)
end Formalism.MainNotions.ColumnSystems.Pf
