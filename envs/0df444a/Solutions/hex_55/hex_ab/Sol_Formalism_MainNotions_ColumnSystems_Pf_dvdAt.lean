-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dvdAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:59.226346+00:00
-- url     : https://prove2.me/submissions/8c7388e6-4bd6-4cd8-8ef8-87a9c5a3c41f

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
import Theorems.hex_55.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_fiber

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : DvdAt := by
  intro C0 CE1 CE2 X j b _ μ hμ
  classical
  rw [Nblk]
  refine Nat.mul_dvd_mul_right ?_ _
  have hf : ∀ x, ∏ v ∈ Finset.univ.filter (fun v => (symVar C0 CE1 CE2 X j v).1 = x), (μ v).factorial ∣
      (cdeg C0 CE1 CE2 X j b x).factorial := by
    intro x
    rw [← sum_fiber C0 CE1 CE2 X j b μ hμ x]
    convert Nat.prod_factorial_dvd_factorial_sum _ _
  have he : expFact μ = ∏ x : X.TT × Bool,
      ∏ v ∈ Finset.univ.filter (fun v => (symVar C0 CE1 CE2 X j v).1 = x), (μ v).factorial := by
    rw [expFact, Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero)]
    exact (Finset.prod_fiberwise Finset.univ (fun v => (symVar C0 CE1 CE2 X j v).1) _).symm
  rw [he]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun x _ => hf x
end Formalism.MainNotions.ColumnSystems.Pf
