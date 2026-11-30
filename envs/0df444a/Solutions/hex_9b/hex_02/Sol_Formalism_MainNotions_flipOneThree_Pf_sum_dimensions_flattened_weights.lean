-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_dimensions_flattened_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:15.147426+00:00
-- url     : https://prove2.me/submissions/e2ff9f15-b77d-4355-b810-ea7de24753a7

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Theorems.hex_f0.hex_c9.Thm_Formalism_CountingSumsFrames_Top_levelCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hD : RestDims) {p n' : ℕ} (R : RS p n') (m : ℕ) (hm : 1 ≤ m) (TT : Finset (Fin n'))
    (A B : TT → ℕ) :
    ∑ j ∈ Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)),
        dL R (flatW m (fun s => A s - j s) (fun s => B s - j s)) =
      (dimHH (m := m) R.Kf TT (ex A) (ex B) : ℝ) / gaussianNumber (p ^ n') (m + 1) := by
  unfold dL
  rw [← Finset.sum_div]
  congr 1
  rw [(hD p n' R m hm TT A B).1]
  have h2 : ∀ j : TT → ℕ, dimV R.Kf (flatW m (fun s => A s - j s) (fun s => B s - j s)) =
      ∏ s, Formalism.CountingSumsFrames.dimHar m (A s - j s) (B s - j s) := fun j => (hD p n' R m hm TT _ _).2
  simp_rw [h2]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.prod_univ_sum (fun s : TT => Finset.range (min (A s) (B s) + 1))
    (fun s j => Formalism.CountingSumsFrames.dimHar m (A s - j) (B s - j))]
  exact Finset.prod_congr rfl fun s _ => Formalism.CountingSumsFrames.Top.levelCount m (A s) (B s)
end Formalism.MainNotions.flipOneThree.Pf
