-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dimV_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:32.568123+00:00
-- url     : https://prove2.me/submissions/599c70aa-2cb3-4a71-9b5a-57330d41c1a5

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Theorems.hex_97.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_weyl
import Theorems.hex_4b.hex_d7.Thm_Formalism_MainNotions_flipOneThree_Pf_flatW_dom
import Theorems.hex_7d.hex_5f.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
private theorem prod_univ_eq_prod_subtype_of_eq_one_off {n' : ℕ} (TT : Finset (Fin n')) (f : Fin n' → ℚ)
    (hf : ∀ s, s ∉ TT → f s = 1) : ∏ s : Fin n', f s = ∏ s : TT, f s.val := by
  rw [Finset.prod_coe_sort TT f]
  exact (Finset.prod_subset (Finset.subset_univ TT) (fun s _ hs => hf s hs)).symm
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hW : WeylV) {p n' : ℕ} (R : RS p n') (mm : ℕ) {TT : Finset (Fin n')} (A B : TT → ℕ) :
    ((dimV R.Kf (flatW (mm + 1) A B) : ℕ) : ℚ) = ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℚ) := by
  rw [dimV_weyl hW R mm _ (flatW_dom mm A B)]
  rw [prod_univ_eq_prod_subtype_of_eq_one_off TT _ (fun s hs => by rw [lamAt_flat, dif_neg hs])]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [lamAt_flat, dif_pos s.2]
end Formalism.MainNotions.flipOneThree.Pf
