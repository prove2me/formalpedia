-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.norm_apply_le_infNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:17:41.19481+00:00
-- url     : https://prove2.me/submissions/a9120ce2-506a-47af-9dd5-f63fcbf6511b

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (X : Matrix (Fin n) (Fin n) 𝔸[K]) (i j : Fin n)
    (w : InfinitePlace K) : ‖(X i j).1 w‖ ≤ infNorm X := by
  unfold infNorm
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ w : InfinitePlace K,
    ‖(X i j).1 w‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      norm_nonneg _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : InfinitePlace K,
    ‖(X i j).1 w‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun w : InfinitePlace K => ‖(X i j).1 w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
end GroundTheory.Automorphic.GJGlobal
