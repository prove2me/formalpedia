-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.pf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:40.756957+00:00
-- url     : https://prove2.me/submissions/3e091013-1a25-45b7-a945-9c7e1fef7d66

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
import Theorems.hex_ca.hex_10.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_apply
import Theorems.hex_2b.hex_b3.Thm_Formalism_MainNotions_G_ExtremalProjector_pow_mem_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (A : GLOps n K W) (S : Submodule K W) (x y : Fin n) (h1 : ∀ w ∈ S, A x y w ∈ S)
    (h2 : ∀ w ∈ S, A y x w ∈ S) (c T : ℕ) (w : W) (hw : w ∈ S) : pf A x y c T w ∈ S := by
  rw [pf_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (pow_mem_stable _ S h2 k _ (Submodule.smul_mem _ _ (pow_mem_stable _ S h1 k w hw))))
end Formalism.MainNotions.G.ExtremalProjector
