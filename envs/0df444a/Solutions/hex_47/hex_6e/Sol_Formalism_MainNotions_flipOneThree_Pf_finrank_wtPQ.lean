-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.finrank_wtPQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:32:24.870158+00:00
-- url     : https://prove2.me/submissions/255d5692-0183-4242-9d3e-b30e841cf3a3

import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
import Theorems.hex_97.hex_fb.Thm_Formalism_MainNotions_flipOneThree_Pf_nuOf_wtPQ_cast
import Theorems.hex_4a.hex_43.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_shift
import Theorems.hex_dd.hex_ff.Thm_Formalism_MainNotions_flipOneThree_Pf_finrank_weyl
import Theorems.hex_0d.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_hwt_eq
import Theorems.hex_1a.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_wtPQ_anti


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h3 : Formalism.MainNotions.ColumnSystems.adm3 D) (K : Type) [Field K] [CharZero K] (m a b : ℕ) :
    Module.finrank K (dualWeyl K (m + 1 + 1) (m + 1 + 1) (nuOf (wtPQ (m + 1) a b))) = dimHar (m + 1) a b := by
  have hanti : Antitone (nuOf (wtPQ (m + 1) a b)) := by
    intro i j hij
    have := wtPQ_anti (m + 1) a b (by omega) hij
    unfold nuOf
    omega
  have hq : (Module.finrank K (dualWeyl K (m + 1 + 1) (m + 1 + 1) (nuOf (wtPQ (m + 1) a b))) : ℚ) =
      (dimHar (m + 1) a b : ℚ) := by
    rw [finrank_weyl D h3 K _ _ hanti, ← weylDim_hwt_eq, ← weylDim_shift (m + 2) (hwt m a b) b]
    congr 1
    funext i
    exact nuOf_wtPQ_cast m a b i
  exact_mod_cast hq
end Formalism.MainNotions.flipOneThree.Pf
