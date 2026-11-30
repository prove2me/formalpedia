-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.smulS_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:41.098616+00:00
-- url     : https://prove2.me/submissions/7e2a19fd-72bc-4f6c-9fe4-bdfcc7a7951c

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) (g : PowerSeries LL) (k : ℤ) (N : ℕ)
    (hN : k - m < N) : smulS g f k = ∑ j ∈ Finset.range N, PowerSeries.coeff j g • f (k - j) := by
  unfold smulS
  apply finsum_eq_sum_of_support_subset
  intro j hj
  rw [Function.mem_support] at hj
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hjN
  push_neg at hjN
  apply hj
  rw [hf (k - j) (by omega), smul_zero]
end Formalism.MainNotions.N.Ln34.CrystallineExponents
