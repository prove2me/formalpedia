-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:06.833226+00:00
-- url     : https://prove2.me/submissions/e7314c0d-c5c8-4cae-a187-b0f5fdfeeda7

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_Inhab_twoPrimeField_mem_level_of_coprime
import Theorems.hex_42.hex_20.Thm_Formalism_BasicNotions_primeClass_eq_splitK_iff
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (h : T ∈ ex) (hp : T.Prime)
    (hc : (host2 B u0 ex).cls T = .splitK) : T ∈ (host2 B u0 ex).levelPrimes := by
  refine twoPrimeField_mem_level_of_coprime B u0 ex h ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_)
  exact ((primeClass_eq_splitK_iff _).1 hc).1 (Nat.mem_primeFactors.2 ⟨hp, hd, B.QS_pos.ne'⟩)
end Formalism.MainNotions.Inhab
