-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.FS_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:15:14.636296+00:00
-- url     : https://prove2.me/submissions/07cab92f-3dd2-4d9c-8014-7602dcf300bb

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOneStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplitStatement
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
import Definitions.hex_5f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnitsStatement
import Definitions.hex_a7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitRepresentativesSplitPrimeStatement
import Definitions.hex_6c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserSplitPlaceCmOrderNonunitStatement
import Definitions.hex_6c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceUniformiserIdeleStatement
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPairStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorTimesSplitPrimesExponentsStatement
import Definitions.hex_95.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
import Theorems.hex_48.hex_a9.Thm_GlobalTheory_CMVal_Euler_FS_zero
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_CMVal_Euler_FS_step
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_CMVal_Euler_update_le
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_CMVal_Euler_mem_aboveF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
variable {c : Ideal (OF E)} {χ : HChar E} {S : ℂ} (hω : ∀ u ∈ hatOUnits c, omega χ S u = 1)
  (hB : Summable (cs (hatOUnits c) (omega χ S) intI)) (hu : IsUnitary χ) (hS : 0 < S.re)
  {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v) [IsCMField E]
include hω hB hm
open Classical
namespace GlobalTheory.CMVal.Euler
theorem _root_.solution (hF : TrivOnF χ) (T : Finset (HeightOneSpectrum (𝓞 E))) {v : HeightOneSpectrum (OF E)} (hv : Splits v) {k : ℕ}
    (hk : m v = k + 1) (hT : ∀ w ∈ T, ¬ Over w v) {P : HeightOneSpectrum (𝓞 E)} (hP : Over P v) (h : ¬ LevelLe χ P k)
    (hr : ∀ w, Over w v → ¬ UnrAt χ w) :
    FS c χ S m T = (∏ w ∈ fib v, eulerFactor χ S w) * FS c χ S m (fib v ∪ T) := by
  rw [FS_step hω hB hm hF T hv hk hT, FS_zero hω (update_le hm v hk) T hP (by rwa [Function.update_self]),
    Finset.prod_eq_one fun w hw => by rw [eulerFactor, if_neg (hr w ((mem_aboveF w v).1 hw))]]
  ring
end GlobalTheory.CMVal.Euler
