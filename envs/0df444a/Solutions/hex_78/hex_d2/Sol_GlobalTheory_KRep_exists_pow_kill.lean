-- Prove2me | solution 1 for GlobalTheory.KRep.exists_pow_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:58:41.676376+00:00
-- url     : https://prove2.me/submissions/275db114-ddf1-420f-b81e-0fd270faf50e

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
namespace GlobalTheory.KRep
theorem _root_.solution {B : Type} [AddCommGroup B] [Module Λ B] (hB : Tors Λ B) {ι : Type} [Finite ι] (x : ι → B) :
    ∃ n : ℕ, ∀ r ∈ maximalIdeal Λ ^ (n + 1), ∀ i, r • x i = 0 := by
  choose k hk using fun i => hB (x i)
  cases nonempty_fintype ι
  refine ⟨∑ i, k i, fun r hr i => hk i r (Ideal.pow_le_pow_right ?_ hr)⟩
  calc k i ≤ ∑ j, k j := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    _ ≤ ∑ j, k j + 1 := Nat.le_succ _
end GlobalTheory.KRep
