-- Prove2me | solution 1 for GlobalTheory.Harm.inv_mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:24:36.774935+00:00
-- url     : https://prove2.me/submissions/c0458bea-6ea3-4c92-9bb2-cc8adddfdde7

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (g : GL κ ℂ) (hg : (g : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) :
    ((g⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by
  have : ((g⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) = star (g : Matrix κ κ ℂ) :=
    Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.mp hg)
  rw [this]; exact Unitary.star_mem hg
end GlobalTheory.Harm
