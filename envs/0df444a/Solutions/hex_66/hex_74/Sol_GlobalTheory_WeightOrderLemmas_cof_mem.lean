-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.cof_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:18.34735+00:00
-- url     : https://prove2.me/submissions/77c23cb4-ec43-4ed7-9857-6f01759784ac

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_84.hex_4e.Thm_GlobalTheory_WeightOrderLemmas_mem_tensor
import Theorems.hex_47.hex_23.Thm_GlobalTheory_WeightOrderLemmas_pev_cof_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]
variable [DecidableEq Ix]
variable [Fintype Ix]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution [CharZero K] {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K} (hP : Deg Prod.fst a P)
    (hI : Inv P) : aeval (val h (gen K n)) P ∈ tensorLat K K fun t => dualWeyl K n n (mu h a t) :=
  mem_tensor _ _ fun t z => pev_cof_mem h hP hI t z
end GlobalTheory.WeightOrderLemmas
