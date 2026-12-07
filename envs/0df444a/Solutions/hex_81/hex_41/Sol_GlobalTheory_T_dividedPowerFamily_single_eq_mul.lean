-- Prove2me | solution 1 for GlobalTheory.T.dividedPowerFamily_single_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:21:29.518435+00:00
-- url     : https://prove2.me/submissions/021d8184-821a-4a85-b594-369257ae968b

import Mathlib
import Definitions.hex_ce.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerFamilySingleEqMul
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerFamilySingleEqMulStatement
import Theorems.hex_de.hex_5d.Thm_GlobalTheory_CrysPrism_ofW_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ (i n : ℕ) (c : Wq l a), ofW t K e (Pi.single (i, n) c) = cstW t K c * uFam a K ^ (n % e) * dFam a K e (n / e) * xFam a K i := by
  first | exact @GlobalTheory.CrysPrism.ofW_single | exact GlobalTheory.CrysPrism.ofW_single | (intros; apply GlobalTheory.CrysPrism.ofW_single <;> assumption)
end _root_.GlobalTheory.T
