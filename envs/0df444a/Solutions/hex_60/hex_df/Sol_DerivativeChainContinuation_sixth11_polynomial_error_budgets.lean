-- Prove2me | solution 1 for DerivativeChainContinuation.sixth11_polynomial_error_budgets
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:02:25.89468+00:00
-- url     : https://prove2.me/submissions/82a0497c-ed9e-4db9-bece-979623a10b53

import Mathlib
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


theorem solution (i : Fin 3) :
    (∑ k : Fin 22,|sixth11InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth11PolynomialDelta i := by
  fin_cases i
  · change (∑ k : Fin 22,|sixth11OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(3/500)
    let weights : Fin 22 → ℝ := ![(1508598095161/281474976710656),(7940305979/281474976710656),(487986011/8796093022208),(278285509/140737488355328),(180875789/281474976710656),(6153329/140737488355328),(2101635/281474976710656),(113383/140737488355328),(5803/70368744177664),(3843/281474976710656),(57/70368744177664),(31/140737488355328),(1/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 22) : |sixth11OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth11OnePCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(3/500) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 22,|sixth11TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(51/1000)
    let weights : Fin 22 → ℝ := ![(1905865181639/70368744177664),(2278247431843/140737488355328),(1504242954171/281474976710656),(26482074807/17592186044416),(51470657349/140737488355328),(21401492519/281474976710656),(1761422037/140737488355328),(333084189/281474976710656),(46563895/281474976710656),(35294999/281474976710656),(11325669/281474976710656),(1257419/140737488355328),(175889/140737488355328),(4291/140737488355328),(25835/281474976710656),(10513/281474976710656),(359/35184372088832),(283/140737488355328),(61/281474976710656),(11/281474976710656),(9/281474976710656),(3/281474976710656)]
    have ht (k : Fin 22) : |sixth11TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth11TwoPCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(51/1000) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 22,|sixth11ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(97/1000)
    let weights : Fin 22 → ℝ := ![(23853290011565/281474976710656),(383882780681/35184372088832),(3947348881/281474976710656),(158035187869/281474976710656),(29058504053/140737488355328),(219165389/4398046511104),(2336893997/281474976710656),(146510909/281474976710656),(75467021/281474976710656),(39731603/281474976710656),(12001361/281474976710656),(327109/35184372088832),(11471/8796093022208),(6301/281474976710656),(3187/35184372088832),(10463/281474976710656),(179/17592186044416),(565/281474976710656),(61/281474976710656),(11/281474976710656),(9/281474976710656),(3/281474976710656)]
    have ht (k : Fin 22) : |sixth11ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth11ThreePCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(97/1000) := by norm_num [weights,Fin.sum_univ_succ]
