-- Prove2me | solution 1 for DerivativeChainContinuation.sixth9_polynomial_error_budgets
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:55:58.261139+00:00
-- url     : https://prove2.me/submissions/ba7b3dae-0e95-4eef-bf30-a1f7e4048ff2

import Mathlib
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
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
    (∑ k : Fin 29,|sixth9InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth9PolynomialDelta i := by
  fin_cases i
  · change (∑ k : Fin 29,|sixth9PCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(29/1000)
    let weights : Fin 29 → ℝ := ![(4977854922773/281474976710656),(830969399423/140737488355328),(769651696289/281474976710656),(340386314209/281474976710656),(34894073965/70368744177664),(54441477907/281474976710656),(10229007593/140737488355328),(3725397195/140737488355328),(2639809441/281474976710656),(912185197/281474976710656),(153969801/140737488355328),(50832565/140737488355328),(8210721/70368744177664),(2595851/70368744177664),(3212085/281474976710656),(971797/281474976710656),(143669/140737488355328),(41479/140737488355328),(23367/281474976710656),(3209/140737488355328),(1721/281474976710656),(113/70368744177664),(59/140737488355328),(31/281474976710656),(9/281474976710656),(3/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 29) : |sixth9PCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth9PCoeffs]
    calc
      _≤∑ k : Fin 29,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(29/1000) := by norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 29,|(if h : k.val+3<25 then sixth9FastTwoPCoeffs ⟨k.val+3,h⟩ else 0)| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(9/200)
    let weights : Fin 29 → ℝ := ![(6590375866293/281474976710656),(1923444004963/140737488355328),(619905128457/140737488355328),(348166785991/281474976710656),(87600251785/281474976710656),(18948702231/281474976710656),(2954275831/281474976710656),(9698165/70368744177664),(304131131/281474976710656),(89100401/140737488355328),(77651599/281474976710656),(29471849/281474976710656),(10218517/281474976710656),(3293377/281474976710656),(989803/281474976710656),(275033/281474976710656),(8599/35184372088832),(3595/70368744177664),(919/140737488355328),(345/281474976710656),(405/281474976710656),(217/281474976710656),(0),(0),(0),(0),(0),(0),(0)]
    have ht (k : Fin 29) : |(if h : k.val+3<25 then sixth9FastTwoPCoeffs ⟨k.val+3,h⟩ else 0)| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth9FastTwoPCoeffs]
    calc
      _≤∑ k : Fin 29,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(9/200) := by norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 29,|(if h : k.val+3<25 then sixth9FastThreePCoeffs ⟨k.val+3,h⟩ else 0)| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(73/1000)
    let weights : Fin 29 → ℝ := ![(11568230789065/281474976710656),(5508826808771/281474976710656),(1004730976601/140737488355328),(688553100199/281474976710656),(227176547645/281474976710656),(36695090069/140737488355328),(2926536377/35184372088832),(7412001731/281474976710656),(2335678311/281474976710656),(183496099/70368744177664),(230288003/281474976710656),(72193281/281474976710656),(1414023/17592186044416),(7090027/281474976710656),(2222283/281474976710656),(696765/281474976710656),(109273/140737488355328),(68579/281474976710656),(10765/140737488355328),(6763/281474976710656),(2125/281474976710656),(669/281474976710656),(0),(0),(0),(0),(0),(0),(0)]
    have ht (k : Fin 29) : |(if h : k.val+3<25 then sixth9FastThreePCoeffs ⟨k.val+3,h⟩ else 0)| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth9FastThreePCoeffs]
    calc
      _≤∑ k : Fin 29,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(73/1000) := by norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,Fin.sum_univ_succ]
