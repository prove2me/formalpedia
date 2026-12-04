-- Prove2me | solution 1 for QuantumXoP.Security.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T21:39:42.85471+00:00
-- url     : https://prove2.me/submissions/b6316a61-129d-44a3-ae96-1aec867d6a6b

import Mathlib
import Definitions.hex_44.hex_34.Def_QuantumXoP_Security_Fourier

namespace XoPAux

open QuantumXoP.Security
open QAlgorithms
open scoped ComplexConjugate

variable {n : ℕ}

lemma dotBits_add (a x y : Qubits n) : dotBits a (x + y) = dotBits a x + dotBits a y := by
  simp only [dotBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.add_apply]
  cases a k <;> cases x k <;> cases y k <;> decide

lemma chiStr_add (a x y : Qubits n) : chiStr a (x + y) = chiStr a x * chiStr a y := by
  simp only [chiStr, dotBits_add]
  cases hx : dotBits a x <;> cases hy : dotBits a y <;>
    simp only [show (true + true : Bool) = false from rfl, show (true + false : Bool) = true from rfl,
      show (false + true : Bool) = true from rfl, show (false + false : Bool) = false from rfl,
      if_true, if_false, Bool.false_eq_true] <;> norm_num

lemma chi_add (γ f g : Fn n) : chi γ (f + g) = chi γ f * chi γ g := by
  simp only [chi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  simp only [Pi.add_apply]
  exact chiStr_add (γ x) (f x) (g x)

lemma add_self_zero (g : Fn n) : g + g = 0 := by
  have hb : ∀ b : Bool, b + b = 0 := by decide
  funext x i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact hb _

lemma inner_shift (H : Fn n → ℂ) (γ g : Fn n) :
    (∑ f : Fn n, conj (chi γ f) * H (f + g)) = conj (chi γ g) * ∑ a : Fn n, conj (chi γ a) * H a := by
  rw [← Equiv.sum_comp (Equiv.addRight g) (fun f => conj (chi γ f) * H (f + g))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.coe_addRight]
  rw [chi_add, map_mul, add_assoc, add_self_zero, add_zero]
  ring

end XoPAux

open QuantumXoP.Security

open QAlgorithms
open scoped ComplexConjugate

theorem solution {n : ℕ} (H G : Fn n → ℂ) (γ : Fn n) :
    fourierCoeff (conv H G) γ = fourierCoeff H γ * fourierCoeff G γ := by
  unfold QuantumXoP.Security.fourierCoeff QuantumXoP.Security.innerF QuantumXoP.Security.conv
  set c : ℂ := (Fintype.card (Fn n) : ℂ)⁻¹ with hc
  have main : (∑ f : Fn n, ∑ g : Fn n, conj (chi γ f) * (H (f + g) * G g))
      = (∑ a : Fn n, conj (chi γ a) * H a) * (∑ g : Fn n, conj (chi γ g) * G g) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    calc ∑ f : Fn n, conj (chi γ f) * (H (f + g) * G g)
        = (∑ f : Fn n, conj (chi γ f) * H (f + g)) * G g := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _; ring
      _ = (conj (chi γ g) * ∑ a : Fn n, conj (chi γ a) * H a) * G g := by
          rw [XoPAux.inner_shift]
      _ = (∑ a : Fn n, conj (chi γ a) * H a) * (conj (chi γ g) * G g) := by ring
  have e1 : (∑ f : Fn n, conj (chi γ f) * (c * ∑ g : Fn n, H (f + g) * G g))
      = c * ∑ f : Fn n, conj (chi γ f) * ∑ g : Fn n, H (f + g) * G g := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; ring
  rw [e1]
  rw [show (∑ f : Fn n, conj (chi γ f) * ∑ g : Fn n, H (f + g) * G g)
        = ∑ f : Fn n, ∑ g : Fn n, conj (chi γ f) * (H (f + g) * G g) from by
      apply Finset.sum_congr rfl; intro f _; rw [Finset.mul_sum]]
  rw [main]
  ring
