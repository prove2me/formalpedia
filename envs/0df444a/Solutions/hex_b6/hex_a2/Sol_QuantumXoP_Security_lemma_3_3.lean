-- Prove2me | solution 1 for QuantumXoP.Security.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T21:40:46.060051+00:00
-- url     : https://prove2.me/submissions/027e98c3-f767-432c-95f7-f5f1fa56a9d9

import Mathlib
import Definitions.hex_44.hex_34.Def_QuantumXoP_Security_Fourier

namespace XoPAux

open QuantumXoP.Security
open QAlgorithms

variable {n : ℕ}

lemma add_self_zero (g : Fn n) : g + g = 0 := by
  have hb : ∀ b : Bool, b + b = 0 := by decide
  funext x i; simp only [Pi.add_apply, Pi.zero_apply]; exact hb _

lemma add_cancel_left (u v : Fn n) : u + (u + v) = v := by
  have hb : ∀ p q : Bool, p + (p + q) = q := by decide
  funext x i; simp only [Pi.add_apply]; exact hb _ _

lemma add_cancel_right (u v : Fn n) : (v + u) + u = v := by
  have hb : ∀ p q : Bool, (q + p) + p = q := by decide
  funext x i; simp only [Pi.add_apply]; exact hb _ _

lemma card_ne : (Fintype.card (Fn n) : ℂ) ≠ 0 := by
  have h : 0 < Fintype.card (Fn n) := Fintype.card_pos
  exact_mod_cast h.ne'

lemma map_shift (E : PMF (Fn n)) (a f : Fn n) :
    (E.map (fun g => a + g)) f = E (f + a) := by
  rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (f + a)]
  · rw [if_pos]
    rw [add_comm f a, add_cancel_left]
  · intro g _ hg
    rw [if_neg]
    intro h
    apply hg
    rw [h, add_comm a g, add_cancel_right]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma xorLaw_apply (D E : PMF (Fn n)) (f : Fn n) :
    (xorLaw D E) f = ∑ a : Fn n, D a * E (f + a) := by
  rw [xorLaw, PMF.bind_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_shift]

end XoPAux

open QuantumXoP.Security

open QAlgorithms
open scoped ComplexConjugate

theorem solution {n : ℕ} (D E : PMF (Fn n)) :
    conv (density D) (density E) = density (xorLaw D E) := by
  funext f
  unfold QuantumXoP.Security.conv QuantumXoP.Security.density
  rw [XoPAux.xorLaw_apply]
  have hsum : ((∑ a : Fn n, D a * E (f + a)).toReal)
      = ∑ g : Fn n, (D (f + g)).toReal * (E g).toReal := by
    rw [ENNReal.toReal_sum (by intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top D a) (PMF.apply_ne_top E (f + a)))]
    rw [← Equiv.sum_comp (Equiv.addLeft f) (fun g => (D (f + g)).toReal * (E g).toReal)]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Equiv.coe_addLeft, ENNReal.toReal_mul]
    rw [show f + (f + a) = a from by rw [← add_assoc, XoPAux.add_self_zero, zero_add]]
  rw [hsum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  push_cast
  field_simp [XoPAux.card_ne]
