-- Prove2me | solution 1 for TensorPCAGlauber.OddK.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:21:51.22174+00:00
-- url     : https://prove2.me/submissions/ee510777-d19f-4f11-90c8-aef51171aa1a

import Mathlib
import Definitions.hex_67.hex_b9.Def_TensorPCAGlauber_OddK_Hypercube

open MeasureTheory ProbabilityTheory

open TensorPCAGlauber.OddK

namespace TensorPCAGlauberAux

theorem flip_flip {N : ℕ} (i : Fin N) (x : Cube N) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i)) i) = x := by
  simp

def flipEquiv {N : ℕ} (i : Fin N) : Cube N ≃ Cube N where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := flip_flip i x
  right_inv x := flip_flip i x

theorem pair {N : ℕ} (i : Fin N) (f : Cube N → ℝ) (x : Cube N) :
    vec x i * f x + vec (Function.update x i (!x i)) i * f (Function.update x i (!x i)) =
      2 * pderiv i f x := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  unfold pderiv vec spin
  cases h : x i
  · have hx' : Function.update x i false = x := by rw [← h]; exact hx
    simp [hx']
    ring
  · have hx' : Function.update x i true = x := by rw [← h]; exact hx
    simp [hx']
    ring

theorem sum_stein {N : ℕ} (i : Fin N) (f : Cube N → ℝ) :
    ∑ x, pderiv i f x = ∑ x, vec x i * f x := by
  have h1 : ∑ x : Cube N, vec (Function.update x i (!x i)) i * f (Function.update x i (!x i)) =
      ∑ x, vec x i * f x :=
    Equiv.sum_comp (flipEquiv i) (fun x => vec x i * f x)
  have h2 : ∑ x : Cube N, (vec x i * f x +
      vec (Function.update x i (!x i)) i * f (Function.update x i (!x i))) =
      ∑ x, 2 * pderiv i f x := Finset.sum_congr rfl fun x _ => pair i f x
  rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum] at h2
  linarith

theorem stein {N : ℕ} (i : Fin N) (f : Cube N → ℝ) :
    avg (fun x => pderiv i f x) = avg (fun x => vec x i * f x) := by
  unfold avg
  rw [sum_stein]

theorem pderiv_self {N : ℕ} (i : Fin N) (f : Cube N → ℝ) (x : Cube N) :
    pderiv i (pderiv i f) x = 0 := by
  unfold pderiv
  simp

theorem pderiv_comm {N : ℕ} (i j : Fin N) (f : Cube N → ℝ) (x : Cube N) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · unfold pderiv
    rw [Function.update_comm hij, Function.update_comm hij, Function.update_comm hij,
      Function.update_comm hij]
    ring

theorem pderiv_mul {N : ℕ} (i j : Fin N) (hij : i ≠ j) (f : Cube N → ℝ) (x : Cube N) :
    pderiv j (fun y => vec y i * f y) x = vec x i * pderiv j f x := by
  unfold pderiv vec
  simp only [Function.update_of_ne hij]
  ring

end TensorPCAGlauberAux

theorem solution (N : ℕ) (f : Cube N → ℝ) :
    (∀ i : Fin N, avg (fun x => pderiv i f x) = avg (fun x => vec x i * f x)) ∧
      (∀ i j : Fin N,
        avg (fun x => pderiv i (pderiv j f) x) =
            (1 / 2) * avg (fun x => vec x i * pderiv j f x + pderiv i f x * vec x j) ∧
          avg (fun x => pderiv i (pderiv j f) x) =
            avg (fun x => (vec x i * vec x j - if i = j then 1 else 0) * f x)) := by
  open TensorPCAGlauberAux in
  refine ⟨fun i => stein i f, fun i j => ⟨?_, ?_⟩⟩
  · have h1 : avg (fun x => pderiv i (pderiv j f) x) = avg (fun x => vec x i * pderiv j f x) :=
      stein i (pderiv j f)
    have h2 : avg (fun x => pderiv i (pderiv j f) x) = avg (fun x => pderiv i f x * vec x j) := by
      have := stein j (pderiv i f)
      simp only [← pderiv_comm i j f] at this
      rw [this]
      congr 1
      funext x
      ring
    have h3 : avg (fun x => vec x i * pderiv j f x + pderiv i f x * vec x j) =
        avg (fun x => vec x i * pderiv j f x) + avg (fun x => pderiv i f x * vec x j) := by
      unfold avg
      rw [Finset.sum_add_distrib, mul_add]
    rw [h3, ← h1, ← h2]
    ring
  · rcases eq_or_ne i j with rfl | hij
    · have hs : ∀ x : Cube N, vec x i * vec x i = 1 := fun x => by
        unfold vec spin
        split_ifs <;> norm_num
      simp only [pderiv_self, hs, if_true, sub_self, zero_mul]
    · rw [stein i (pderiv j f)]
      have := stein j (fun y => vec y i * f y)
      simp only [pderiv_mul i j hij] at this
      rw [this]
      congr 1
      funext x
      rw [if_neg hij]
      ring
