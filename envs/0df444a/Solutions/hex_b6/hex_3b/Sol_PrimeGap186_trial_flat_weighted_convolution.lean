-- Prove2me | solution 1 for PrimeGap186.trial_flat_weighted_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:33:11.858481+00:00
-- url     : https://prove2.me/submissions/f2cd00cb-343b-430e-98fa-ec26e3787656

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_6a.hex_9f.Thm_PrimeGap186_trial_flat_radix_schedule
import Theorems.hex_a5.hex_91.Thm_PrimeGap186_trial_radix_two_weighted_convolution
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2400000 in
theorem solution {R : Type} [CommRing R] (n N m r : ℕ) (x y u : R)
    (hx : x^(2^n : ℕ) = -1) (hy : x*y = 1)
    (hu : u * ((2*2^n : ℕ):R) = 1) (hN : 2*N ≤ 2*2^n) (hr : r < N)
    (w : Fin m → R) (a b : Fin m → ℕ → R)
    (tw itw : ℕ → R) (ht : ∀ i < 2^(n+1), tw i = x^i)
    (hit : ∀ i < 2^(n+1), itw i = y^i) :
    let H := 2^(n+1)
    let stage := fun (d : ℕ) (op : ℕ → R → R → R × R) (a : ℕ → R) =>
      (List.range (H/2)).foldl (fun (z : ℕ → R) (k : ℕ) =>
        let p := 2*d*(k/d)+k%d
        let v := op (k%d) (z p) (z (p+d))
        fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
    let down : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => recu (stage (2^n)
          (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
    let up : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => stage (2^n)
          (fun j l r => (l+r*itw (j*(H/(2*2^n))),l-r*itw (j*(H/(2*2^n))))) (recu a))
    let pad := fun v : ℕ → R => fun j => if j < N then v j else 0
    let spec := fun i => ∑ e, w e * (down (n+1) (pad (a e)) i * down (n+1) (pad (b e)) i)
    u * up (n+1) spec r = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro H stage down up pad spec
  let fw : ℕ → R → (ℕ → R) → ℕ → R :=
    Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
      (fun n recu x a i => if i < 2^n then
        recu (x^2) (fun j => a j + a (2^n+j)) i else
        recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
  let bw : ℕ → R → (ℕ → R) → ℕ → R :=
    Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
      (fun n recu x a i =>
        let j := if i < 2^n then i else i-2^n
        let l := recu (x^2) a j
        let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
        if i < 2^n then l+r else l-r)
  have bc (k : ℕ) (z : R) (v t : ℕ → R) (h : ∀ i < 2^k, v i = t i) (j : ℕ) :
      bw k z v j = bw k z t j := by
    induction k generalizing z v t j with
    | zero => exact h 0 (by decide)
    | succ k ih =>
      rw [pow_succ] at h
      have l := ih (z^2) v t (fun i hi => h i (by omega))
      have q := ih (z^2) (fun i => v (2^k+i)) (fun i => t (2^k+i))
        (fun i hi => h _ (by omega))
      let i := if j < 2^k then j else j-2^k
      let join := fun c d : R => if j < 2^k then c+d*z^i else c-d*z^i
      exact congrArg₂ join (l i) (q i)
  let t := fun i => ∑ e, w e * (fw (n+1) x (pad (a e)) i * fw (n+1) x (pad (b e)) i)
  have he (i : ℕ) (hi : i < H) : spec i = t i := by
    have hu (v : ℕ → R) : down (n+1) v i = fw (n+1) x v i :=
      (trial_flat_radix_schedule (n+1) x tw ht v i hi).1
    apply Finset.sum_congr rfl
    intro e _
    rw [hu,hu]
  have hr' : r < H := by unfold H; rw [pow_succ]; omega
  have hb : up (n+1) spec r = bw (n+1) y spec r :=
    (trial_flat_radix_schedule (n+1) y itw hit spec r hr').2
  rw [hb,bc (n+1) y spec t he r]
  exact trial_radix_two_weighted_convolution n N m r x y u hx hy hu hN hr w a b
