-- Prove2me | solution 1 for PrimeGap186.trial_radix_two_weighted_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:19:00.920529+00:00
-- url     : https://prove2.me/submissions/1a8c703e-6d95-44ec-a5bc-01b0b12ae77f

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_6a.hex_c2.Thm_PrimeGap186_trial_radix_two_butterflies
import Theorems.hex_21.hex_70.Thm_PrimeGap186_trial_dyadic_convolution
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2400000 in
theorem solution {R : Type} [CommRing R] (n N m r : ℕ) (x y u : R)
    (hx : x^(2^n : ℕ) = -1) (hy : x*y = 1)
    (hu : u * ((2*2^n : ℕ):R) = 1) (hN : 2*N ≤ 2*2^n) (hr : r < N)
    (w : Fin m → R) (a b : Fin m → ℕ → R) :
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
    let pad := fun v : ℕ → R => fun j => if j < N then v j else 0
    let spec := fun i => ∑ e, w e * (fw (n+1) x (pad (a e)) i * fw (n+1) x (pad (b e)) i)
    u * bw (n+1) y spec r = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro fw bw pad spec
  let slot : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun n recu k => if k%2 = 0 then recu (k/2) else 2^n + recu (k/2))
  have hn : N ≤ 2^(n+1) := by rw [pow_succ'];omega
  have hyy : y^(2^n : ℕ) = -1 := by
    have h := congrArg (fun z : R => z^(2^n : ℕ)) hy
    rw [mul_pow,hx,one_pow,neg_one_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  have rev (k : ℕ) : (y^k)^r = (x^k)^(2*2^n-r) := by
    have h1 : (x^k)^r * (y^k)^r = 1 := by rw [← mul_pow,← mul_pow,hy,one_pow,one_pow]
    have h2 : (x^k)^r * (x^k)^(2*2^n-r) = 1 := by
      rw [← pow_add,Nat.add_sub_of_le (by omega : r ≤ 2*2^n),← pow_mul,
        Nat.mul_comm k,pow_mul,Nat.mul_comm 2 (2^n),pow_mul x,hx,neg_one_sq,one_pow]
    calc
      _ = ((x^k)^r * (x^k)^(2*2^n-r)) * (y^k)^r := by rw [h2,one_mul]
      _ = _ := by rw [mul_right_comm,h1,one_mul]
  let F := fun (v : ℕ → R) (i : ℕ) => ∑ j ∈ Finset.range N, v j * (x^i)^j
  have forward (v : ℕ → R) (k : ℕ) (hk : k < 2^(n+1)) :
      fw (n+1) x (pad v) (slot (n+1) k) = F v k := by
    have h : fw (n+1) x (pad v) (slot (n+1) k) =
        ∑ j ∈ Finset.range (2^(n+1)), pad v j * (x^k)^j :=
      (trial_radix_two_butterflies (n+1) x (Or.inr hx) (pad v) k hk).2.1
    rw [h]
    unfold pad F
    simp only [ite_mul,zero_mul,← Finset.sum_filter]
    have e : (Finset.range (2^(n+1))).filter (fun j => j < N) = Finset.range N := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [e]
  have inv : bw (n+1) y spec r =
      ∑ k ∈ Finset.range (2^(n+1)), spec (slot (n+1) k) * (y^k)^r :=
    (trial_radix_two_butterflies (n+1) y (Or.inr hyy) spec r (hr.trans_le hn)).2.2
  rw [inv]
  have conv (e : Fin m) : u * (∑ i ∈ Finset.range (2*2^n),
      (x^i)^(2*2^n-r) * (F (a e) i * F (b e) i)) =
      ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) :=
    trial_dyadic_convolution n N r x u hx hu hN hr (a e) (b e)
  conv_rhs => simp only [← conv,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (2*2^n))]
  rw [Finset.mul_sum]
  have H : (2:ℕ)^(n+1) = 2*2^n := pow_succ' _ _
  apply Finset.sum_congr (congrArg Finset.range H)
  intro k hk
  unfold spec
  rw [Finset.sum_mul,Finset.mul_sum,rev]
  apply Finset.sum_congr rfl
  intro e _
  have hk2 : k < 2^(n+1) := by rw [H];exact Finset.mem_range.mp hk
  rw [forward _ k hk2,forward _ k hk2]
  ring
