-- Prove2me | solution 1 for inverse_hilbert_riesel_4204_kernel_certificate
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:06:07.191585+00:00
-- url     : https://prove2.me/submissions/34249bf7-04d9-491e-9c2e-b8e76d9f25e4

import Mathlib
import Theorems.hex_81.hex_bf.Thm_inverse_hilbert_riesel_binary_order_jump
import Theorems.hex_79.hex_f4.Thm_riesel_three_times_two_pow_sub_one_seed_eighteen
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

private theorem exact_order_jump (a n P : ℕ) (ord : 3*2^(a+2)=n)
    (shape : 2*n-1=P) (prime : P.Prime) :
    let D (m : ℕ) := (Finset.range m).lcm (fun i =>
      (i+i+1)*(m+i).choose (m-1-i)*(m+i).choose (m-1-i)*((i+i).choose i)^2)
    n^2*D n=(n-1)^2*D (n-1)*P := by
  have h:=inverse_hilbert_riesel_binary_order_jump a
  dsimp only at h ⊢
  rw [ord,shape,if_pos prime] at h
  exact h

theorem solution (s : ℕ) (hs : s=4204) :
    let P := 3*2^s-1
    let n := 3*2^(s-1)
    let D (m : ℕ) := (Finset.range m).lcm (fun i =>
      (i+i+1)*(m+i).choose (m-1-i)*(m+i).choose (m-1-i)*((i+i).choose i)^2)
    P.Prime ∧ ((fun x : ZMod P => x^2-2)^[s-2]) 18=0 ∧
      n^2*D n=(n-1)^2*D (n-1)*P := by
  let P:=3*2^s-1
  have rz : ((fun x : ZMod P => x^2-2)^[s-2]) 18=0 := by subst s;decide +kernel
  have hp : P.Prime := (riesel_three_times_two_pow_sub_one_seed_eighteen s (by omega) (by omega)).2 rz
  exact ⟨hp,rz,exact_order_jump (s-3) (3*2^(s-1)) P
    (by rw [show s-3+2=s-1 by omega])
    (by subst s;decide +kernel) hp⟩
