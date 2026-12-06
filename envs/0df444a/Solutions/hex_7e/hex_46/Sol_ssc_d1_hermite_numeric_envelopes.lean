-- Prove2me | solution 1 for ssc_d1_hermite_numeric_envelopes
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:06.691873+00:00
-- url     : https://prove2.me/submissions/cee6b952-c14d-48cb-8f6b-284fe564edd5

import Definitions.hex_0f.hex_bd.Def_SscFractionSize
namespace NumericEnvelopeProof
private theorem absNumerator (q : ℚ) : (q.num.natAbs:ℚ)=|q| * (q.den:ℚ) := by
  have nz : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have eq : q*(q.den:ℚ)=q.num := (eq_div_iff nz).mp q.num_div_den.symm
  rw [Nat.cast_natAbs,Int.cast_abs,←eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den)]

private theorem envelopes (a L m : ℕ) :
    let N := 2^(a+1)
    (N.factorial^L)^m ≤ 2^((a+1)*N*L*m) ∧
      (2+(N+1)^L)^m ≤ 2^((2+(a+2)*L)*m) := by
  let N := 2^(a+1)
  have unit : 1≤N := Nat.one_le_two_pow
  have base : N+1≤2^(a+2) := by
    change N+1≤2^((a+1)+1)
    rw [pow_succ (2:ℕ) (a+1)]
    change N+1≤N*2
    omega
  have weight : (N+1)^L ≤ 2^((a+2)*L) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left base L
  have pos : 1≤(N+1)^L := Nat.one_le_pow L (N+1) (by omega)
  have large : 2+(N+1)^L≤2^(2+(a+2)*L) := by
    rw [pow_add]
    norm_num
    omega
  refine ⟨?_,?_⟩
  · have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.factorial_le_pow N) L) m
    simpa only [N,←pow_mul] using h
  · simpa only [←pow_mul] using Nat.pow_le_pow_left large m

end NumericEnvelopeProof

theorem solution (a L m : ℕ) :
    let N := 2^(a+1)
    (N.factorial^L)^m ≤ 2^((a+1)*N*L*m) ∧
    (2+(N+1)^L)^m ≤ 2^((2+(a+2)*L)*m) ∧
    ∀ q : ℚ, (q.num.natAbs:ℚ)=|q| * (q.den:ℚ) := by
  have envelopes := NumericEnvelopeProof.envelopes a L m
  exact ⟨envelopes.1,envelopes.2,NumericEnvelopeProof.absNumerator⟩
