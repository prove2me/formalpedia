-- Prove2me | solution 1 for PPSLattice.fig_compiler_size_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:55:51.004071+00:00
-- url     : https://prove2.me/submissions/63793d41-fd17-46d5-b9a3-644adfd61076

import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow

set_option autoImplicit false

open QAlgorithms.Complexity

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace PPSLattice

private theorem bits_length_pos_pow_le (n : ℕ) (hn : n ≠ 0) :
    ∃ j : ℕ, n.bits.length = j+1 ∧ 2^j ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit b n hb ih =>
    by_cases h : n=0
    · subst n
      have he : b=true := hb rfl
      subst b
      exact ⟨0,by decide,by decide⟩
    · obtain ⟨j,hj,hpow⟩ := ih h
      refine ⟨j+1, ?_, ?_⟩
      · rw [Nat.bits_append_bit n b hb,List.length_cons,hj]
      · rw [pow_succ']
        calc
          _ ≤ 2*n := Nat.mul_le_mul_left _ hpow
          _ ≤ Nat.bit b n := by cases b <;> simp [Nat.bit]

private theorem encBin_length_le (n : ℕ) :
    (encBin n).length ≤ Nat.clog 2 n+1 := by
  by_cases hn : n=0
  · simp [hn,encBin]
  · obtain ⟨j,hj,hpow⟩ := bits_length_pos_pow_le n hn
    have hlog : j ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) hn).mpr hpow
    change n.bits.length ≤ _
    rw [hj]
    exact Nat.succ_le_succ (hlog.trans (Nat.log_le_clog _ _))

/-- The compiler input encoding fits in the fourth power of the claimed size base. -/
theorem figEncoding_length_le_pow (lam N n q : ℕ) :
    (BeyondDS.tup [encNat lam, encBin N, encNat n, encBin q]).length ≤
      (lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2)^4 := by
  let B := lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2
  change _ ≤ B^4
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hN := encBin_length_le N
  have hq := encBin_length_le q
  have hlin : (BeyondDS.tup [encNat lam, encBin N, encNat n, encBin q]).length ≤
      8*B := by
    simp only [BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append,
      List.length_replicate]
    dsimp [B]
    omega
  have hthree : 8 ≤ B^3 :=
    Nat.pow_le_pow_left hB 3
  exact hlin.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right B hthree)

end PPSLattice

set_option autoImplicit false

open PPSLattice QAlgorithms.Complexity

theorem solution (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) :
    FigCompilerValid K sC → ∃ c : ℕ, ∀ lam N n q : ℕ,
      sC lam N n q ≤ (lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2) ^ c := by
  intro hValid
  let code := fun a : ℕ × ℕ × ℕ × ℕ =>
    BeyondDS.tup [encNat a.1, encBin a.2.1, encNat a.2.2.1, encBin a.2.2.2]
  let out := fun a : ℕ × ℕ × ℕ × ℕ => encNat (sC a.1 a.2.1 a.2.2.1 a.2.2.2)
  let base := fun a : ℕ × ℕ × ℕ × ℕ =>
    a.1 + a.2.2.1 + a.2.2.1 * Nat.clog 2 a.2.2.2 + Nat.clog 2 a.2.1 +
      Nat.clog 2 a.2.2.2 + 2
  have hMachine : PolyTimeOn code out := hValid.2.1
  have hbase (a : ℕ × ℕ × ℕ × ℕ) : 2 ≤ base a := by dsimp [base]; omega
  have hcode (a : ℕ × ℕ × ℕ × ℕ) : (code a).length ≤ base a ^ 4 :=
    figEncoding_length_le_pow a.1 a.2.1 a.2.2.1 a.2.2.2
  obtain ⟨c, hc⟩ := hMachine.outputLength_le_pow_of_inputLength_le_pow base 4 hbase hcode
  refine ⟨c, ?_⟩
  intro lam N n q
  apply (Nat.le_succ (sC lam N n q)).trans
  simpa [out, encNat, base] using hc (lam, N, n, q)
