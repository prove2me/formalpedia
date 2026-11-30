-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.totalBits_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:24:59.271097+00:00
-- url     : https://prove2.me/submissions/6fbefe75-980f-4091-9c6b-f0d2cb2e7a3d

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

open HypergraphUnreliability.FPRAS

namespace HypergraphUnreliability.FPRAS.D1P

lemma size_le_self' (a : ℕ) : Nat.size a ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

lemma natCode_len (a : ℕ) : (natCode a).length = 2 * Nat.size a + 1 := by
  simp [natCode, Nat.size_eq_bits_len]; omega

lemma listCode_len {α : Type} (f : α → List Bool) (l : List α) :
    (listCode f l).length = 2 * Nat.size l.length + 1 + (l.map (fun a => (f a).length)).sum := by
  simp [listCode, natCode_len, List.length_flatMap]

lemma enc_len (x : RawInstance) : x.encode.length =
    (2 * Nat.size x.n + 1 + ((List.range x.n).map (fun a => (natCode a).length)).sum) +
    (2 * Nat.size x.edges.length + 1 + (x.edges.map (fun e : RawEdge x.n =>
      (listCode (fun v : Fin x.n => natCode v.val) e.verts ++ fracCode e.fail).length)).sum) +
    (2 * Nat.size x.ε.num + 1 + (2 * Nat.size x.ε.den + 1)) +
    (2 * Nat.size x.δ.num + 1 + (2 * Nat.size x.δ.den + 1)) := by
  simp only [RawInstance.encode, List.length_append, listCode_len, fracCode, natCode_len,
    List.length_range]

lemma sum_map_le_of_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

lemma len_le_sum {α : Type} (l : List α) (g : α → ℕ) (h : ∀ a ∈ l, 1 ≤ g a) :
    l.length ≤ (l.map g).sum := by
  have := sum_map_le_of_le l (fun _ => 1) g h
  simpa using this

theorem bounds (x : RawInstance) :
    x.n ≤ x.encode.length ∧ Discrete.m x ≤ x.encode.length ∧ Discrete.β x ≤ x.encode.length ∧
      Nat.size x.δ.den ≤ x.encode.length := by
  rw [enc_len]
  have hn : x.n ≤ ((List.range x.n).map (fun a => (natCode a).length)).sum := by
    have := len_le_sum (List.range x.n) (fun a => (natCode a).length) (fun a _ => by rw [natCode_len]; omega)
    simpa using this
  have hβ : Discrete.β x ≤ (x.edges.map (fun e : RawEdge x.n =>
      (listCode (fun v : Fin x.n => natCode v.val) e.verts ++ fracCode e.fail).length)).sum := by
    unfold Discrete.β Discrete.denOf
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem (l := x.edges) (f := fun e : RawEdge x.n => Nat.size e.fail.den + 2)]
    apply sum_map_le_of_le
    intro e _
    simp only [List.length_append, listCode_len, fracCode, natCode_len]
    omega
  have hm : Discrete.m x ≤ (x.edges.map (fun e : RawEdge x.n =>
      (listCode (fun v : Fin x.n => natCode v.val) e.verts ++ fracCode e.fail).length)).sum := by
    unfold Discrete.m
    apply len_le_sum
    intro e _
    simp only [List.length_append, listCode_len, fracCode, natCode_len]
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma cε_le (x : RawInstance) (hx : x.Valid) : Discrete.cε x ≤ ⌈(((x.ε.val : ℚ) : ℝ))⁻¹⌉₊ := by
  unfold Discrete.cε
  have hnum : 0 < x.ε.num := hx.ε_pos
  have hden : 0 < x.ε.den := hx.ε_den
  set q := (x.ε.den + x.ε.num - 1) / x.ε.num with hq
  have hval : (((x.ε.val : ℚ) : ℝ))⁻¹ = (x.ε.den : ℝ) / x.ε.num := by
    simp [Frac.val]
  rw [hval]
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hmul : q * x.ε.num ≤ x.ε.den + x.ε.num - 1 := Nat.div_mul_le_self _ _
    have hlt : ((q - 1 : ℕ) : ℝ) < (x.ε.den : ℝ) / x.ε.num := by
      rw [lt_div_iff₀ (by exact_mod_cast hnum)]
      have : (q - 1) * x.ε.num < x.ε.den := by
        have : (q - 1) * x.ε.num = q * x.ε.num - x.ε.num := by
          rw [Nat.sub_mul, Nat.one_mul]
        omega
      exact_mod_cast this
    have := Nat.lt_ceil.mpr hlt
    omega

lemma arith (n m β c sd Q s : ℕ) (hs : 1 ≤ s) (hn : n ≤ s) (hm : m ≤ s) (hβ : β ≤ s) (hc : c ≤ s)
    (hsd : sd ≤ s) (hQ : Q ≤ 64 * (n * β + n) * m * c) :
    (2 * sd + 1) * (512 * n.choose 2 * c ^ 2 + 1) * (n * n * ((n * β + n) * (2 * m) * Q)) ≤
      2 ^ 21 * s ^ 14 := by
  have hch : n.choose 2 ≤ s * s := by
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ s * s := Nat.mul_le_mul hn (by omega)
  have hL : n * β + n ≤ 2 * (s * s) := by nlinarith
  have hQ' : Q ≤ 64 * (2 * (s * s)) * s * s := by
    calc Q ≤ 64 * (n * β + n) * m * c := hQ
      _ ≤ 64 * (2 * (s * s)) * s * s := by gcongr
  calc (2 * sd + 1) * (512 * n.choose 2 * c ^ 2 + 1) * (n * n * ((n * β + n) * (2 * m) * Q))
      ≤ (3 * s) * (513 * s ^ 4) * (s * s * ((2 * (s * s)) * (2 * s) * (64 * (2 * (s * s)) * s * s))) := by
        gcongr
        · omega
        · have : 512 * n.choose 2 * c ^ 2 ≤ 512 * (s * s) * s ^ 2 := by gcongr
          have h4 : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs
          nlinarith
    _ = 3 * 513 * 2 * 2 * 64 * 2 * s ^ 14 := by ring
    _ ≤ 2 ^ 21 * s ^ 14 := by gcongr; norm_num

theorem totalBits_le (x : RawInstance) (hx : x.Valid) :
    Discrete.totalBits x ≤ 2 ^ 21 * x.resourceSize ^ 14 := by
  obtain ⟨hn, hm, hβ, hsd⟩ := bounds x
  have hc := cε_le x hx
  have hE : x.encode.length ≤ x.resourceSize := by unfold RawInstance.resourceSize; omega
  have hC : ⌈(((x.ε.val : ℚ) : ℝ))⁻¹⌉₊ ≤ x.resourceSize := by unfold RawInstance.resourceSize; omega
  have hs : 1 ≤ x.resourceSize := by unfold RawInstance.resourceSize; omega
  unfold Discrete.totalBits Discrete.r Discrete.S Discrete.N Discrete.sampleBits Discrete.chainBits
    Discrete.events
  have hQ : Discrete.Q x ≤ 64 * (x.n * Discrete.β x + x.n) * Discrete.m x * Discrete.cε x := by
    unfold Discrete.Q Discrete.L; exact size_le_self' _
  have := arith x.n (Discrete.m x) (Discrete.β x) (Discrete.cε x) (Nat.size x.δ.den) (Discrete.Q x)
    x.resourceSize hs (by omega) (by omega) (by omega) (by omega) (by omega) hQ
  unfold Discrete.L
  exact this

end HypergraphUnreliability.FPRAS.D1P

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.D1P in
theorem solution :
    ∃ P : Polynomial ℕ, ∀ x : RawInstance, x.Valid → Discrete.totalBits x ≤ P.eval x.resourceSize := by
  refine ⟨Polynomial.C (2 ^ 21) * Polynomial.X ^ 14, fun x hx => ?_⟩
  simpa using totalBits_le x hx
