-- Prove2me | solution 1 for moore_bound_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:57.635041+00:00
-- url     : https://prove2.me/submissions/01e58c4c-7c12-4350-9ab9-a66b80bf9a47

import Mathlib

open SimpleGraph in
theorem solution : ¬ ∀ (k g : ℕ), 3 ≤ k → 3 ≤ g → ¬ 2 ∣ g →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_hD : DecidableRel G.Adj),
      (∀ v : Fin n, G.degree v = k) ∧
      G.girth = g ∧
      n ≤ 1 + k * ∑ i ∈ Finset.range ((g - 1) / 2), (k - 1) ^ i := by
  -- k = 4, g = 5 would be a Moore graph of degree 4, which cannot exist.
  intro h
  obtain ⟨n, G, hD, hdeg, hg, hn⟩ := h 4 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at hn
  have hne : n ≠ 0 := by
    rintro rfl
    simp [girth_eq_zero.mpr fun v => Fin.elim0 v] at hg
  have hT : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False := by
    intro a b c hab hbc hca
    have h := girth_le_length (G := G) (w := .cons hab (.cons hbc (.cons hca .nil)))
      (by have := hab.ne; have := hbc.ne; have := hca.ne; simp_all [Walk.isCycle_def]; aesop)
    simp at h; omega
  have hQ : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
      False := by
    intro a b c d hab hbc hcd hda hac hbd
    have h := girth_le_length (G := G) (w := .cons hab (.cons hbc (.cons hcd (.cons hda .nil))))
      (by
        have := hab.ne; have := hbc.ne; have := hcd.ne; have := hda.ne
        simp_all [Walk.isCycle_def]; aesop)
    simp at h; omega
  have hrow : ∀ w, ∑ v, G.adjMatrix ℕ w v = 4 := fun w => by
    simpa [Matrix.mulVec, dotProduct, hdeg] using
      adjMatrix_mulVec_const_apply (G := G) (α := ℕ) (a := 1) (v := w)
  -- Entrywise: (A² + A) u v ≤ 1 + 3·[u = v], by girth ≥ 5.
  have hle : ∀ u v : Fin n, (G.adjMatrix ℕ * G.adjMatrix ℕ) u v + G.adjMatrix ℕ u v ≤
      1 + if u = v then 3 else 0 := by
    intro u v
    obtain rfl | huv := eq_or_ne u v
    · simp [adjMatrix_mul_self_apply_self (α := ℕ), hdeg]
    have hS : (G.adjMatrix ℕ * G.adjMatrix ℕ) u v =
        (G.neighborFinset u ∩ G.neighborFinset v).card := by
      simp only [adjMatrix_mul_apply, adjMatrix_apply, Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [adj_comm]
    have h1 : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => by
        simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
        by_contra hab
        exact hQ u a v b ha.1 ha.2.symm hb.2 hb.1.symm huv hab
    by_cases hadj : G.Adj u v
    · have : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
        ext w
        simpa using fun h1 h2 => hT _ _ _ h1 h2.symm hadj.symm
      simp [hS, this, hadj, huv]
    · simpa [hS, hadj, huv] using h1
  have hsum : ∀ u, ∑ v, ((G.adjMatrix ℕ * G.adjMatrix ℕ) u v + G.adjMatrix ℕ u v) =
      4 * 4 + 4 := by
    intro u
    simp only [Finset.sum_add_distrib, hrow, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul]
  have hrhs : ∀ u : Fin n, ∑ v : Fin n, (1 + if u = v then 3 else 0) = n + 3 := by
    simp [Finset.sum_add_distrib]
  obtain rfl : n = 17 := by
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle ⟨0, by omega⟩ v
    rw [hsum, hrhs] at this
    omega
  -- Equality everywhere: A² + A = 3I + J (Moore graph identity).
  have hid : ∀ u v : Fin 17, (G.adjMatrix ℕ * G.adjMatrix ℕ) u v + G.adjMatrix ℕ u v =
      1 + if u = v then 3 else 0 := fun u v =>
    (Finset.sum_eq_sum_iff_of_le fun v (_ : v ∈ Finset.univ) => hle u v).mp
      (by rw [hsum, hrhs]) v (Finset.mem_univ v)
  -- Mod 13, M = 2A + I satisfies M² = 4J, M J = 9 J, so tr M¹³ ≠ tr M, against Frobenius.
  have key : (4 : ZMod 13) * 9 ^ 11 * 17 ≠ 17 ^ 13 := by decide
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  set J : Matrix (Fin 17) (Fin 17) (ZMod 13) := Matrix.of fun _ _ => 1 with hJdef
  have hA : G.adjMatrix (ZMod 13) * G.adjMatrix (ZMod 13) =
      (3 : ZMod 13) • (1 : Matrix (Fin 17) (Fin 17) (ZMod 13)) + J - G.adjMatrix (ZMod 13) := by
    have hmap : (G.adjMatrix ℕ).map (Nat.castRingHom (ZMod 13)) = G.adjMatrix (ZMod 13) := by
      ext u v; simp [adjMatrix_apply]
    rw [eq_sub_iff_add_eq, ← hmap, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _)]
    ext u v
    rw [Matrix.map_apply, Matrix.add_apply, hid u v]
    by_cases huv : u = v <;> simp [huv, hJdef]
    norm_num
  have hJ : G.adjMatrix (ZMod 13) * J = (4 : ZMod 13) • J := by
    ext u v
    simp [hJdef, hdeg]
  set M : Matrix (Fin 17) (Fin 17) (ZMod 13) := (2 : ZMod 13) • G.adjMatrix (ZMod 13) + 1
    with hM
  have hMJ : M * J = (9 : ZMod 13) • J := by
    rw [hM, add_mul, smul_mul_assoc, hJ, one_mul, smul_smul]
    module
  have hMM : M * M = (4 : ZMod 13) • J := by
    simp only [hM, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA]
    rw [← add_zero ((4 : ZMod 13) • J), ← zero_smul (ZMod 13) (1 : Matrix _ _ (ZMod 13)),
      show (0 : ZMod 13) = 13 from rfl]
    module
  have hpow : ∀ k : ℕ, M ^ (k + 2) = ((4 : ZMod 13) * 9 ^ k) • J := by
    intro k
    induction k with
    | zero => simp [pow_two, hMM]
    | succ k ih => rw [pow_succ' M, ih, mul_smul_comm, hMJ, smul_smul, pow_succ, mul_assoc]
  have h13 := ZMod.trace_pow_card (p := 13) M
  rw [show M ^ 13 = _ from hpow 11, Matrix.trace_smul, smul_eq_mul,
    show J.trace = 17 by simp [hJdef, Matrix.trace],
    show M.trace = 17 by simp [hM, Matrix.trace_add, trace_adjMatrix]] at h13
  exact key h13
