-- Prove2me | solution 1 for Ning2026AFK.thm4_i_ii
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:46:28.058905+00:00
-- url     : https://prove2.me/submissions/2af000cb-77a6-44a1-bb6b-ce8681845308

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs

open Ning2026AFK

theorem solution (k : ℕ) (h : ∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1) :
    AFKMulti k := by
  intro n m hn hm G
  classical
  -- The assumed Davenport value at rank `n`, and `m` reaches it.
  set Dval : ℕ := n * (k - 1) + 1 with hDval
  have hD : davenport k n = Dval := h n (by omega)
  have hmD : Dval ≤ m := by
    have hcomm : n * (k - 1) = (k - 1) * n := by ring
    omega
  -- The set defining the Davenport constant at rank `n` is nonempty,
  -- since its `sInf` is positive; hence the `sInf` belongs to it.
  have hD' : sInf {t : ℕ | ∀ s : Fin t → (Fin n → ZMod k), ¬ ZeroSumFree s} = Dval := hD
  have hpos : 0 < sInf {t : ℕ | ∀ s : Fin t → (Fin n → ZMod k), ¬ ZeroSumFree s} := by
    rw [hD']
    omega
  have hDmem : Dval ∈ {t : ℕ | ∀ s : Fin t → (Fin n → ZMod k), ¬ ZeroSumFree s} := by
    have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
    rwa [hD'] at hmem
  -- Incidence vectors of the edges, as elements of `(ZMod k)^n`.
  let sedge : Fin m → (Fin n → ZMod k) := fun e v => if v ∈ G.ends e then 1 else 0
  -- Restrict to the first `Dval` edges; some nonempty subset sums to zero.
  have hnot := hDmem (sedge ∘ Fin.castLE hmD)
  unfold ZeroSumFree at hnot
  push_neg at hnot
  obtain ⟨T0, hT0ne, hT0sum⟩ := hnot
  -- Transport that subset to a subset of all edges.
  set T : Finset (Fin m) := T0.map ⟨Fin.castLE hmD, Fin.castLE_injective hmD⟩ with hT
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT0ne
    exact ⟨Fin.castLE hmD x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hTsum : ∑ i ∈ T, sedge i = 0 := by
    rw [hT, Finset.sum_map]
    exact hT0sum
  refine ⟨T, hTne, fun v => ?_⟩
  -- The `v`-coordinate of the vanishing sum counts, modulo `k`, the edges at `v`.
  have hcoord : ((LMG.deg G T v : ℕ) : ZMod k) = 0 := by
    have h1 : (∑ i ∈ T, sedge i) v = 0 := by rw [hTsum]; rfl
    rw [Finset.sum_apply] at h1
    have h2 : (∑ i ∈ T, sedge i v)
        = ∑ i ∈ T, (if v ∈ G.ends i then (1 : ZMod k) else 0) := rfl
    rw [h2] at h1
    have h3 : (∑ i ∈ T, (if v ∈ G.ends i then (1 : ZMod k) else 0))
        = ((T.filter fun e => v ∈ G.ends e).card : ZMod k) := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h3] at h1
    exact h1
  exact (ZMod.natCast_eq_zero_iff _ k).mp hcoord
