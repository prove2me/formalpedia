-- Prove2me | solution 1 for MegiddoLP.LL.lp_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:46.345473+00:00
-- url     : https://prove2.me/submissions/6456c822-201c-4d84-8201-6e6dc264fdb7

import Theorems.hex_d9.hex_06.Thm_MegiddoLP_LL_mm_spec
import Definitions.hex_d3.hex_bc.Def_Polyhedron
import Definitions.hex_f7.hex_cd.Def_SmaleNinth_BSSMachine

open Matrix LinearOptimization SmaleNinth

namespace MegiddoLP.LL.Top

lemma encode_zero {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    encodeLP A b 0 = (n : ℝ) := by
  simp [encodeLP]

lemma encode_A {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (i j : ℕ)
    (hi : i < n) (hj : j < d) :
    encodeLP A b (2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hlt : i * d + j < n * d := by
    calc i * d + j < i * d + d := by omega
      _ = (i + 1) * d := by ring
      _ ≤ n * d := Nat.mul_le_mul_right _ hi
  have hk : ((2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) - 2).toNat = i * d + j := by
    have : (2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) - 2 = ((i * d + j : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : (2 : ℤ) ≤ 2 + (i : ℤ) * (d : ℤ) + (j : ℤ) := by
    have : (0 : ℤ) ≤ (i : ℤ) * (d : ℤ) := by positivity
    omega
  have h3 : 2 + (i : ℤ) * (d : ℤ) + (j : ℤ) < 2 + (n : ℤ) * d := by
    have : ((i * d + j : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this; linarith
  unfold encodeLP
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h2, h3⟩, hk]
  unfold matrixEntryRM
  have hd : 0 < d := by omega
  rw [dif_pos ⟨hlt, hd⟩]
  congr 1
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj]; simp
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma encode_b {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    encodeLP A b (2 + (n : ℤ) * (d : ℤ) + (i : ℤ)) = b ⟨i, hi⟩ := by
  have h0 : (0 : ℤ) ≤ (n : ℤ) * d := by positivity
  unfold encodeLP
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_pos ⟨by omega, by omega⟩]
  congr 1
  ext; simp

/-- The rows produced by `loadLP` from `encodeLP A b`. -/
lemma lpRows_encode {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    ∀ r ∈ lpRows (encodeLP A b) n d, ∃ i : Fin n, ∀ y : ℕ → ℝ,
      gval d r y = b i - ∑ j : Fin d, A i j * y j := by
  intro r hr
  unfold lpRows at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' : i < n := List.mem_range.mp hi
  refine ⟨⟨i, hi'⟩, fun y => ?_⟩
  unfold gval dotN mkRow
  have hget : ∀ j, j < d + 1 →
      ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + (i : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + (i : ℤ))).getD j 0 =
      if j < d then encodeLP A b (2 + (i : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + (i : ℤ)) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have hsum : ∑ x ∈ Finset.range d, ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + (i : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + (i : ℤ))).getD x 0 * y x =
      ∑ j : Fin d, A ⟨i, hi'⟩ j * y j := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hget j (by omega), if_pos j.2, encode_A A b i j hi' j.2]
  have hlast : ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + (i : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + (i : ℤ))).getD d 0 = b ⟨i, hi'⟩ := by
    rw [hget d (by omega), if_neg (lt_irrefl d), encode_b A b i hi']
  rw [hsum, hlast]

lemma lpRows_cover {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    ∀ i : Fin n, ∃ r ∈ lpRows (encodeLP A b) n d, ∀ y : ℕ → ℝ,
      gval d r y = b i - ∑ j : Fin d, A i j * y j := by
  intro i
  refine ⟨_, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, fun y => ?_⟩
  unfold gval dotN mkRow
  have hget : ∀ j, j < d + 1 →
      ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + ((i : ℕ) : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + ((i : ℕ) : ℤ))).getD j 0 =
      if j < d then encodeLP A b (2 + ((i : ℕ) : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + ((i : ℕ) : ℤ)) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have hsum : ∑ x ∈ Finset.range d, ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + ((i : ℕ) : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + ((i : ℕ) : ℤ))).getD x 0 * y x =
      ∑ j : Fin d, A i j * y j := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hget j (by omega), if_pos j.2, encode_A A b i j i.2 j.2]
  have hlast : ((List.range (d + 1)).map fun (j : ℕ) =>
        if j < d then encodeLP A b (2 + ((i : ℕ) : ℤ) * (d : ℤ) + (j : ℤ))
        else encodeLP A b (2 + (n : ℤ) * (d : ℤ) + ((i : ℕ) : ℤ))).getD d 0 = b i := by
    rw [hget d (by omega), if_neg (lt_irrefl d), encode_b A b i i.2]
  rw [hsum, hlast]

lemma lpRows_length (inp : ℤ → ℝ) (n d : ℕ) : (lpRows inp n d).length = n := by
  simp [lpRows]

/-- Feasibility in terms of the rows. -/
lemma feasible_iff {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    (polyhedron A b).Nonempty ↔
      ∃ y : ℕ → ℝ, ∀ r ∈ lpRows (encodeLP A b) n d, gval d r y ≤ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => if h : j < d then x ⟨j, h⟩ else 0, fun r hr => ?_⟩
    obtain ⟨i, hi⟩ := lpRows_encode A b r hr
    rw [hi]
    have := hx i
    simp only [mulVec, dotProduct] at this
    have hs : ∑ j : Fin d, A i j * (if h : (j : ℕ) < d then x ⟨j, h⟩ else 0) =
        ∑ j : Fin d, A i j * x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    rw [hs]; linarith
  · rintro ⟨y, hy⟩
    refine ⟨fun j => y j, fun i => ?_⟩
    obtain ⟨r, hr, hg⟩ := lpRows_cover A b i
    have := hy r hr
    rw [hg] at this
    show b i ≤ ∑ j, A i j * y j
    linarith

noncomputable def mmG : ℕ → ℕ → OS := Classical.choose mm_spec

noncomputable def topProg (d : ℕ) : OS :=
  .seq (.loadLP 2 d)
    (.seq (mmG d 2)
      (.ite (.v 2) (.set 0 (.c 1)) (.ite (.v 3) (.set 0 (.c 1)) (.set 0 (.c (-1))))))

theorem lp_program' (d : ℕ) : ∃ (W V : ℕ) (P : OS), 0 < W ∧ P.wf W V ∧ ∃ C : ℕ,
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ), ∃ (E' : Env) (c : ℕ),
      LExec (encodeLP A b) P Env.init E' c ∧ c ≤ C * (n + 1) ∧
        (0 < E'.sc 0 ↔ (polyhedron A b).Nonempty) := by
  obtain ⟨sz, w, C, hOK⟩ := Classical.choose_spec mm_spec
  refine ⟨max (w d) (d + 1) + 1, 2 + sz d + 1, topProg d, by omega, ?_, C d + 4, ?_⟩
  · refine ⟨⟨by omega, by omega⟩, hOK.wf d 2 _ _ (by omega) (by omega), ?_⟩
    exact ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
  · intro n A b
    set inp := encodeLP A b
    have h0 : inp 0 = (n : ℝ) := encode_zero A b
    set E1 : Env := ⟨Env.init.sc, Function.update Env.init.ls 2 (Env.init.ls 2 ++ lpRows inp n d)⟩
    have hL1 : LExec inp (.loadLP 2 d) Env.init E1 (n + 1) := LExec.loadLP n h0
    have hrows : E1.ls 2 = lpRows inp n d := by simp [E1, Env.init]
    obtain ⟨E2, c2, hL2, hc2, hspec⟩ := hOK.spec d 2 inp E1
    rw [hrows, lpRows_length] at hc2
    rw [hrows] at hspec
    have hfeas := feasible_iff A b
    -- the final test
    by_cases hfin : E2.sc 2 ≤ 0
    · refine ⟨⟨Function.update E2.sc 0 ((Ex.c 1).evalO E2.sc), E2.ls⟩, (n + 1) + (c2 + (1 + 1)),
        LExec.seq hL1 (LExec.seq hL2 (LExec.iteT (by simpa [Ex.evalO, Ex.eval] using hfin)
          LExec.set)), by nlinarith, ?_⟩
      simp only [Function.update_self, Ex.evalO, Ex.eval, zero_lt_one, true_iff]
      rw [hfeas]
      rcases hspec with ⟨_, hunb⟩ | ⟨hpos, _, _⟩
      · obtain ⟨y, hy⟩ := hunb 0
        exact ⟨y, fun r hr => le_of_lt (hy r hr)⟩
      · exact absurd hfin (not_le.mpr hpos)
    · rcases hspec with ⟨hneg, _⟩ | ⟨_, hxle, hmin⟩
      · exact absurd hneg hfin
      by_cases hval : E2.sc 3 ≤ 0
      · refine ⟨⟨Function.update E2.sc 0 ((Ex.c 1).evalO E2.sc), E2.ls⟩, (n + 1) + (c2 + ((1 + 1) + 1)),
          LExec.seq hL1 (LExec.seq hL2 (LExec.iteF (by simpa [Ex.evalO, Ex.eval] using hfin)
            (LExec.iteT (by simpa [Ex.evalO, Ex.eval] using hval) LExec.set))), by nlinarith, ?_⟩
        simp only [Function.update_self, Ex.evalO, Ex.eval, zero_lt_one, true_iff]
        rw [hfeas]
        exact ⟨_, fun r hr => le_trans (hxle r hr) hval⟩
      · refine ⟨⟨Function.update E2.sc 0 ((Ex.c (-1)).evalO E2.sc), E2.ls⟩,
          (n + 1) + (c2 + ((1 + 1) + 1)),
          LExec.seq hL1 (LExec.seq hL2 (LExec.iteF (by simpa [Ex.evalO, Ex.eval] using hfin)
            (LExec.iteF (by simpa [Ex.evalO, Ex.eval] using hval) LExec.set))), by nlinarith, ?_⟩
        simp only [Function.update_self, Ex.evalO, Ex.eval]
        constructor
        · intro h; norm_num at h
        · intro hne
          rw [hfeas] at hne
          obtain ⟨y, hy⟩ := hne
          obtain ⟨r, hr, hle⟩ := hmin y
          have := hy r hr
          exact absurd (le_trans hle this) hval

end MegiddoLP.LL.Top

open MegiddoLP.LL in
theorem solution (d : ℕ) : ∃ (W V : ℕ) (P : OS), 0 < W ∧ P.wf W V ∧ ∃ C : ℕ,
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ), ∃ (E' : Env) (c : ℕ),
      LExec (encodeLP A b) P Env.init E' c ∧ c ≤ C * (n + 1) ∧
        (0 < E'.sc 0 ↔ (polyhedron A b).Nonempty) :=
  MegiddoLP.LL.Top.lp_program' d
