-- Prove2me | solution 1 for Cao2026.cor23
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:51:50.899886+00:00
-- url     : https://prove2.me/submissions/293c7e42-6d09-4473-a9f1-0a8f8d2c62d4

import Theorems.hex_4b.hex_94.Thm_Cao2026_lambda4_mem_rdiep
import Theorems.hex_20.hex_d3.Thm_Cao2026_lambda4_not_mem_sdiep

open Cao2026 Polynomial Matrix

private noncomputable def lin (s : Multiset ℝ) : ℝ[X] :=
  (s.map (fun x => X - C x)).prod

private noncomputable def base : Multiset ℝ :=
  {1, (Real.sqrt 209 - 3) / 20, 1 / 2, (-Real.sqrt 209 - 3) / 20}

private noncomputable def pairs (r : ℕ) : Multiset ℝ :=
  Multiset.replicate r 1 + Multiset.replicate r (-1)

private lemma base_poly : lin base = ∏ i, (X - C (Λ4 i)) := by
  change lin {Λ4 0, Λ4 1, Λ4 2, Λ4 3} = _
  simp [lin, Fin.prod_univ_succ]

private lemma reidx_ds {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ)
    {M : Matrix ι ι ℝ} (h : M ∈ doublyStochastic ℝ ι) :
    reindex e e M ∈ doublyStochastic ℝ κ := by
  rw [mem_doublyStochastic_iff_sum] at *
  exact ⟨fun _ _ => h.1 _ _, fun i => (e.symm.sum_comp (M (e.symm i))).trans (h.2.1 _),
    fun j => (e.symm.sum_comp (fun i => M i (e.symm j))).trans (h.2.2 _)⟩

private lemma extend (r : ℕ) : ∃ L ∈ RDIEP (4 + 2 * r),
    (∏ i, (X - C (L i))) = lin (base + pairs r) := by
  induction r with
  | zero =>
    exact ⟨Λ4, lambda4_mem_rdiep, by simpa [pairs] using base_poly.symm⟩
  | succ r ih =>
    obtain ⟨L, ⟨M, hM, hp⟩, he⟩ := ih
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let D := fromBlocks M 0 0 E
    have hE : E ∈ doublyStochastic ℝ (Fin 2) := by
      rw [mem_doublyStochastic_iff_sum]
      constructor
      · intro i j; fin_cases i <;> fin_cases j <;> simp [E]
      · constructor <;> intro i <;> fin_cases i <;> simp [E, Fin.sum_univ_two]
    have hd : D ∈ doublyStochastic ℝ _ := by
      rw [mem_doublyStochastic_iff_sum] at hM hE ⊢
      refine ⟨?_, ?_, ?_⟩
      · rintro (i|i) (j|j) <;> simp [D, hM.1, hE.1]
      · rintro (i|i) <;> simp [D, Fintype.sum_sum_type, hM.2.1, hE.2.1]
      · rintro (i|i) <;> simp [D, Fintype.sum_sum_type, hM.2.2, hE.2.2]
    have ep : E.charpoly = (X - C 1) * (X - C (-1)) := by
      rw [charpoly_fin_two]
      simp [E, Matrix.trace, Fin.sum_univ_two, det_fin_two]; ring
    rw [Nat.mul_succ, ← Nat.add_assoc]
    let e := (finSumFinEquiv : Fin (4 + 2*r) ⊕ Fin 2 ≃ Fin (4 + 2*r + 2))
    let g : Fin (4 + 2*r) ⊕ Fin 2 → ℝ := Sum.elim L ![1, -1]
    have gp : (∏ i, (X - C (g (e.symm i)))) =
        (∏ i, (X - C (L i))) * ((X - C 1) * (X - C (-1))) := by
      rw [e.symm.prod_comp (fun i => X - C (g i)), Fintype.prod_sum_type]
      simp [g, Fin.prod_univ_two]
    refine ⟨g ∘ e.symm, ⟨reindex e e D, reidx_ds e hd, ?_⟩, ?_⟩
    · rw [charpoly_reindex, show D = fromBlocks M 0 0 E from rfl, charpoly_fromBlocks_zero₁₂, hp, ep]
      exact gp.symm
    · simp only [Function.comp_apply, gp, he, lin, pairs, Multiset.replicate_succ,
        Multiset.map_add, Multiset.map_cons, Multiset.prod_add, Multiset.prod_cons]
      ring

private lemma root_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ℝ) : x ∈ M.charpoly.roots ↔
    ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = x • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, ← M.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

private lemma only_pairs (s : Multiset ℝ) (h : ∀ x ∈ s, x = 1 ∨ x = -1)
    (hs : s.sum = 0) : ∃ k, s = pairs k := by
  have dec : ∃ a b, s = Multiset.replicate a (1 : ℝ) + Multiset.replicate b (-1) := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | @cons x s ih =>
      obtain ⟨a, b, rfl⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
      rcases h x (by simp) with rfl | rfl
      · exact ⟨a+1, b, by simp [Multiset.replicate_succ]⟩
      · exact ⟨a, b+1, by simp [Multiset.replicate_succ]⟩
  obtain ⟨a, b, rfl⟩ := dec
  simp [Multiset.sum_replicate] at hs
  have hab : a = b := by exact_mod_cast (show (a : ℝ) = b by linarith)
  exact ⟨a, by rw [hab]; rfl⟩

private lemma no_opposites {x : ℝ} {r : ℕ} (hx : x ∈ base + pairs r)
    (hy : -x ∈ base + pairs r) : x = 1 ∨ x = -1 := by
  have h1 : 13 < Real.sqrt 209 := by
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 209 < 17 := by
    exact Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have values (y : ℝ) (h : y ∈ base + pairs r) :
      y = 1 ∨ y = -1 ∨ y = (Real.sqrt 209 - 3) / 20 ∨ y = 1/2 ∨
      y = (-Real.sqrt 209 - 3) / 20 := by
    simp [base, pairs, Multiset.mem_replicate] at h ⊢
    tauto
  rcases values x hx with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  all_goals rcases values _ hy with k | k | k | k | k <;> exfalso <;> linarith

private lemma extremal {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hd : M ∈ doublyStochastic ℝ ι) {v : ι → ℝ} (hv : M *ᵥ v = (-1 : ℝ) • v)
    {i : ι} (hi : ∀ j, |v j| ≤ |v i|) {j : ι} (hj : M i j ≠ 0) : v j = -v i := by
  have h := congrFun hv i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_one_mul] at h
  have hzero : ∑ k, M i k * (v k + v i) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_row_of_mem_doublyStochastic hd, h, one_mul, neg_add_cancel]
  suffices M i j * (v j + v i) = 0 from eq_neg_of_add_eq_zero_left (mul_eq_zero.mp this |>.resolve_left hj)
  rcases le_total 0 (v i) with hpos | hneg
  · apply (Finset.sum_eq_zero_iff_of_nonneg _).mp hzero j (Finset.mem_univ _)
    intro k _
    apply mul_nonneg (nonneg_of_mem_doublyStochastic hd)
    have := hi k
    rw [abs_of_nonneg hpos] at this
    linarith [neg_le_abs (v k)]
  · apply (Finset.sum_eq_zero_iff_of_nonpos _).mp hzero j (Finset.mem_univ _)
    intro k _
    apply mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mem_doublyStochastic hd)
    have := hi k
    rw [abs_of_nonpos hneg] at this
    linarith [le_abs_self (v k)]

private lemma strip (r : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hd : M ∈ doublyStochastic ℝ ι) (hs : M.IsSymm)
    (hr : M.charpoly.roots = base + pairs r) : False := by
  classical
  induction r using Nat.strong_induction_on generalizing ι with
  | h r ih =>
    have split := (isHermitian_iff_isSymm.mpr hs).splits_charpoly
    by_cases hr0 : r = 0
    · subst r
      simp [pairs] at hr
      have hc := split.natDegree_eq_card_roots
      simp [hr, base] at hc
      let e : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hc
      refine lambda4_not_mem_sdiep ⟨reindex e e M, reidx_ds e hd, hs.submatrix e.symm, ?_⟩
      rw [charpoly_reindex, split.eq_prod_roots_of_monic M.charpoly_monic, hr]
      exact base_poly
    have hm : (-1 : ℝ) ∈ M.charpoly.roots := by simp [hr, pairs, Multiset.mem_replicate, hr0]
    obtain ⟨v, hv, he⟩ := (root_iff M _).mp hm
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun a => |v a|) ⟨j, by simp⟩
    have hpos : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (by simp))
    let p (a : ι) := |v a| = |v i|
    let A : Matrix (Subtype p) (Subtype p) ℝ := M.submatrix Subtype.val Subtype.val
    let B : Matrix {a // ¬p a} {a // ¬p a} ℝ := M.submatrix Subtype.val Subtype.val
    have edge (a b : ι) (ha : p a) (hab : M a b ≠ 0) : v b = -v a :=
      extremal hd he (fun k => (hi k (by simp)).trans_eq (show |v a| = |v i| from ha).symm) hab
    have hz (a : Subtype p) (b : {a // ¬p a}) : M a b = 0 := by
      by_contra h
      apply b.property
      exact (congrArg abs (edge a b a.property h)).trans ((abs_neg _).trans a.property)
    have decomp : M.charpoly.roots = A.charpoly.roots + B.charpoly.roots := by
      have eq : reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm M = fromBlocks A 0 0 B := by
        ext a b
        rcases a with a|a <;> rcases b with b|b
        · rfl
        · exact hz a b
        · exact (hs.apply b a).trans (hz b a)
        · rfl
      rw [← charpoly_reindex (Equiv.sumCompl p).symm M, eq, charpoly_fromBlocks_zero₁₂,
        roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]
    have vn (a : Subtype p) : v a ≠ 0 := abs_pos.mp (a.property.symm ▸ hpos : 0 < |v a|)
    have opp (x : ℝ) (hx : x ∈ A.charpoly.roots) : -x ∈ A.charpoly.roots := by
      obtain ⟨w, hw, hwx⟩ := (root_iff A x).mp hx
      refine (root_iff A _).mpr ⟨fun a => v a * w a, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hw
        exact Function.ne_iff.mpr ⟨a, mul_ne_zero (vn a) ha⟩
      · funext a
        have ew := congrFun hwx a
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ew ⊢
        calc
          _ = (-v a) * ∑ b, A a b * w b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : A a b = 0
            · simp [h]
            · rw [edge a b a.property h]; ring
          _ = _ := by rw [ew]; ring
    have inc (x : ℝ) (hx : x ∈ A.charpoly.roots) : x ∈ base + pairs r := by
      rw [← hr, decomp]; exact Multiset.mem_add.mpr (.inl hx)
    have sp := (isHermitian_iff_isSymm.mpr (hs.submatrix (Subtype.val : Subtype p → ι))).splits_charpoly
    have az : A.charpoly.roots.sum = 0 := by
      rw [← trace_eq_sum_roots_charpoly_of_splits sp]
      refine Finset.sum_eq_zero fun a _ => ?_
      change A a a = 0
      by_contra h
      exact vn a (by linarith [edge a a a.property h])
    obtain ⟨k, hk⟩ := only_pairs _ (fun x hx => no_opposites (inc x hx) (inc _ (opp x hx))) az
    have kp : 0 < k := by
      have hcard : Fintype.card (Subtype p) = A.charpoly.roots.card := by
        simpa only [charpoly_natDegree_eq_dim] using sp.natDegree_eq_card_roots
      have hp : Nonempty (Subtype p) := ⟨⟨i, rfl⟩⟩
      rw [hk, pairs, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hcard
      have := Fintype.card_pos (α := Subtype p)
      omega
    rw [hr, hk] at decomp
    have kr : k ≤ r := by
      have hn : (-1 : ℝ) ∉ base := by
        have h1 : Real.sqrt 209 < 17 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        have h2 := Real.sqrt_nonneg 209
        norm_num [base]; constructor <;> linarith
      have h := congrArg (Multiset.count (-1 : ℝ)) decomp
      norm_num [pairs, Multiset.count_replicate, Multiset.count_eq_zero.mpr hn] at h
      omega
    have hb : B.charpoly.roots = base + pairs (r-k) := by
      have hp : pairs r = pairs k + pairs (r-k) := by
        unfold pairs
        conv_lhs => rw [← Nat.add_sub_of_le kr, Multiset.replicate_add, Multiset.replicate_add]
        ac_rfl
      apply add_left_cancel (a := pairs k)
      rw [← decomp, hp]; ac_rfl
    have bd : B ∈ doublyStochastic ℝ _ := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun _ _ => nonneg_of_mem_doublyStochastic hd, ?_, ?_⟩
      · intro b
        have h := Fintype.sum_subtype_add_sum_subtype p (M b)
        have hz' : (∑ a : Subtype p, M b a) = 0 :=
          Finset.sum_eq_zero (fun a _ => (hs.apply a b).trans (hz a b))
        rw [sum_row_of_mem_doublyStochastic hd, hz', zero_add] at h
        exact h
      · intro b
        have h := Fintype.sum_subtype_add_sum_subtype p (fun a => M a b)
        rw [sum_col_of_mem_doublyStochastic hd, Finset.sum_eq_zero (fun a _ => hz a b), zero_add] at h
        exact h
    exact ih (r-k) (by omega) B bd (hs.submatrix _) hb

theorem solution (r : ℕ) : ∃ Λ : Fin (4 + 2 * r) → ℝ, Λ ∈ RDIEP (4 + 2 * r) ∧ Λ ∉ SDIEP (4 + 2 * r) := by
  obtain ⟨L, hl, hp⟩ := extend r
  refine ⟨L, hl, ?_⟩
  rintro ⟨M, hd, hs, hm⟩
  exact strip r M hd hs (by rw [hm, hp]; exact roots_multiset_prod_X_sub_C _)
