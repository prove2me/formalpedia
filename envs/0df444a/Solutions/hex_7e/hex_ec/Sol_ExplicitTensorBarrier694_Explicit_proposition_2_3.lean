-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:36.738819+00:00
-- url     : https://prove2.me/submissions/c08a5613-5dc4-40ba-937b-b84610044578

import Mathlib
import Definitions.hex_b3.hex_3a.Def_ExplicitTensorBarrier694_Explicit_Koszul
import Theorems.hex_ce.hex_67.Thm_ExplicitTensorBarrier694_Explicit_Found_ordinaryRank_le_iff
import Theorems.hex_a8.hex_dc.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_le_iff

open ExplicitTensorBarrier694.Explicit

namespace P23Aux

open scoped BigOperators
open Matrix

/-- sign of wedging `e_l` in front of `e_I`. -/
def sgn {a : ℕ} (l : Fin a) (I : Finset (Fin a)) : ℂ :=
  (-1 : ℂ) ^ (I.filter (fun i => i < l)).card

/-- The matrix of `ω ↦ x ∧ ω` from `Λ^k` to `Λ^{k+1}` in increasing bases. -/
noncomputable def wedgeMat (a k : ℕ) (x : Fin a → ℂ) :
    Matrix (WedgeIndex a (k + 1)) (WedgeIndex a k) ℂ := by
  classical
  exact fun J I => ∑ l : Fin a,
    if l ∉ I.val ∧ insert l I.val = J.val then sgn l I.val * x l else 0

lemma sgn_insert {a : ℕ} (l l' : Fin a) (I : Finset (Fin a)) (hl : l ∉ I) :
    sgn l' (insert l I) = (if l < l' then -1 else 1) * sgn l' I := by
  classical
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hl]), pow_succ]; ring
  · ring

lemma wedge_mul_wedge (a k : ℕ) (x : Fin a → ℂ) :
    wedgeMat a (k + 1) x * wedgeMat a k x = 0 := by
  classical
  ext K I
  simp only [Matrix.mul_apply, Matrix.zero_apply, wedgeMat]
  -- collapse to a double sum over (l, l')
  set G : Fin a → Fin a → ℂ := fun l l' =>
    if l ∉ I.val ∧ l' ∉ insert l I.val ∧ insert l' (insert l I.val) = K.val then
      sgn l' (insert l I.val) * sgn l I.val * x l' * x l else 0 with hG
  have hcollapse : (∑ J : WedgeIndex a (k + 1),
      (∑ l' : Fin a, if l' ∉ J.val ∧ insert l' J.val = K.val then sgn l' J.val * x l' else 0) *
      (∑ l : Fin a, if l ∉ I.val ∧ insert l I.val = J.val then sgn l I.val * x l else 0)) =
      ∑ l : Fin a, ∑ l' : Fin a, G l l' := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    by_cases hl : l ∉ I.val
    · have hcard : (insert l I.val).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hl, I.2]
      rw [Finset.sum_eq_single ⟨insert l I.val, hcard⟩]
      · rw [hG]
        dsimp only
        by_cases hc : l' ∉ insert l I.val ∧ insert l' (insert l I.val) = K.val
        · rw [if_pos hc, if_pos (show l ∉ I.val ∧ insert l I.val = insert l I.val from ⟨hl, rfl⟩),
            if_pos (show l ∉ I.val ∧ l' ∉ insert l I.val ∧ insert l' (insert l I.val) = K.val
              from ⟨hl, hc.1, hc.2⟩)]
          ring
        · rw [if_neg hc, if_neg (show ¬(l ∉ I.val ∧ l' ∉ insert l I.val ∧
              insert l' (insert l I.val) = K.val) from fun h => hc ⟨h.2.1, h.2.2⟩)]
          ring
      · intro J _ hJ
        rw [if_neg (show ¬ (l ∉ I.val ∧ insert l I.val = J.val) from
          fun h => hJ (Subtype.ext h.2.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hG]
      rw [if_neg (fun h => hl h.1)]
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (show ¬ (l ∉ I.val ∧ insert l I.val = J.val) from fun h => hl h.1)]; ring
  rw [hcollapse]
  have hanti : ∀ l l', G l l' = - G l' l := by
    intro l l'
    simp only [hG]
    by_cases hll : l = l'
    · subst hll
      rw [if_neg (fun h => h.2.1 (Finset.mem_insert_self _ _))]; ring
    by_cases hc : l ∉ I.val ∧ l' ∉ insert l I.val ∧ insert l' (insert l I.val) = K.val
    · have hl' : l' ∉ I.val := fun h => hc.2.1 (Finset.mem_insert_of_mem h)
      have hc' : l' ∉ I.val ∧ l ∉ insert l' I.val ∧ insert l (insert l' I.val) = K.val := by
        refine ⟨hl', ?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]; exact ⟨hll, hc.1⟩
        · rw [Finset.insert_comm]; exact hc.2.2
      rw [if_pos hc, if_pos hc', sgn_insert l l' I.val hc.1, sgn_insert l' l I.val hl']
      rcases lt_or_gt_of_ne hll with h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
      · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
    · have hc' : ¬ (l' ∉ I.val ∧ l ∉ insert l' I.val ∧ insert l (insert l' I.val) = K.val) := by
        intro h'
        apply hc
        refine ⟨fun h => h'.2.1 (Finset.mem_insert_of_mem h), ?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hll, h'.1⟩
        · rw [Finset.insert_comm]; exact h'.2.2
      rw [if_neg hc, if_neg hc']; ring
  have hS : (∑ l : Fin a, ∑ l' : Fin a, G l l') = - ∑ l : Fin a, ∑ l' : Fin a, G l l' := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l' _ => hanti l' l
  have h2 : (2 : ℂ) * (∑ l : Fin a, ∑ l' : Fin a, G l l') = 0 := by
    linear_combination hS
  simpa using h2

lemma sgn_ne_zero {a : ℕ} (l : Fin a) (I : Finset (Fin a)) : sgn l I ≠ 0 := by
  unfold sgn; exact pow_ne_zero _ (by norm_num)

lemma wedge_eval (a k : ℕ) (x : Fin a → ℂ) (l0 : Fin a) (y : WedgeIndex a (k + 1) → ℂ)
    (hy : ∀ K : WedgeIndex a (k + 1), l0 ∈ K.val → y K = 0)
    (J : WedgeIndex a (k + 1)) (hJ : l0 ∉ J.val) :
    (wedgeMat a (k + 1) x *ᵥ y)
      ⟨insert l0 J.val, by rw [Finset.card_insert_of_notMem hJ, J.2]⟩ =
      sgn l0 J.val * x l0 * y J := by
  classical
  simp only [Matrix.mulVec, dotProduct, wedgeMat]
  rw [Finset.sum_eq_single J]
  · rw [Finset.sum_mul, Finset.sum_eq_single l0]
    · rw [if_pos ⟨hJ, rfl⟩]
    · intro l _ hl
      rw [if_neg, zero_mul]
      rintro ⟨hlJ, hins⟩
      have : l0 ∈ insert l J.val := by rw [hins]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with h | h
      · exact hl h.symm
      · exact hJ h
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro K _ hK
    by_cases hK0 : l0 ∈ K.val
    · rw [hy K hK0, mul_zero]
    · rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg, zero_mul]
      rintro ⟨hlK, hins⟩
      have h0 : l0 ∈ insert l K.val := by rw [hins]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h0 with h | h
      · subst h
        apply hK
        apply Subtype.ext
        have := congrArg (fun s => s.erase l0) hins
        simp only [Finset.erase_insert hK0, Finset.erase_insert hJ] at this
        exact this
      · exact hK0 h
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rank_le_of_ker {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℂ) (f : ι' → ι)
    (h : ∀ v : κ → ℂ, (W.submatrix f id) *ᵥ v = 0 → W *ᵥ v = 0) :
    W.rank ≤ (W.submatrix f id).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (W.submatrix f id).mulVecLin
  have hk : LinearMap.ker (W.submatrix f id).mulVecLin ≤ LinearMap.ker W.mulVecLin := by
    intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    exact h v hv
  have h3 := Submodule.finrank_mono hk
  unfold Matrix.rank
  omega

lemma card_containing_le (a k : ℕ) (l0 : Fin a) :
    Fintype.card {J : WedgeIndex a (k + 1) // l0 ∈ J.val} ≤ Nat.choose (a - 1) k := by
  classical
  let S := (Finset.univ.erase l0).powersetCard k
  let g : {J : WedgeIndex a (k + 1) // l0 ∈ J.val} → S := fun J =>
    ⟨J.1.1.erase l0, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem J.2, J.1.2]; rfl⟩
  have hg : Function.Injective g := by
    intro J1 J2 h
    have h' : J1.1.1.erase l0 = J2.1.1.erase l0 := congrArg Subtype.val h
    apply Subtype.ext; apply Subtype.ext
    rw [← Finset.insert_erase J1.2, ← Finset.insert_erase J2.2, h']
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma rank_wedge_le (a k : ℕ) (x : Fin a → ℂ) :
    (wedgeMat a k x).rank ≤ Nat.choose (a - 1) k := by
  classical
  by_cases hx : ∀ l, x l = 0
  · have : wedgeMat a k x = 0 := by
      ext J I; simp [wedgeMat, hx]
    rw [this, Matrix.rank_zero]; exact Nat.zero_le _
  push Not at hx
  obtain ⟨l0, hl0⟩ := hx
  let f : {J : WedgeIndex a (k + 1) // l0 ∈ J.val} → WedgeIndex a (k + 1) := Subtype.val
  refine (rank_le_of_ker (wedgeMat a k x) f ?_).trans
    (((wedgeMat a k x).submatrix f id).rank_le_card_height.trans (card_containing_le a k l0))
  intro v hv
  set y := wedgeMat a k x *ᵥ v with hydef
  have hy : ∀ K : WedgeIndex a (k + 1), l0 ∈ K.val → y K = 0 := by
    intro K hK
    have := congrFun hv ⟨K, hK⟩
    rw [hydef]
    simpa [Matrix.mulVec, dotProduct, f] using this
  have hW : wedgeMat a (k + 1) x *ᵥ y = 0 := by
    rw [hydef, Matrix.mulVec_mulVec, wedge_mul_wedge, Matrix.zero_mulVec]
  funext J
  by_cases hJ : l0 ∈ J.val
  · exact hy J hJ
  · have := wedge_eval a k x l0 y hy J hJ
    rw [hW] at this
    have h0 : sgn l0 J.val * x l0 * y J = 0 := by rw [← this]; rfl
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (sgn_ne_zero _ _)
      · exact absurd h hl0
    · exact h

/-! ## General matrix facts -/

lemma rank_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_sum_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℕ}
    (M : Fin r → Matrix m n ℂ) : (∑ l, M l).rank ≤ ∑ l, (M l).rank := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left (ih _) _)

lemma exists_cols {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (R : ℕ)
    (h : R ≤ M.rank) : ∃ c : Fin R → n, LinearIndependent ℂ (fun i => M.col (c i)) := by
  classical
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' (ι := n) ℂ M.col
  have : Finite κ := Finite.of_injective f hf
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let g : Fin R → κ := fun i => (Fintype.equivFin κ).symm (Fin.castLE (hcard ▸ h) i)
  have hg : Function.Injective g := by
    intro i j hij
    have := (Fintype.equivFin κ).symm.injective hij
    exact Fin.castLE_injective _ this
  exact ⟨f ∘ g, hli.comp g hg⟩

lemma exists_minor {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (R : ℕ)
    (h : R ≤ M.rank) : ∃ (r : Fin R → m) (c : Fin R → n), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_cols M R h
  let N : Matrix m (Fin R) ℂ := M.submatrix id c
  have hNT : Nᵀ.rank = R := by
    have : LinearIndependent ℂ Nᵀ.row := by
      convert hc using 1
      funext i j; rfl
    rw [this.rank_matrix, Fintype.card_fin]
  obtain ⟨r, hr⟩ := exists_cols Nᵀ R hNT.ge
  refine ⟨r, c, ?_⟩
  have hrows : LinearIndependent ℂ (M.submatrix r c).row := by
    convert hr using 1
    funext i j; rfl
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

lemma isClosed_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (k : ℕ) :
    IsClosed {M : Matrix m n ℂ | M.rank ≤ k} := by
  classical
  rw [← isOpen_compl_iff]
  have : {M : Matrix m n ℂ | M.rank ≤ k}ᶜ =
      ⋃ (r : Fin (k + 1) → m) (c : Fin (k + 1) → n), {M | (M.submatrix r c).det ≠ 0} := by
    ext M
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, Set.mem_iUnion]
    constructor
    · intro hM; exact exists_minor M (k + 1) hM
    · rintro ⟨r, c, hd⟩
      have h1 := Matrix.rank_of_det_ne_zero hd
      have h2 := Matrix.rank_submatrix_le M r c
      rw [h1, Fintype.card_fin] at h2
      omega
  rw [this]
  refine isOpen_iUnion fun r => isOpen_iUnion fun c => ?_
  exact isOpen_ne_fun ((continuous_id.matrix_submatrix r c).matrix_det) continuous_const

/-! ## Koszul-specific facts -/

lemma koszul_apply {a b c : ℕ} (p : ℕ) (T : Tensor a b c)
    (row : WedgeIndex a (p + 1) × Fin c) (col : WedgeIndex a p × Fin b) :
    koszul p T row col = ∑ l : Fin a,
      (if l ∉ col.1.val ∧ insert l col.1.val = row.1.val then sgn l col.1.val else 0) *
        T l col.2 row.2 := by
  classical
  simp only [koszul]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [sgn]

lemma koszul_add {a b c : ℕ} (p : ℕ) (S T : Tensor a b c) :
    koszul p (S + T) = koszul p S + koszul p T := by
  ext row col
  simp only [koszul_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma koszul_zero {a b c : ℕ} (p : ℕ) : koszul p (0 : Tensor a b c) = 0 := by
  ext row col
  simp [koszul_apply]

lemma koszul_sum {a b c : ℕ} (p : ℕ) {r : ℕ} (T : Fin r → Tensor a b c) :
    koszul p (∑ l, T l) = ∑ l, koszul p (T l) := by
  induction r with
  | zero => simp [koszul_zero]
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, koszul_add, ih]

lemma koszul_continuous {a b c : ℕ} (p : ℕ) :
    Continuous (fun T : Tensor a b c => koszul p T) := by
  apply continuous_matrix
  intro row col
  simp only [koszul_apply]
  refine continuous_finset_sum _ fun l _ => continuous_const.mul ?_
  exact (continuous_apply row.2).comp ((continuous_apply col.2).comp (continuous_apply l))

lemma rank_koszul_pure_le {a b c : ℕ} (p : ℕ) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (z : Fin c → ℂ) : (koszul p (pure x y z)).rank ≤ Nat.choose (a - 1) p := by
  classical
  let P : Matrix (WedgeIndex a (p + 1) × Fin c) (WedgeIndex a (p + 1)) ℂ :=
    Matrix.of fun r J => if r.1 = J then z r.2 else 0
  let B : Matrix (WedgeIndex a p) (WedgeIndex a p × Fin b) ℂ :=
    Matrix.of fun I q => if I = q.1 then y q.2 else 0
  have h : koszul p (pure x y z) = P * wedgeMat a p x * B := by
    ext r q
    simp only [Matrix.mul_apply, P, B, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [koszul_apply]
    simp only [ExplicitTensorBarrier694.Explicit.pure, wedgeMat, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (rank_wedge_le a p x))

/-- the first standard basis vector -/
def e0 (n : ℕ) : Fin n → ℂ := fun i => if i.val = 0 then 1 else 0

lemma rank_koszul_e0 {a b c : ℕ} (p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.choose (a - 1) p ≤ (koszul p (pure (e0 a) (e0 b) (e0 c))).rank := by
  classical
  obtain ⟨z0, hz0⟩ : ∃ z0 : Fin a, z0.val = 0 := ⟨⟨0, ha⟩, rfl⟩
  let ι := {I : WedgeIndex a p // z0 ∉ I.val}
  let rr : ι → WedgeIndex a (p + 1) × Fin c := fun I =>
    (⟨insert z0 I.1.val, by rw [Finset.card_insert_of_notMem I.2, I.1.2]⟩, ⟨0, hc⟩)
  let cc : ι → WedgeIndex a p × Fin b := fun I => (I.1, ⟨0, hb⟩)
  have hsub : (koszul p (pure (e0 a) (e0 b) (e0 c))).submatrix rr cc = 1 := by
    ext I J
    simp only [Matrix.submatrix_apply, Matrix.one_apply, rr, cc]
    rw [koszul_apply, Finset.sum_eq_single z0]
    · simp only [ExplicitTensorBarrier694.Explicit.pure, e0, hz0, if_true, mul_one]
      have hs : sgn z0 J.1.val = 1 := by
        unfold sgn
        rw [Finset.filter_false_of_mem]
        · simp
        · intro i _ hi
          exact absurd hi (by simp [Fin.lt_def, hz0])
      by_cases hIJ : I = J
      · subst hIJ
        rw [if_pos ⟨I.2, rfl⟩, if_pos rfl, hs]
      · rw [if_neg, if_neg hIJ]
        rintro ⟨_, hins⟩
        apply hIJ
        apply Subtype.ext; apply Subtype.ext
        have h2 := congrArg (fun s => Finset.erase s z0) hins
        rw [Finset.erase_insert J.2, Finset.erase_insert I.2] at h2
        exact h2.symm
    · intro l _ hl
      have : (l.val = 0) = False := by
        apply propext; constructor
        · intro h; exact hl (Fin.ext (h.trans hz0.symm))
        · intro h; exact h.elim
      simp [ExplicitTensorBarrier694.Explicit.pure, e0, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := Matrix.rank_submatrix_le (koszul p (pure (e0 a) (e0 b) (e0 c))) rr cc
  rw [hsub, Matrix.rank_one] at h1
  refine le_trans ?_ h1
  -- card ι ≥ choose (a-1) p
  let S := (Finset.univ.erase z0).powersetCard p
  let g : S → ι := fun I => ⟨⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩, fun h =>
    by have := (Finset.mem_powersetCard.mp I.2).1 h; simp at this⟩
  have hg : Function.Injective g := by
    intro I J h
    have := congrArg (fun K : ι => K.1.1) h
    exact Subtype.ext this
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  exact this

end P23Aux

open P23Aux in
theorem solution (a b c p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p < a) :
    koszulRho a b c p = Nat.choose (a - 1) p ∧
    ∀ S : Tensor a b c,
      ((koszul p S).rank : ℝ) / (Nat.choose (a - 1) p : ℝ) ≤ (borderRank S : ℝ) := by
  constructor
  · unfold koszulRho
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨e0 a, e0 b, e0 c, le_antisymm (rank_koszul_pure_le p _ _ _)
        (rank_koszul_e0 p ha hb hc)⟩
    · rintro r ⟨x, y, z, rfl⟩
      exact rank_koszul_pure_le p x y z
  · intro S
    have hC : 0 < Nat.choose (a - 1) p := Nat.choose_pos (by omega)
    have hmem : S ∈ closure {S' : Tensor a b c | ordinaryRank S' ≤ borderRank S} :=
      (ExplicitTensorBarrier694.Explicit.Found.borderRank_le_iff S (borderRank S)).mp le_rfl
    have hsub : {S' : Tensor a b c | ordinaryRank S' ≤ borderRank S} ⊆
        {S' | (koszul p S').rank ≤ borderRank S * Nat.choose (a - 1) p} := by
      intro S' hS'
      obtain ⟨x, y, z, rfl⟩ :=
        (ExplicitTensorBarrier694.Explicit.Found.ordinaryRank_le_iff S' (borderRank S)).mp hS'
      show (koszul p (∑ l, pure (x l) (y l) (z l))).rank ≤ _
      rw [koszul_sum]
      calc _ ≤ ∑ l, (koszul p (pure (x l) (y l) (z l))).rank := rank_sum_le _
        _ ≤ ∑ _l : Fin (borderRank S), Nat.choose (a - 1) p :=
            Finset.sum_le_sum fun l _ => rank_koszul_pure_le p _ _ _
        _ = borderRank S * Nat.choose (a - 1) p := by simp
    have hcl : IsClosed {S' : Tensor a b c |
        (koszul p S').rank ≤ borderRank S * Nat.choose (a - 1) p} :=
      (isClosed_rank_le _).preimage (koszul_continuous p)
    have hk := closure_minimal hsub hcl hmem
    simp only [Set.mem_setOf_eq] at hk
    rw [div_le_iff₀ (by exact_mod_cast hC)]
    exact_mod_cast hk
