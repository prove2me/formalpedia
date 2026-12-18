-- Prove2me | solution 1 for BosonAntiConc.theorem_2_B
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:47:40.897007+00:00
-- url     : https://prove2.me/submissions/5bad789b-b292-4acb-98e8-ec3e2f509824

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special

set_option autoImplicit false
set_option linter.all false

open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace T2BAux

open Equiv

theorem permanent_succ_column_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent = ∑ i : Fin n.succ, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.refl_apply, Fin.succAbove_zero, of_apply]
  · rw [Matrix.permanent, Finset.mul_sum]
    rw [← (Group.mulLeft_bijective (Fin.cycleRange i)⁻¹).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, of_apply, Perm.mul_apply]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Fin.succAbove_cycleRange]; simp

theorem permanent_succ_row_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent = ∑ j : Fin n.succ, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← permanent_transpose A, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← permanent_transpose]
  simp only [transpose_apply, transpose_submatrix, transpose_transpose]

variable {m : ℕ}

/-- multiset of values of a map `Fin n → Fin m` -/
def ms {n : ℕ} (f : Fin n → Fin m) : Multiset (Fin m) := Multiset.map f Finset.univ.val

lemma count_ms {n : ℕ} (f : Fin n → Fin m) (i : Fin m) :
    (ms f).count i = (Finset.univ.filter (fun a => f a = i)).card := by
  unfold ms
  rw [Multiset.count_map]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro a _
  exact eq_comm

lemma exists_perm_of_ms_eq {n : ℕ} {f g : Fin n → Fin m} (h : ms f = ms g) :
    ∃ σ : Perm (Fin n), ∀ a, f (σ a) = g a := by
  have hc : ∀ c, Fintype.card {a // g a = c} = Fintype.card {a // f a = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_ms, ← count_ms, h]
  let e : ∀ c, {a // g a = c} ≃ {a // f a = c} := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩

lemma per_congr (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} {f f' g g' : Fin n → Fin m}
    (hf : ms f = ms f') (hg : ms g = ms g') :
    (U.submatrix f g).permanent = (U.submatrix f' g').permanent := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_ms_eq hf
  obtain ⟨τ, hτ⟩ := exists_perm_of_ms_eq hg
  have h1 : U.submatrix f' g' = ((U.submatrix f g).submatrix σ id).submatrix id τ := by
    ext a b; simp [hσ, hτ]
  rw [h1, permanent_permute_rows, permanent_permute_cols]

lemma ms_cons {n : ℕ} (i : Fin m) (f : Fin n → Fin m) :
    ms (Fin.cons i f : Fin (n+1) → Fin m) = i ::ₘ ms f := by
  unfold ms
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ]
  simp

lemma ms_succAbove {n : ℕ} (f : Fin (n+1) → Fin m) (b : Fin (n+1)) :
    ms (f ∘ b.succAbove) = (ms f).erase (f b) := by
  have : ms f = f b ::ₘ ms (f ∘ b.succAbove) := by
    unfold ms
    rw [Fin.univ_succAbove _ b]
    simp [Finset.map_val]
    exact List.Perm.refl _
  rw [this, Multiset.erase_cons_head]

lemma count_modeList (t : Fin m → ℕ) (i : Fin m) : (modeList t).count i = t i := by
  unfold modeList
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate]
  rw [← Fin.sum_univ_def]
  simp [beq_iff_eq]

lemma ms_expand {n : ℕ} (T : Cfg m n) :
    ms (expand T) = (modeList (T : Fin m → ℕ) : Multiset (Fin m)) := by
  unfold ms
  rw [Fin.univ_val_map]
  congr 1
  unfold expand
  conv_rhs => rw [← List.ofFn_get (modeList _)]
  exact (List.ofFn_congr (by rw [modeList_length]; exact Finset.Nat.mem_antidiagonalTuple.mp T.2)
    _).symm

lemma count_ms_expand {n : ℕ} (T : Cfg m n) (i : Fin m) :
    (ms (expand T)).count i = (T : Fin m → ℕ) i := by
  rw [ms_expand, Multiset.coe_count, count_modeList]

/-- shifted configuration `T + e_t` -/
def up {n : ℕ} (T : Cfg m n) (t : Fin m) : Cfg m (n+1) :=
  ⟨(T : Fin m → ℕ) + Pi.single t 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    simp [Finset.sum_add_distrib, hT]⟩

lemma coe_up {n : ℕ} (T : Cfg m n) (t : Fin m) :
    ((up T t : Cfg m (n+1)) : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single t 1 := rfl

/-- shifted configuration `T - e_s` -/
def down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) : Cfg m n :=
  ⟨(T : Fin m → ℕ) - Pi.single s 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    have h : (T : Fin m → ℕ) = ((T : Fin m → ℕ) - Pi.single s 1) + Pi.single s 1 := by
      ext j
      by_cases hj : j = s
      · subst hj; simp; omega
      · simp [hj]
    rw [h] at hT
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hT
    simp at hT
    omega⟩

lemma coe_down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) :
    ((down T s hs : Cfg m n) : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 := rfl

theorem core (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} (T : Cfg m n) (S : Cfg m (n+1)) (i : Fin m) :
    (subMat U (up T i) S).permanent =
      ∑ j, ((S : Fin m → ℕ) j : ℂ) * U i j *
        (if h : 1 ≤ (S : Fin m → ℕ) j then (subMat U T (down S j h)).permanent else 0) := by
  have e1 : subMat U (up T i) S = U.submatrix (expand (up T i)) (expand S) := rfl
  have h1 : ms (expand (up T i)) = ms (Fin.cons i (expand T) : Fin (n+1) → Fin m) := by
    rw [ms_cons]
    ext j
    rw [count_ms_expand, Multiset.count_cons, count_ms_expand, coe_up]
    simp [Pi.single_apply]
  rw [e1, per_congr U h1 rfl, permanent_succ_row_zero]
  have key : ∀ b : Fin (n+1),
      (U.submatrix (Fin.cons i (expand T) : Fin (n+1) → Fin m) (expand S)).submatrix Fin.succ
        b.succAbove = U.submatrix (expand T) (expand S ∘ b.succAbove) := by
    intro b
    ext x y
    simp
  have key2 : ∀ b : Fin (n+1),
      (U.submatrix (expand T) (expand S ∘ b.succAbove)).permanent =
        (if h : 1 ≤ (S : Fin m → ℕ) (expand S b) then
          (subMat U T (down S (expand S b) h)).permanent else 0) := by
    intro b
    have hb : 1 ≤ (S : Fin m → ℕ) (expand S b) := by
      rw [← count_ms_expand]
      apply Multiset.one_le_count_iff_mem.mpr
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
    rw [dif_pos hb]
    apply per_congr U rfl
    rw [ms_succAbove]
    ext j
    rw [count_ms_expand, coe_down]
    by_cases hj : j = expand S b
    · subst hj
      rw [Multiset.count_erase_self, count_ms_expand]
      simp
    · rw [Multiset.count_erase_of_ne hj, count_ms_expand]
      simp [hj]
  simp only [key, key2, submatrix_apply, Fin.cons_zero]
  rw [← Finset.sum_fiberwise Finset.univ (expand S)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((Finset.univ.filter (fun b => expand S b = j)).card : ℂ) = ((S : Fin m → ℕ) j : ℂ) := by
    rw [← count_ms, count_ms_expand]
  rw [Finset.sum_congr rfl (g := fun _ => U i j *
      (if h : 1 ≤ (S : Fin m → ℕ) j then (subMat U T (down S j h)).permanent else 0))]
  · rw [Finset.sum_const, nsmul_eq_mul, hc, mul_assoc]
  · intro b hb
    rw [(Finset.mem_filter.mp hb).2]

/-- `√k` as a complex number -/
noncomputable def sqc (k : ℕ) : ℂ := ((Real.sqrt (k : ℝ) : ℝ) : ℂ)

lemma sqc_mul_self (k : ℕ) : sqc k * sqc k = k := by
  unfold sqc
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma sqc_ne_zero {k : ℕ} (hk : k ≠ 0) : sqc k ≠ 0 := by
  unfold sqc
  rw [Complex.ofReal_ne_zero]
  exact Real.sqrt_ne_zero'.mpr (by positivity)

lemma sqc_mul (a b : ℕ) : sqc (a * b) = sqc a * sqc b := by
  unfold sqc
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

lemma star_sqc (k : ℕ) : star (sqc k) = sqc k := by
  unfold sqc
  exact Complex.conj_ofReal _

lemma phi_apply' (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} (T S : Cfg m n) :
    phi m n U T S = (subMat U T S).permanent /
      (sqc (∏ i, ((S : Fin m → ℕ) i).factorial) * sqc (∏ j, ((T : Fin m → ℕ) j).factorial)) := by
  unfold phi
  rw [← sqc_mul]
  rfl

lemma prod_fact_ne_zero {n : ℕ} (T : Cfg m n) : (∏ j, ((T : Fin m → ℕ) j).factorial) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _

lemma prod_fact_up {n : ℕ} (T : Cfg m n) (i : Fin m) :
    ∏ j, ((up T i : Fin m → ℕ) j).factorial =
      ((T : Fin m → ℕ) i + 1) * ∏ j, ((T : Fin m → ℕ) j).factorial := by
  rw [coe_up, Fintype.prod_eq_mul_prod_compl i,
    Fintype.prod_eq_mul_prod_compl i (fun j => ((T : Fin m → ℕ) j).factorial)]
  simp only [Pi.add_apply, Pi.single_eq_same]
  rw [Nat.factorial_succ, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_compl, Finset.mem_singleton] at hj
  simp [hj]

lemma prod_fact_down {n : ℕ} (S : Cfg m (n+1)) (j : Fin m) (h : 1 ≤ (S : Fin m → ℕ) j) :
    ∏ k, ((S : Fin m → ℕ) k).factorial =
      (S : Fin m → ℕ) j * ∏ k, ((down S j h : Fin m → ℕ) k).factorial := by
  rw [coe_down, Fintype.prod_eq_mul_prod_compl j]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_compl j]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  rw [← mul_assoc, Nat.mul_factorial_pred (by omega)]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_compl, Finset.mem_singleton] at hk
  simp [hk]

lemma annih_mul_apply {β : Type*} {n : ℕ} (i : Fin m) (M : Matrix (Cfg m (n+1)) β ℂ)
    (T : Cfg m n) (b : β) :
    (annih m n i * M) T b = sqc ((T : Fin m → ℕ) i + 1) * M (up T i) b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (up T i)]
  · simp [annih, coe_up, sqc]
  · intro S' hS'
    simp only [annih]
    rw [if_neg]
    · simp
    intro h
    apply hS'
    exact Subtype.ext h

lemma mul_annih_apply {α : Type*} {n : ℕ} (j : Fin m) (M : Matrix α (Cfg m n) ℂ) (a : α)
    (S : Cfg m (n+1)) :
    (M * annih m n j) a S =
      if h : 1 ≤ (S : Fin m → ℕ) j then M a (down S j h) * sqc ((S : Fin m → ℕ) j) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single (down S j h)]
    · have hS : (S : Fin m → ℕ) = (down S j h : Fin m → ℕ) + Pi.single j 1 := by
        rw [coe_down]
        ext k
        by_cases hk : k = j
        · subst hk; simp; omega
        · simp [hk]
      simp only [annih]
      rw [if_pos hS]
      rfl
    · intro T' hT'
      simp only [annih]
      rw [if_neg]
      · simp
      intro hS
      apply hT'
      apply Subtype.ext
      rw [coe_down, hS]
      simp
  · apply Finset.sum_eq_zero
    intro T' _
    simp only [annih]
    rw [if_neg]
    · simp
    intro hS
    apply h
    rw [hS]
    simp

lemma mul_annihH_apply {α : Type*} {n : ℕ} (i : Fin m) (M : Matrix α (Cfg m (n+1)) ℂ)
    (a : α) (T : Cfg m n) :
    (M * (annih m n i)ᴴ) a T = M a (up T i) * sqc ((T : Fin m → ℕ) i + 1) := by
  rw [← Matrix.conjTranspose_conjTranspose M, ← Matrix.conjTranspose_mul,
    Matrix.conjTranspose_apply, annih_mul_apply]
  simp [star_sqc, mul_comm]

lemma annihH_mul_apply {β : Type*} {n : ℕ} (j : Fin m) (M : Matrix (Cfg m n) β ℂ)
    (S : Cfg m (n+1)) (b : β) :
    ((annih m n j)ᴴ * M) S b =
      if h : 1 ≤ (S : Fin m → ℕ) j then sqc ((S : Fin m → ℕ) j) * M (down S j h) b else 0 := by
  rw [← Matrix.conjTranspose_conjTranspose M, ← Matrix.conjTranspose_mul,
    Matrix.conjTranspose_apply, mul_annih_apply]
  split_ifs with h
  · simp [star_sqc, mul_comm]
  · simp

lemma per_subMat_transpose (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} (T S : Cfg m n) :
    (subMat U T S).permanent = (subMat Uᵀ S T).permanent := by
  rw [← permanent_transpose (subMat U T S)]
  rfl

theorem identA (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} (i : Fin m) :
    annih m n i * phi m (n+1) U = ∑ j, U i j • (phi m n U * annih m n j) := by
  ext T S
  rw [annih_mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_annih_apply]
  rw [phi_apply', core, prod_fact_up, sqc_mul]
  have ha : sqc ((T : Fin m → ℕ) i + 1) ≠ 0 := sqc_ne_zero (by omega)
  have hb : sqc (∏ j, ((T : Fin m → ℕ) j).factorial) ≠ 0 := sqc_ne_zero (prod_fact_ne_zero T)
  have hc : sqc (∏ j, ((S : Fin m → ℕ) j).factorial) ≠ 0 := sqc_ne_zero (prod_fact_ne_zero S)
  have e1 : ∀ x : ℂ, sqc ((T : Fin m → ℕ) i + 1) *
      (x / (sqc (∏ j, ((S : Fin m → ℕ) j).factorial) *
        (sqc ((T : Fin m → ℕ) i + 1) * sqc (∏ j, ((T : Fin m → ℕ) j).factorial)))) =
      x / (sqc (∏ j, ((S : Fin m → ℕ) j).factorial) * sqc (∏ j, ((T : Fin m → ℕ) j).factorial)) := by
    intro x
    field_simp
  rw [e1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [phi_apply', prod_fact_down S j h, sqc_mul]
    have hd : sqc (∏ k, ((down S j h : Fin m → ℕ) k).factorial) ≠ 0 :=
      sqc_ne_zero (prod_fact_ne_zero _)
    have hs : sqc ((S : Fin m → ℕ) j) ≠ 0 := sqc_ne_zero (by omega)
    rw [← sqc_mul_self ((S : Fin m → ℕ) j)]
    field_simp
  · have h0 : (S : Fin m → ℕ) j = 0 := by omega
    rw [h0]
    simp

theorem identB (U : Matrix (Fin m) (Fin m) ℂ) {n : ℕ} (i : Fin m) :
    phi m (n+1) U * (annih m n i)ᴴ = ∑ j, U j i • ((annih m n j)ᴴ * phi m n U) := by
  ext S T
  rw [mul_annihH_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, annihH_mul_apply]
  rw [phi_apply', per_subMat_transpose, core, prod_fact_up, sqc_mul]
  have ha : sqc ((T : Fin m → ℕ) i + 1) ≠ 0 := sqc_ne_zero (by omega)
  have hb : sqc (∏ j, ((T : Fin m → ℕ) j).factorial) ≠ 0 := sqc_ne_zero (prod_fact_ne_zero T)
  have hc : sqc (∏ j, ((S : Fin m → ℕ) j).factorial) ≠ 0 := sqc_ne_zero (prod_fact_ne_zero S)
  have e1 : ∀ x : ℂ, x / (sqc ((T : Fin m → ℕ) i + 1) * sqc (∏ j, ((T : Fin m → ℕ) j).factorial) *
        sqc (∏ j, ((S : Fin m → ℕ) j).factorial)) * sqc ((T : Fin m → ℕ) i + 1) =
      x / (sqc (∏ j, ((S : Fin m → ℕ) j).factorial) * sqc (∏ j, ((T : Fin m → ℕ) j).factorial)) := by
    intro x
    field_simp
  rw [e1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [phi_apply', prod_fact_down S j h, sqc_mul, per_subMat_transpose U (down S j h) T]
    have hd : sqc (∏ k, ((down S j h : Fin m → ℕ) k).factorial) ≠ 0 :=
      sqc_ne_zero (prod_fact_ne_zero _)
    have hs : sqc ((S : Fin m → ℕ) j) ≠ 0 := sqc_ne_zero (by omega)
    rw [← sqc_mul_self ((S : Fin m → ℕ) j), Matrix.transpose_apply]
    field_simp
  · have h0 : (S : Fin m → ℕ) j = 0 := by omega
    rw [h0]
    simp


lemma sum_conj {α β : Type*} [Fintype β] (V : Matrix (Fin m) (Fin m) ℂ) (hV : Vᴴ * V = 1)
    (A B : Fin m → Matrix α β ℂ) (hAB : ∀ s, A s = ∑ j, V s j • B j) (X : Matrix β β ℂ) :
    ∑ s, A s * X * (A s)ᴴ = ∑ j, B j * X * (B j)ᴴ := by
  have h1 : ∀ s, A s * X * (A s)ᴴ = ∑ j, ∑ l, (V s j * star (V s l)) • (B j * X * (B l)ᴴ) := by
    intro s
    rw [hAB s, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h2 : ∀ l, ∑ s, V s j * star (V s l) = if l = j then 1 else 0 := by
    intro l
    have := congrFun (congrFun hV l) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
  simp_rw [h2, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp


lemma lemma3' (m k : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    lowerMap m k ∘ₗ omegaU m (k + 1) U = omegaU m k U ∘ₗ lowerMap m k ∧
    raiseMap m k ∘ₗ omegaU m k U = omegaU m (k + 1) U ∘ₗ raiseMap m k := by
  have hU1 : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at this
  have hU2 : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp U.2
    rwa [Matrix.star_eq_conjTranspose] at this
  constructor
  · apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply, omegaU, omegaN, lowerMap, LinearMap.coe_mk, AddHom.coe_mk]
    have lhs : ∀ s : Fin m, annih m k s * (phi m (k + 1) U * X * (phi m (k + 1) U)ᴴ) *
        (annih m k s)ᴴ = (annih m k s * phi m (k + 1) U) * X * (annih m k s * phi m (k + 1) U)ᴴ := by
      intro s
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have rhs : phi m k U * (∑ s : Fin m, annih m k s * X * (annih m k s)ᴴ) * (phi m k U)ᴴ =
        ∑ s : Fin m, (phi m k U * annih m k s) * X * (phi m k U * annih m k s)ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun s _ => lhs s), rhs]
    exact sum_conj (U : Matrix (Fin m) (Fin m) ℂ) hU1 _ _
      (fun s => identA (U : Matrix (Fin m) (Fin m) ℂ) s) X
  · apply LinearMap.ext
    intro Y
    simp only [LinearMap.comp_apply, omegaU, omegaN, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
    have lhs : ∀ s : Fin m, (annih m k s)ᴴ * (phi m k U * Y * (phi m k U)ᴴ) * annih m k s =
        ((annih m k s)ᴴ * phi m k U) * Y * ((annih m k s)ᴴ * phi m k U)ᴴ := by
      intro s
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have rhs : phi m (k + 1) U * (∑ s : Fin m, (annih m k s)ᴴ * Y * annih m k s) *
        (phi m (k + 1) U)ᴴ = ∑ s : Fin m, (phi m (k + 1) U * (annih m k s)ᴴ) * Y *
          (phi m (k + 1) U * (annih m k s)ᴴ)ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun s _ => lhs s), rhs]
    have hV : ((U : Matrix (Fin m) (Fin m) ℂ)ᵀ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)ᵀ = 1 := by
      rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hU2, Matrix.transpose_one]
    exact (sum_conj ((U : Matrix (Fin m) (Fin m) ℂ)ᵀ) hV _ _
      (fun s => by rw [identB]; rfl) Y).symm

/-! ### The photonic homomorphism -/

lemma cfg_zero_eq (T S : Cfg m 0) : T = S := by
  apply Subtype.ext
  have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
  have hS := Finset.Nat.mem_antidiagonalTuple.mp S.2
  funext i
  have h1 : (T : Fin m → ℕ) i = 0 := by
    have := Finset.single_le_sum (f := fun j => (T : Fin m → ℕ) j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have h2 : (S : Fin m → ℕ) i = 0 := by
    have := Finset.single_le_sum (f := fun j => (S : Fin m → ℕ) j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  rw [h1, h2]

lemma phi_zero (U : Matrix (Fin m) (Fin m) ℂ) : phi m 0 U = 1 := by
  ext T S
  rw [cfg_zero_eq T S, Matrix.one_apply_eq]
  unfold phi
  have hS : ∀ j, (S : Fin m → ℕ) j = 0 := by
    intro j
    have hS := Finset.Nat.mem_antidiagonalTuple.mp S.2
    have := Finset.single_le_sum (f := fun j => (S : Fin m → ℕ) j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  simp [hS, Matrix.permanent]

lemma down_up_coe {n : ℕ} (S : Cfg m (n+1)) (i : Fin m) (h : 1 ≤ (S : Fin m → ℕ) i) :
    up (down S i h) i = S := by
  apply Subtype.ext
  rw [coe_up, coe_down]
  ext k
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [hk]

lemma down_apply_self {n : ℕ} (S : Cfg m (n+1)) (i : Fin m) (h : 1 ≤ (S : Fin m → ℕ) i) :
    (down S i h : Fin m → ℕ) i + 1 = (S : Fin m → ℕ) i := by
  rw [coe_down]
  simp
  omega

lemma number_op {β : Type*} {n : ℕ} (X : Matrix (Cfg m (n+1)) β ℂ) :
    ∑ i, (annih m n i)ᴴ * (annih m n i * X) = ((n + 1 : ℕ) : ℂ) • X := by
  ext S b
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ i, ((annih m n i)ᴴ * (annih m n i * X)) S b = ((S : Fin m → ℕ) i : ℂ) * X S b := by
    intro i
    rw [annihH_mul_apply]
    split_ifs with h
    · rw [annih_mul_apply, down_up_coe S i h, down_apply_self S i h, ← mul_assoc, sqc_mul_self]
    · have h0 : (S : Fin m → ℕ) i = 0 := by omega
      rw [h0]
      simp
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  congr 1
  have hS := Finset.Nat.mem_antidiagonalTuple.mp S.2
  rw [← Nat.cast_sum, hS]

lemma annih_sep {β : Type*} {n : ℕ} (X Y : Matrix (Cfg m (n+1)) β ℂ)
    (h : ∀ i, annih m n i * X = annih m n i * Y) : X = Y := by
  have hX := number_op X
  have hY := number_op Y
  simp_rw [h] at hX
  rw [hX] at hY
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact smul_right_injective _ hne hY

lemma phi_mul (U V : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    phi m n (U * V) = phi m n U * phi m n V := by
  induction n with
  | zero => rw [phi_zero, phi_zero, phi_zero, Matrix.one_mul]
  | succ n ih =>
    apply annih_sep
    intro i
    rw [identA, ← Matrix.mul_assoc, identA, Matrix.sum_mul]
    simp_rw [Matrix.smul_mul, Matrix.mul_assoc, identA, Matrix.mul_sum, Matrix.mul_smul,
      ← Matrix.mul_assoc, ih, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]

lemma phi_one (n : ℕ) : phi m n (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  induction n with
  | zero => rw [phi_zero]
  | succ n ih =>
    apply annih_sep
    intro i
    rw [identA, Matrix.mul_one, ih]
    simp only [Matrix.one_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp

lemma permanent_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ).permanent = star A.permanent := by
  rw [← permanent_transpose A]
  unfold Matrix.permanent
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma phi_conjTranspose (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    (phi m n U)ᴴ = phi m n Uᴴ := by
  ext T S
  rw [Matrix.conjTranspose_apply, phi_apply', phi_apply']
  have hsub : subMat Uᴴ T S = (subMat U S T)ᴴ := by
    ext a b
    simp [subMat, Matrix.conjTranspose_apply]
  rw [hsub, permanent_conjTranspose, star_div₀, star_mul', star_sqc, star_sqc, mul_comm]

lemma phi_unitary (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) (n : ℕ) :
    (phi m n U)ᴴ * phi m n U = 1 := by
  rw [phi_conjTranspose, ← phi_mul, hU, phi_one]

lemma phi_unitary' (U : Matrix (Fin m) (Fin m) ℂ) (hU : U * Uᴴ = 1) (n : ℕ) :
    phi m n U * (phi m n U)ᴴ = 1 := by
  rw [phi_conjTranspose, ← phi_mul, hU, phi_one]

/-! ### The representation `ω` on `𝒲` -/

abbrev lofW (m n : ℕ) : Op m n →ₗ[ℂ] OpSpace m := DirectSum.lof ℂ ℕ (fun n => Op m n) n

lemma omega_lof (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (X : Op m n) :
    omega m U (lofW m n X) = lofW m n (omegaN m n U X) := by
  unfold omega
  rw [DirectSum.toModule_lof]
  rfl

lemma omegaN_one (n : ℕ) (X : Op m n) : omegaN m n 1 X = X := by
  simp [omegaN, phi_one]

lemma omegaN_mul (U V : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (X : Op m n) :
    omegaN m n (U * V) X = omegaN m n U (omegaN m n V X) := by
  simp only [omegaN, LinearMap.coe_mk, AddHom.coe_mk, phi_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma omega_one : omega m 1 = 1 := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, Module.End.one_apply]
  rw [show (DirectSum.lof ℂ ℕ (fun n => Op m n) n) X = lofW m n X from rfl, omega_lof, omegaN_one]

lemma omega_mul (U V : Matrix (Fin m) (Fin m) ℂ) : omega m (U * V) = omega m U * omega m V := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, Module.End.mul_apply]
  rw [show (DirectSum.lof ℂ ℕ (fun n => Op m n) n) X = lofW m n X from rfl, omega_lof, omega_lof,
    omega_lof, omegaN_mul]

lemma omega_apply (U : Matrix (Fin m) (Fin m) ℂ) (x : OpSpace m) (n : ℕ) :
    (omega m U x) n = omegaN m n U (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k X =>
    rw [show DirectSum.of (fun n => Op m n) k X = lofW m k X from rfl, omega_lof]
    by_cases h : k = n
    · subst h
      simp [lofW, DirectSum.lof_eq_of]
    · simp only [lofW, DirectSum.lof_eq_of]
      rw [DirectSum.of_apply, DirectSum.of_apply, dif_neg h, dif_neg h, map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

lemma hsEquiv_apply (n : ℕ) (X : Op m n) (T S : Cfg m n) :
    (hsEquiv m n X).ofLp (T, S) = X T S := rfl

lemma inner_hs (n : ℕ) (X Y : Op m n) :
    inner ℂ (hsEquiv m n X) (hsEquiv m n Y) = ∑ T, ∑ S, star (X T S) * Y T S := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.star_apply, hsEquiv_apply]
  rw [mul_comm]

lemma inner_hs_trace (n : ℕ) (X Y : Op m n) :
    inner ℂ (hsEquiv m n X) (hsEquiv m n Y) = (Xᴴ * Y).trace := by
  rw [inner_hs, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

lemma unitary_conj (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').mp U.2
  rwa [Matrix.star_eq_conjTranspose] at this

lemma unitary_conj' (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff).mp U.2
  rwa [Matrix.star_eq_conjTranspose] at this

lemma part2 (U : Matrix.unitaryGroup (Fin m) ℂ) (n : ℕ) (X Y : Op m n) :
    inner ℂ (hsEquiv m n (omegaU m n U X)) (hsEquiv m n (omegaU m n U Y)) =
      inner ℂ (hsEquiv m n X) (hsEquiv m n Y) := by
  rw [inner_hs_trace, inner_hs_trace]
  simp only [omegaU, omegaN, LinearMap.coe_mk, AddHom.coe_mk]
  have hφ := phi_unitary (U : Matrix (Fin m) (Fin m) ℂ) (unitary_conj U) n
  set φ := phi m n (U : Matrix (Fin m) (Fin m) ℂ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (φ * (Xᴴ * φᴴ) * (φ * Y * φᴴ)).trace = ((φ * Xᴴ) * ((φᴴ * φ) * Y * φᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((φ * Xᴴ) * (Y * φᴴ)).trace := by rw [hφ, Matrix.one_mul]
    _ = (φᴴ * ((φ * Xᴴ) * Y)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((φᴴ * φ) * (Xᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = (Xᴴ * Y).trace := by rw [hφ, Matrix.one_mul]

lemma Lop_lof_zero (X : Op m 0) : Lop m (lofW m 0 X) = 0 := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Lop_lof_succ (k : ℕ) (X : Op m (k + 1)) :
    Lop m (lofW m (k + 1) X) = lofW m k (lowerMap m k X) := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Rop_lof (k : ℕ) (X : Op m k) : Rop m (lofW m k X) = lofW m (k + 1) (raiseMap m k X) := by
  unfold Rop
  rw [DirectSum.toModule_lof]
  rfl

lemma part3L (U : Matrix.unitaryGroup (Fin m) ℂ) : omegaUW m U * Lop m = Lop m * omegaUW m U := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, Module.End.mul_apply, omegaUW]
  rw [show (DirectSum.lof ℂ ℕ (fun n => Op m n) n) X = lofW m n X from rfl, omega_lof]
  cases n with
  | zero => rw [Lop_lof_zero, Lop_lof_zero, map_zero]
  | succ k =>
    rw [Lop_lof_succ, Lop_lof_succ, omega_lof]
    congr 1
    have := congrArg (fun f => f X) (lemma3' m k U).1
    simp only [LinearMap.comp_apply, omegaU] at this
    exact this.symm

lemma part3R (U : Matrix.unitaryGroup (Fin m) ℂ) : omegaUW m U * Rop m = Rop m * omegaUW m U := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, Module.End.mul_apply, omegaUW]
  rw [show (DirectSum.lof ℂ ℕ (fun n => Op m n) n) X = lofW m n X from rfl, omega_lof, Rop_lof,
    Rop_lof, omega_lof]
  congr 1
  have := congrArg (fun f => f X) (lemma3' m n U).2
  simp only [LinearMap.comp_apply, omegaU] at this
  exact this.symm

lemma part3H (U : Matrix.unitaryGroup (Fin m) ℂ) : omegaUW m U * Hop m = Hop m * omegaUW m U := by
  have hL : ∀ x, omegaUW m U (Lop m x) = Lop m (omegaUW m U x) := fun x =>
    congrArg (fun f : Module.End ℂ (OpSpace m) => f x) (part3L U)
  have hR : ∀ x, omegaUW m U (Rop m x) = Rop m (omegaUW m U x) := fun x =>
    congrArg (fun f : Module.End ℂ (OpSpace m) => f x) (part3R U)
  apply LinearMap.ext
  intro x
  simp only [Hop, Module.End.mul_apply, LinearMap.sub_apply, map_sub, hL, hR]

/-! ### Generic representation theory -/

section RepGen

variable {G : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : G → Module.End ℂ V)

lemma inv_inf {A B : Submodule ℂ V} (hA : IsInvariant ρ A) (hB : IsInvariant ρ B) :
    IsInvariant ρ (A ⊓ B) := fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

lemma inv_sSup {S : Set (Submodule ℂ V)} (h : ∀ A ∈ S, IsInvariant ρ A) :
    IsInvariant ρ (sSup S) := by
  intro g
  have : sSup S ≤ (sSup S).comap (ρ g) := by
    apply sSup_le
    intro A hA x hx
    exact le_sSup hA (h A hA g x hx)
  exact fun x hx => this hx

lemma inv_sup {A B : Submodule ℂ V} (hA : IsInvariant ρ A) (hB : IsInvariant ρ B) :
    IsInvariant ρ (A ⊔ B) := by
  rw [← sSup_pair]
  apply inv_sSup
  intro C hC
  rcases hC with rfl | rfl
  · exact hA
  · exact hB

lemma subEq_symm {A B : Submodule ℂ V} (hA : IsInvariant ρ A) (h : SubEquivalent ρ ρ A B) :
    SubEquivalent ρ ρ B A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  intro g x y hxy
  set a : A := e.symm x with ha
  set a' : A := ⟨ρ g (a : V), hA g _ a.2⟩ with ha'
  have h1 : ((e a' : B) : V) = ρ g ((e a : B) : V) := he g a a' rfl
  have h2 : e a = x := by rw [ha]; exact e.apply_symm_apply x
  rw [h2, ← hxy] at h1
  have h3 : e a' = y := Subtype.ext h1
  have h4 : e.symm y = a' := by rw [← h3]; exact e.symm_apply_apply a'
  rw [h4]

lemma subEq_trans {A B C : Submodule ℂ V} (h1 : SubEquivalent ρ ρ A B)
    (h2 : SubEquivalent ρ ρ B C) : SubEquivalent ρ ρ A C := by
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  refine ⟨e₁.trans e₂, ?_⟩
  intro g x y hxy
  have := he₁ g x y hxy
  exact he₂ g (e₁ x) (e₁ y) this

lemma subEq_refl (A : Submodule ℂ V) : SubEquivalent ρ ρ A A :=
  ⟨LinearEquiv.refl ℂ A, fun g x y hxy => hxy⟩

/-- Key lemma: an irreducible `W ≤ A ⊔ S` (with `A` irreducible, `S` invariant) lies in `S` or
is equivalent to `A`. -/
lemma key_lemma {W A S : Submodule ℂ V} (hW : IsIrreducibleSub ρ W) (hA : IsIrreducibleSub ρ A)
    (hS : IsInvariant ρ S) (hle : W ≤ A ⊔ S) : W ≤ S ∨ SubEquivalent ρ ρ W A := by
  by_cases hWS : W ≤ S
  · exact Or.inl hWS
  right
  have hWS' : W ⊓ S = ⊥ := by
    rcases hW.2.2 (W ⊓ S) inf_le_left (inv_inf ρ hW.2.1 hS) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hWS
  have hAS' : A ⊓ S = ⊥ := by
    rcases hA.2.2 (A ⊓ S) inf_le_left (inv_inf ρ hA.2.1 hS) with h | h
    · exact h
    · exfalso
      apply hWS
      have : A ≤ S := h ▸ inf_le_right
      calc W ≤ A ⊔ S := hle
        _ ≤ S := sup_le this le_rfl
  set q := S.mkQ with hq
  set f : W →ₗ[ℂ] V ⧸ S := q ∘ₗ W.subtype with hf
  set g' : A →ₗ[ℂ] V ⧸ S := q ∘ₗ A.subtype with hg'
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : (w : V) ∈ S := by
      rw [hf, LinearMap.comp_apply, hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
      exact hw
    have : (w : V) ∈ W ⊓ S := ⟨w.2, hw'⟩
    rw [hWS'] at this
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp this)
  have hginj : Function.Injective g' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have ha' : (a : V) ∈ S := by
      rw [hg', LinearMap.comp_apply, hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
      exact ha
    have : (a : V) ∈ A ⊓ S := ⟨a.2, ha'⟩
    rw [hAS'] at this
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp this)
  -- the ranges coincide
  have hAWS : A ≤ W ⊔ S := by
    rcases hA.2.2 (A ⊓ (W ⊔ S)) inf_le_left (inv_inf ρ hA.2.1 (inv_sup ρ hW.2.1 hS)) with h | h
    · exfalso
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
      obtain ⟨a, haA, s, hsS, has⟩ := Submodule.mem_sup.mp (hle hwW)
      have ha : a ∈ A ⊓ (W ⊔ S) := by
        refine ⟨haA, ?_⟩
        have : a = w - s := by rw [← has]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hwW) (Submodule.mem_sup_right hsS)
      rw [h] at ha
      have ha0 : a = 0 := (Submodule.mem_bot ℂ).mp ha
      rw [ha0, zero_add] at has
      have : w ∈ W ⊓ S := ⟨hwW, has ▸ hsS⟩
      rw [hWS'] at this
      exact hw0 ((Submodule.mem_bot ℂ).mp this)
    · exact h ▸ inf_le_right
  have hrange : LinearMap.range f = LinearMap.range g' := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨a, haA, s, hsS, has⟩ := Submodule.mem_sup.mp (hle w.2)
      refine ⟨⟨a, haA⟩, ?_⟩
      simp only [hf, hg', LinearMap.comp_apply, Submodule.coe_subtype, hq, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have : a - (w : V) = -s := by rw [← has]; abel
      rw [this]
      exact S.neg_mem hsS
    · rintro _ ⟨a, rfl⟩
      obtain ⟨w, hwW, s, hsS, hws⟩ := Submodule.mem_sup.mp (hAWS a.2)
      refine ⟨⟨w, hwW⟩, ?_⟩
      simp only [hf, hg', LinearMap.comp_apply, Submodule.coe_subtype, hq, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have : w - (a : V) = -s := by rw [← hws]; abel
      rw [this]
      exact S.neg_mem hsS
  set e : W ≃ₗ[ℂ] A := (LinearEquiv.ofInjective f hfinj).trans
    ((LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective g' hginj).symm) with he
  have hkey : ∀ w : W, g' (e w) = f w := by
    intro w
    have h1 : ((LinearEquiv.ofInjective g' hginj (e w) : LinearMap.range g') : V ⧸ S) = g' (e w) := rfl
    have h2 : LinearEquiv.ofInjective g' hginj (e w) =
        LinearEquiv.ofEq _ _ hrange (LinearEquiv.ofInjective f hfinj w) := by
      rw [he]
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [← h1, h2]
    rfl
  refine ⟨e, ?_⟩
  intro g x y hxy
  set a : A := e x with ha
  set a' : A := ⟨ρ g (a : V), hA.2.1 g _ a.2⟩ with ha'
  -- `q a = q x`
  have hqa : q (a : V) = q (x : V) := hkey x
  have hqy : q ((e y : A) : V) = q (y : V) := hkey y
  have hdiff : (a : V) - (x : V) ∈ S := by
    rw [← Submodule.Quotient.eq]
    exact hqa
  have hρ : ρ g (a : V) - ρ g (x : V) ∈ S := by
    rw [← map_sub]
    exact hS g _ hdiff
  have hqa' : g' a' = g' (e y) := by
    simp only [hg', LinearMap.comp_apply, Submodule.coe_subtype, ha']
    rw [hqy, hxy, hq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hρ
  have := hginj hqa'
  rw [← this]

lemma biSup_eq_sSup (s : Finset (Submodule ℂ V)) :
    (⨆ A ∈ s, A) = sSup (↑s : Set (Submodule ℂ V)) := by
  rw [sSup_eq_iSup]
  rfl

lemma inv_biSup (s : Finset (Submodule ℂ V)) (h : ∀ A ∈ s, IsInvariant ρ A) :
    IsInvariant ρ (⨆ A ∈ s, A) := by
  rw [biSup_eq_sSup]
  exact inv_sSup ρ (fun A hA => h A hA)

lemma key_lemma_finset {W : Submodule ℂ V} (hW : IsIrreducibleSub ρ W)
    (s : Finset (Submodule ℂ V)) (hs : ∀ A ∈ s, IsIrreducibleSub ρ A) (hle : W ≤ ⨆ A ∈ s, A) :
    ∃ A ∈ s, SubEquivalent ρ ρ W A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hle
    exact hW.1 hle
  | insert a s ha ih =>
    rw [Finset.iSup_insert] at hle
    have hsinv : IsInvariant ρ (⨆ A ∈ s, A) :=
      inv_biSup ρ s (fun A hA => (hs A (Finset.mem_insert_of_mem hA)).2.1)
    rcases key_lemma ρ hW (hs a (Finset.mem_insert_self a s)) hsinv hle with h | h
    · obtain ⟨A, hA, hWA⟩ := ih (fun A hA => hs A (Finset.mem_insert_of_mem hA)) h
      exact ⟨A, Finset.mem_insert_of_mem hA, hWA⟩
    · exact ⟨a, Finset.mem_insert_self a s, h⟩

lemma exists_irreducible_le {J : Submodule ℂ V} (hJ : IsInvariant ρ J) (hJ0 : J ≠ ⊥)
    [FiniteDimensional ℂ J] : ∃ W ≤ J, IsIrreducibleSub ρ W := by
  classical
  have hP : ∃ n : ℕ, ∃ W : Submodule ℂ V, W ≤ J ∧ W ≠ ⊥ ∧ IsInvariant ρ W ∧
      Module.finrank ℂ W = n := ⟨_, J, le_rfl, hJ0, hJ, rfl⟩
  obtain ⟨W, hWJ, hW0, hWinv, hWn⟩ := Nat.find_spec hP
  refine ⟨W, hWJ, hW0, hWinv, ?_⟩
  intro W' hW'W hW'inv
  by_cases hW'0 : W' = ⊥
  · exact Or.inl hW'0
  · right
    haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWJ
    have hmin := Nat.find_min' hP ⟨W', le_trans hW'W hWJ, hW'0, hW'inv, rfl⟩
    rw [← hWn] at hmin
    exact Submodule.eq_of_le_of_finrank_le hW'W hmin

lemma image_irreducible (T : V →ₗ[ℂ] V) (hT : ∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T) {A : Submodule ℂ V}
    (hA : IsIrreducibleSub ρ A) :
    A.map T = ⊥ ∨ (IsIrreducibleSub ρ (A.map T) ∧ SubEquivalent ρ ρ (A.map T) A) := by
  have hTx : ∀ g x, T (ρ g x) = ρ g (T x) := fun g x => congrArg (fun f => f x) (hT g)
  have hkerinv : IsInvariant ρ (LinearMap.ker T) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hTx, hx, map_zero]
  rcases hA.2.2 (A ⊓ LinearMap.ker T) inf_le_left (inv_inf ρ hA.2.1 hkerinv) with h | h
  · right
    have hinj : Function.Injective (T ∘ₗ A.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have : (a : V) ∈ A ⊓ LinearMap.ker T := ⟨a.2, ha⟩
      rw [h] at this
      exact Subtype.ext ((Submodule.mem_bot ℂ).mp this)
    have hmapinv : IsInvariant ρ (A.map T) := by
      rintro g _ ⟨a, ha, rfl⟩
      exact ⟨ρ g a, hA.2.1 g a ha, hTx g a⟩
    have hrange : LinearMap.range (T ∘ₗ A.subtype) = A.map T := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    refine ⟨⟨?_, hmapinv, ?_⟩, ?_⟩
    · intro h0
      obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
      have : T a ∈ A.map T := ⟨a, haA, rfl⟩
      rw [h0] at this
      have h1 : (T ∘ₗ A.subtype) ⟨a, haA⟩ = (T ∘ₗ A.subtype) 0 := by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_zero]
        exact (Submodule.mem_bot ℂ).mp this
      exact ha0 (congrArg Subtype.val (hinj h1))
    · intro B hB hBinv
      have hcinv : IsInvariant ρ (A ⊓ B.comap T) := by
        refine inv_inf ρ hA.2.1 ?_
        intro g x hx
        rw [Submodule.mem_comap] at hx ⊢
        rw [hTx]
        exact hBinv g _ hx
      rcases hA.2.2 (A ⊓ B.comap T) inf_le_left hcinv with h2 | h2
      · left
        rw [eq_bot_iff]
        intro b hb
        obtain ⟨a, haA, rfl⟩ := hB hb
        have : a ∈ A ⊓ B.comap T := ⟨haA, hb⟩
        rw [h2] at this
        rw [(Submodule.mem_bot ℂ).mp this, map_zero]
        exact Submodule.zero_mem _
      · right
        apply le_antisymm hB
        rintro _ ⟨a, haA, rfl⟩
        have : a ∈ A ⊓ B.comap T := by rw [h2]; exact haA
        exact this.2
    · apply subEq_symm ρ hA.2.1
      set e : A ≃ₗ[ℂ] A.map T := (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)
        with he
      refine ⟨e, ?_⟩
      intro g x y hxy
      show T (y : V) = ρ g (T (x : V))
      rw [hxy, hTx]
  · left
    rw [eq_bot_iff]
    rintro _ ⟨a, haA, rfl⟩
    have : a ∈ A ⊓ LinearMap.ker T := by rw [h]; exact haA
    rw [(LinearMap.mem_ker).mp this.2]
    exact Submodule.zero_mem _

lemma fd_biSup (s : Finset (Submodule ℂ V)) (h : ∀ A ∈ s, FiniteDimensional ℂ A) :
    FiniteDimensional ℂ (⨆ A ∈ s, A : Submodule ℂ V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ A ∈ (∅ : Finset (Submodule ℂ V)), A) = ⊥ by simp]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    haveI := h a (Finset.mem_insert_self a s)
    haveI := ih (fun A hA => h A (Finset.mem_insert_of_mem hA))
    infer_instance

/-- Disjointness of isotypic components, assuming irreducibles are finite-dimensional. -/
lemma isotypic_disjoint (hfd : ∀ W : Submodule ℂ V, IsIrreducibleSub ρ W → FiniteDimensional ℂ W)
    (V₀ : Submodule ℂ V) :
    Disjoint (isotypic ρ V₀)
      (sSup {I : Submodule ℂ V | ∃ V₁ : Submodule ℂ V, IsIrreducibleSub ρ V₁ ∧
        ¬ SubEquivalent ρ ρ V₁ V₀ ∧ I = isotypic ρ V₁}) := by
  classical
  set B' : Set (Submodule ℂ V) := {W | IsIrreducibleSub ρ W ∧ ¬ SubEquivalent ρ ρ W V₀} with hB'
  have hle : sSup {I : Submodule ℂ V | ∃ V₁ : Submodule ℂ V, IsIrreducibleSub ρ V₁ ∧
      ¬ SubEquivalent ρ ρ V₁ V₀ ∧ I = isotypic ρ V₁} ≤ sSup B' := by
    apply sSup_le
    rintro I ⟨V₁, hV₁, hne, rfl⟩
    apply sSup_le
    rintro V₂ ⟨hV₂, h21⟩
    apply le_sSup
    refine ⟨hV₂, fun h20 => hne ?_⟩
    exact subEq_trans ρ (subEq_symm ρ hV₂.2.1 h21) h20
  refine Disjoint.mono_right hle ?_
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  by_contra hx0
  rw [Submodule.mem_bot] at hx0
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx.1
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx.2
  set J := (⨆ A ∈ s, A) ⊓ (⨆ B ∈ t, B) with hJ
  have hsI : ∀ A ∈ s, IsIrreducibleSub ρ A := fun A hA => (hs hA).1
  have htI : ∀ B ∈ t, IsIrreducibleSub ρ B := fun B hB => (ht hB).1
  have hJinv : IsInvariant ρ J :=
    inv_inf ρ (inv_biSup ρ s (fun A hA => (hsI A hA).2.1)) (inv_biSup ρ t (fun B hB => (htI B hB).2.1))
  have hJ0 : J ≠ ⊥ := by
    intro h
    have : x ∈ J := ⟨hxs, hxt⟩
    rw [h, Submodule.mem_bot] at this
    exact hx0 this
  haveI : FiniteDimensional ℂ (⨆ A ∈ s, A : Submodule ℂ V) :=
    fd_biSup s (fun A hA => hfd A (hsI A hA))
  haveI : FiniteDimensional ℂ J := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨W, hWJ, hW⟩ := exists_irreducible_le ρ hJinv hJ0
  obtain ⟨A, hA, hWA⟩ := key_lemma_finset ρ hW s hsI (le_trans hWJ inf_le_left)
  obtain ⟨B, hB, hWB⟩ := key_lemma_finset ρ hW t htI (le_trans hWJ inf_le_right)
  have hWV₀ : SubEquivalent ρ ρ W V₀ := subEq_trans ρ hWA (hs hA).2
  have hBV₀ : SubEquivalent ρ ρ B V₀ := subEq_trans ρ (subEq_symm ρ hW.2.1 hWB) hWV₀
  exact (ht hB).2 hBV₀

lemma isotypic_preserved (T : V →ₗ[ℂ] V) (hT : ∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T) (V₀ : Submodule ℂ V)
    (X : V) (hX : X ∈ isotypic ρ V₀) : T X ∈ isotypic ρ V₀ := by
  have : isotypic ρ V₀ ≤ (isotypic ρ V₀).comap T := by
    apply sSup_le
    rintro A ⟨hA, hAV₀⟩
    rw [← Submodule.map_le_iff_le_comap]
    rcases image_irreducible ρ T hT hA with h | ⟨hirr, heq⟩
    · rw [h]
      exact bot_le
    · exact le_sSup ⟨hirr, subEq_trans ρ heq hAV₀⟩
  exact this hX

end RepGen

/-! ### Finite-dimensionality of irreducibles in `𝒲` -/

/-- Elements supported in degrees `≤ N`. -/
def lowDeg (m N : ℕ) : Submodule ℂ (OpSpace m) where
  carrier := {x | ∀ n, N < n → x n = 0}
  add_mem' := by
    intro x y hx hy n hn
    rw [DirectSum.add_apply, hx n hn, hy n hn, add_zero]
  zero_mem' := by
    intro n _
    rfl
  smul_mem' := by
    intro c x hx n hn
    rw [DirectSum.smul_apply, hx n hn, smul_zero]

lemma lowDeg_inv (N : ℕ) : IsInvariant (omegaUW m) (lowDeg m N) := by
  intro U x hx n hn
  simp only [omegaUW]
  rw [omega_apply, hx n hn, map_zero]

lemma lowDeg_fd (N : ℕ) : FiniteDimensional ℂ (lowDeg m N) := by
  classical
  have hle : lowDeg m N ≤ ⨆ (k : Fin (N + 1)), LinearMap.range (lofW m k) := by
    intro x hx
    rw [← DirectSum.sum_support_of x]
    apply Submodule.sum_mem
    intro n hn
    have hn' : n ≤ N := by
      by_contra h
      push Not at h
      rw [DFinsupp.mem_support_iff] at hn
      exact hn (hx n h)
    have : DirectSum.of (fun n => Op m n) n (x n) ∈ LinearMap.range (lofW m (⟨n, by omega⟩ : Fin (N + 1))) :=
      ⟨x n, rfl⟩
    exact Submodule.mem_iSup_of_mem (⟨n, by omega⟩ : Fin (N + 1)) this
  exact Submodule.finiteDimensional_of_le hle

lemma part4 (W : Submodule ℂ (OpSpace m)) (hW : IsIrreducibleSub (omegaUW m) W) :
    FiniteDimensional ℂ W := by
  classical
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  set N := v.support.sup id with hN
  have hvN : v ∈ lowDeg m N := by
    intro n hn
    by_contra h
    have : n ∈ v.support := DFinsupp.mem_support_iff.mpr h
    have := Finset.le_sup (f := id) this
    simp only [id] at this
    omega
  rcases hW.2.2 (W ⊓ lowDeg m N) inf_le_left (inv_inf _ hW.2.1 (lowDeg_inv N)) with h | h
  · exfalso
    have : v ∈ W ⊓ lowDeg m N := ⟨hvW, hvN⟩
    rw [h, Submodule.mem_bot] at this
    exact hv0 this
  · haveI := lowDeg_fd (m := m) N
    have : W ≤ lowDeg m N := h ▸ inf_le_right
    exact Submodule.finiteDimensional_of_le this

/-! ### Complete reducibility -/

section Transport

variable {G : Type*} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

lemma transport_irreducible (ρ₁ : G → Module.End ℂ V₁) (ρ₂ : G → Module.End ℂ V₂)
    (Φ : V₁ →ₗ[ℂ] V₂) (hinj : Function.Injective Φ) (hΦ : ∀ g x, Φ (ρ₁ g x) = ρ₂ g (Φ x))
    {F : Submodule ℂ V₁} (hF : IsIrreducibleSub ρ₁ F) : IsIrreducibleSub ρ₂ (F.map Φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨a, haF, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF.1
    have : Φ a ∈ F.map Φ := ⟨a, haF, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact ha0 (hinj (by rw [this, map_zero]))
  · rintro g _ ⟨a, ha, rfl⟩
    exact ⟨ρ₁ g a, hF.2.1 g a ha, hΦ g a⟩
  · intro B hB hBinv
    have hcinv : IsInvariant ρ₁ (F ⊓ B.comap Φ) := by
      intro g x hx
      refine ⟨hF.2.1 g x hx.1, ?_⟩
      show Φ (ρ₁ g x) ∈ B
      rw [hΦ]
      exact hBinv g _ hx.2
    rcases hF.2.2 (F ⊓ B.comap Φ) inf_le_left hcinv with h2 | h2
    · left
      rw [eq_bot_iff]
      intro b hb
      obtain ⟨a, haF, rfl⟩ := hB hb
      have : a ∈ F ⊓ B.comap Φ := ⟨haF, hb⟩
      rw [h2, Submodule.mem_bot] at this
      rw [this, map_zero]
      exact Submodule.zero_mem _
    · right
      apply le_antisymm hB
      rintro _ ⟨a, haF, rfl⟩
      have : a ∈ F ⊓ B.comap Φ := by rw [h2]; exact haF
      exact this.2

end Transport

section Decomp

variable {G : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] (ρ : G → Module.End ℂ H)

lemma decomp (horth : ∀ F : Submodule ℂ H, IsInvariant ρ F → IsInvariant ρ Fᗮ) :
    ∀ E : Submodule ℂ H, IsInvariant ρ E → E ≤ sSup {F | IsIrreducibleSub ρ F} := by
  intro E
  induction h : Module.finrank ℂ E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro hE
    by_cases hE0 : E = ⊥
    · rw [hE0]; exact bot_le
    obtain ⟨W, hWE, hW⟩ := exists_irreducible_le ρ hE hE0
    set E' := Wᗮ ⊓ E with hE'
    have hE'inv : IsInvariant ρ E' := inv_inf ρ (horth W hW.2.1) hE
    have hsup : W ⊔ E' = E := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWE
    have hinf : W ⊓ E' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : x ∈ W ⊓ Wᗮ := ⟨hx.1, hx.2.1⟩
      rw [Submodule.inf_orthogonal_eq_bot] at this
      exact this
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq W E'
    rw [hsup, hinf, finrank_bot, add_zero] at hrank
    have hWpos : 0 < Module.finrank ℂ W :=
      Nat.pos_of_ne_zero (fun h0 => hW.1 (Submodule.finrank_eq_zero.mp h0))
    have hlt : Module.finrank ℂ E' < n := by omega
    have h1 := ih _ hlt E' rfl hE'inv
    rw [← hsup]
    exact sup_le (le_sSup hW) h1

end Decomp

/-- The sector representation transported to `ℓ²(Φ × Φ)` by `hsEquiv`. -/
noncomputable def rhoH (m n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (Cfg m n × Cfg m n)) :=
  (hsEquiv m n).toLinearMap ∘ₗ omegaU m n U ∘ₗ (hsEquiv m n).symm.toLinearMap

lemma rhoH_apply (n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (x : EuclideanSpace ℂ (Cfg m n × Cfg m n)) :
    rhoH m n U x = hsEquiv m n (omegaU m n U ((hsEquiv m n).symm x)) := rfl

lemma rhoH_inner (n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (x y : EuclideanSpace ℂ (Cfg m n × Cfg m n)) :
    inner ℂ (rhoH m n U x) (rhoH m n U y) = inner ℂ x y := by
  rw [rhoH_apply, rhoH_apply, part2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma rhoH_inv (n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (x : EuclideanSpace ℂ (Cfg m n × Cfg m n)) :
    rhoH m n U (rhoH m n U⁻¹ x) = x := by
  rw [rhoH_apply, rhoH_apply, LinearEquiv.symm_apply_apply]
  simp only [omegaU]
  rw [← omegaN_mul]
  have : ((U : Matrix (Fin m) (Fin m) ℂ) * ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    have h := congrArg Subtype.val (mul_inv_cancel U)
    simpa using h
  rw [this, omegaN_one, LinearEquiv.apply_symm_apply]

lemma rhoH_orth (n : ℕ) (F : Submodule ℂ (EuclideanSpace ℂ (Cfg m n × Cfg m n)))
    (hF : IsInvariant (rhoH m n) F) : IsInvariant (rhoH m n) Fᗮ := by
  intro U x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro f hf
  have h1 := hx (rhoH m n U⁻¹ f) (hF U⁻¹ f hf)
  rw [← rhoH_inner n U, rhoH_inv] at h1
  exact h1

noncomputable def PhiN (m n : ℕ) : EuclideanSpace ℂ (Cfg m n × Cfg m n) →ₗ[ℂ] OpSpace m :=
  lofW m n ∘ₗ (hsEquiv m n).symm.toLinearMap

lemma PhiN_inj (n : ℕ) : Function.Injective (PhiN m n) := by
  intro x y h
  simp only [PhiN, LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  have := DirectSum.of_injective (β := fun n => Op m n) n h
  exact (hsEquiv m n).symm.injective this

lemma PhiN_intertwine (n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (x : EuclideanSpace ℂ (Cfg m n × Cfg m n)) :
    PhiN m n (rhoH m n U x) = omegaUW m U (PhiN m n x) := by
  simp only [PhiN, LinearMap.comp_apply, LinearEquiv.coe_coe, rhoH_apply, LinearEquiv.symm_apply_apply,
    omegaUW, omegaU]
  rw [omega_lof]

lemma part5 : sSup {V : Submodule ℂ (OpSpace m) | IsIrreducibleSub (omegaUW m) V} = ⊤ := by
  classical
  rw [eq_top_iff]
  have hsector : ∀ n (X : Op m n), lofW m n X ∈ sSup {V : Submodule ℂ (OpSpace m) | IsIrreducibleSub (omegaUW m) V} := by
    intro n X
    have hdec := decomp (rhoH m n) (rhoH_orth n) ⊤ (fun _ _ _ => Submodule.mem_top)
    have hmem : hsEquiv m n X ∈ sSup {F | IsIrreducibleSub (rhoH m n) F} := hdec Submodule.mem_top
    have hmap : (sSup {F | IsIrreducibleSub (rhoH m n) F}).map (PhiN m n) ≤
        sSup {V : Submodule ℂ (OpSpace m) | IsIrreducibleSub (omegaUW m) V} := by
      rw [Submodule.map_le_iff_le_comap]
      apply sSup_le
      intro F hF
      rw [← Submodule.map_le_iff_le_comap]
      exact le_sSup (transport_irreducible (rhoH m n) (omegaUW m) (PhiN m n) (PhiN_inj n)
        (PhiN_intertwine n) hF)
    have : PhiN m n (hsEquiv m n X) = lofW m n X := by
      simp only [PhiN, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← this]
    exact hmap ⟨_, hmem, rfl⟩
  intro x _
  rw [← DirectSum.sum_support_of x]
  apply Submodule.sum_mem
  intro n _
  exact hsector n (x n)

end T2BAux

theorem solution (m : ℕ) :
    -- ω is a unitary representation of U(m)
    (omegaUW m 1 = 1 ∧
      ∀ U V : Matrix.unitaryGroup (Fin m) ℂ, omegaUW m (U * V) = omegaUW m U * omegaUW m V) ∧
    (∀ (U : Matrix.unitaryGroup (Fin m) ℂ) (n : ℕ) (X Y : Op m n),
      inner ℂ (hsEquiv m n (omegaU m n U X)) (hsEquiv m n (omegaU m n U Y)) =
        inner ℂ (hsEquiv m n X) (hsEquiv m n Y)) ∧
    -- the U(m) and 𝔰𝔩₂ actions commute
    (∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      omegaUW m U * Lop m = Lop m * omegaUW m U ∧
      omegaUW m U * Rop m = Rop m * omegaUW m U ∧
      omegaUW m U * Hop m = Hop m * omegaUW m U) ∧
    -- the isotypic decomposition 𝒲 ≃ ⊕_ν V_ν ⊗ M_ν
    (∀ V : Submodule ℂ (OpSpace m), IsIrreducibleSub (omegaUW m) V → FiniteDimensional ℂ V) ∧
    sSup {V : Submodule ℂ (OpSpace m) | IsIrreducibleSub (omegaUW m) V} = ⊤ ∧
    (∀ V₀ : Submodule ℂ (OpSpace m), IsIrreducibleSub (omegaUW m) V₀ →
      Disjoint (isotypic (omegaUW m) V₀)
        (sSup {I : Submodule ℂ (OpSpace m) | ∃ V₁ : Submodule ℂ (OpSpace m),
          IsIrreducibleSub (omegaUW m) V₁ ∧ ¬ SubEquivalent (omegaUW m) (omegaUW m) V₁ V₀ ∧
          I = isotypic (omegaUW m) V₁})) ∧
    -- each isotypic component is invariant under the 𝔰𝔩₂ action
    (∀ V₀ : Submodule ℂ (OpSpace m), IsIrreducibleSub (omegaUW m) V₀ →
      ∀ X ∈ isotypic (omegaUW m) V₀,
        Lop m X ∈ isotypic (omegaUW m) V₀ ∧ Rop m X ∈ isotypic (omegaUW m) V₀ ∧
          Hop m X ∈ isotypic (omegaUW m) V₀) := by

  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show omega m ((1 : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1
    rw [show ((1 : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 from rfl]
    exact T2BAux.omega_one
  · intro U V
    show omega m ((U * V : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
      omega m (U : Matrix (Fin m) (Fin m) ℂ) * omega m (V : Matrix (Fin m) (Fin m) ℂ)
    rw [show ((U * V : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
      (U : Matrix (Fin m) (Fin m) ℂ) * (V : Matrix (Fin m) (Fin m) ℂ) from rfl]
    exact T2BAux.omega_mul _ _
  · intro U n X Y
    exact T2BAux.part2 U n X Y
  · intro U
    exact ⟨T2BAux.part3L U, T2BAux.part3R U, T2BAux.part3H U⟩
  · intro V hV
    exact T2BAux.part4 V hV
  · exact T2BAux.part5
  · intro V₀ _
    exact T2BAux.isotypic_disjoint (omegaUW m) T2BAux.part4 V₀
  · intro V₀ _ X hX
    refine ⟨?_, ?_, ?_⟩
    · exact T2BAux.isotypic_preserved (omegaUW m) (Lop m) (fun U => (T2BAux.part3L U).symm) V₀ X hX
    · exact T2BAux.isotypic_preserved (omegaUW m) (Rop m) (fun U => (T2BAux.part3R U).symm) V₀ X hX
    · exact T2BAux.isotypic_preserved (omegaUW m) (Hop m) (fun U => (T2BAux.part3H U).symm) V₀ X hX
