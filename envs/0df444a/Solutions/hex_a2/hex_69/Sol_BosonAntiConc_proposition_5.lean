-- Prove2me | solution 1 for BosonAntiConc.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:58:31.555883+00:00
-- url     : https://prove2.me/submissions/4b95f1ce-003b-4966-9232-e6272cc20413

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace P2M_a2692cc8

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

theorem lemma3 (m k : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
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

lemma hsEquiv_apply (m n : ℕ) (X : Op m n) (p : Cfg m n × Cfg m n) :
    (hsEquiv m n X).ofLp p = X p.1 p.2 := rfl

lemma hs_inner (m n : ℕ) (X Y : Op m n) :
    inner ℂ (hsEquiv m n X) (hsEquiv m n Y) = (Xᴴ * Y).trace := by
  rw [PiLp.inner_apply]
  simp only [hsEquiv_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.inner_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

lemma adj (m k : ℕ) (A : Op m k) (B : Op m (k + 1)) :
    (Aᴴ * lowerMap m k B).trace = ((raiseMap m k A)ᴴ * B).trace := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem part1 (m k : ℕ) :
    (LinearMap.ker (lowerMap m k)).map (hsEquiv m (k + 1)).toLinearMap =
      ((LinearMap.range (raiseMap m k)).map (hsEquiv m (k + 1)).toLinearMap)ᗮ := by
  ext y
  rw [Submodule.mem_map, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨X, hX, rfl⟩ u hu
    rw [Submodule.mem_map] at hu
    obtain ⟨Z, ⟨A, rfl⟩, rfl⟩ := hu
    rw [LinearMap.mem_ker] at hX
    simp only [LinearEquiv.coe_coe]
    rw [hs_inner, ← adj, hX, Matrix.mul_zero, Matrix.trace_zero]
  · intro h
    refine ⟨(hsEquiv m (k+1)).symm y, ?_, by simp⟩
    rw [LinearMap.mem_ker]
    set X := (hsEquiv m (k+1)).symm y with hXdef
    have hy : y = hsEquiv m (k+1) X := by simp [hXdef]
    have h1 : inner ℂ (hsEquiv m k (lowerMap m k X)) (hsEquiv m k (lowerMap m k X)) = 0 := by
      rw [hs_inner, adj, ← hs_inner, ← hy]
      apply h
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    rw [inner_self_eq_zero] at h1
    exact (hsEquiv m k).injective (h1.trans (map_zero _).symm)

end P2M_a2692cc8

theorem solution (m k : ℕ) :
    (LinearMap.ker (lowerMap m k)).map (hsEquiv m (k + 1)).toLinearMap =
      ((LinearMap.range (raiseMap m k)).map (hsEquiv m (k + 1)).toLinearMap)ᗮ ∧
    IsCompl (LinearMap.ker (lowerMap m k)) (LinearMap.range (raiseMap m k)) ∧
    IsInvariant (omegaU m (k + 1)) (LinearMap.ker (lowerMap m k)) ∧
    IsInvariant (omegaU m (k + 1)) (LinearMap.range (raiseMap m k)) := by
  refine ⟨P2M_a2692cc8.part1 m k, ?_, ?_, ?_⟩
  · have hc : IsCompl ((LinearMap.ker (lowerMap m k)).map (hsEquiv m (k + 1)).toLinearMap)
        ((LinearMap.range (raiseMap m k)).map (hsEquiv m (k + 1)).toLinearMap) := by
      rw [P2M_a2692cc8.part1 m k]
      exact (Submodule.isCompl_orthogonal _).symm
    exact (Submodule.orderIsoMapComap (hsEquiv m (k + 1))).isCompl_iff.mpr hc
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun (P2M_a2692cc8.lemma3 m k g).1 x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  · rintro g x ⟨y, rfl⟩
    exact ⟨omegaU m k g y, by
      have := LinearMap.congr_fun (P2M_a2692cc8.lemma3 m k g).2 y
      simpa only [LinearMap.comp_apply] using this⟩
