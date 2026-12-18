-- Prove2me | solution 1 for MittenQLDPC.kunneth_collapse
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:54:36.71199+00:00
-- url     : https://prove2.me/submissions/ddc07bea-2cca-456c-8408-3b6051a08301

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis
import Definitions.hex_66.hex_80.Def_MittenQLDPC_KunnethComplex
import Theorems.hex_96.hex_4d.Thm_MittenQLDPC_lemma_1
import Theorems.hex_6a.hex_79.Thm_MittenQLDPC_proposition_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace MagicPortProof

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma GA_add_self (a : GA G) : a + a = 0 := by
  ext g
  simp [zmod2_add_self]

lemma GA_eq_of_add_eq_zero {a b : GA G} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, GA_add_self, add_zero, zero_add] at this
  exact this

lemma star_coeff (b : GA G) (x : G) : (star b).coeff x = b.coeff x⁻¹ := by
  show (MonoidAlgebra.mapDomain (fun g : G => g⁻¹) b).coeff x = b.coeff x⁻¹
  unfold MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [show x = (x⁻¹)⁻¹ by simp]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma mul_coeff (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

lemma ofBin_coeff (f : G → ZMod 2) (g : G) : (ofBin f).coeff g = f g := by
  simp [ofBin]

lemma star_one' : star (1 : GA G) = 1 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 1 = 1
  rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, inv_one]

lemma star_zero' : star (0 : GA G) = 0 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 0 = 0
  ext g
  simp [MonoidAlgebra.mapDomain]

lemma right_cancel_b {b : GA G} (hb : IsUnit (Rrep b)) {z : GA G} (hz : z * b = 0) : z = 0 := by
  have hv : (fun h => z.coeff h) ᵥ* Rrep b = 0 := by
    funext g
    have := congrArg (fun p : GA G => p.coeff g) hz
    simp only [mul_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [vecMul, dotProduct, Rrep, Pi.zero_apply]
    exact this
  obtain ⟨u, hu⟩ := hb
  have : (fun h => z.coeff h) = 0 := by
    have e : (fun h => z.coeff h) = ((fun h => z.coeff h) ᵥ* Rrep b) ᵥ* (↑u⁻¹ : Matrix G G (ZMod 2)) := by
      rw [vecMul_vecMul, ← hu, Units.mul_inv, vecMul_one]
    rw [e, hv, zero_vecMul]
  ext g
  have := congrFun this g
  simpa using this

/-- `ℕ`-indexed extension (by zero) of a matrix with `Fin k` rows. -/
def ext {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (c : n) : GA G :=
  if h : m < k then M ⟨m, h⟩ c else 0

lemma ext_fin {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (i : Fin k) (c : n) :
    ext M i.val c = M i c := by
  simp [ext, i.isLt]

lemma ext_ge {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (hm : k ≤ m) (c : n) :
    ext M m c = 0 := by
  simp [ext, not_lt.mpr hm]

lemma repMat_mul {d : ℕ} {n : Type*} (V : Matrix (Fin d) n (GA G)) (k : Fin (d - 1)) (c : n) :
    ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V) k c =
      ext V k.val c + ext V (k.val + 1) c := by
  have hk := k.isLt
  rw [mul_apply]
  have e : ∀ i : Fin d, repMat (G := G) d k i * V i c =
      (if i.val = k.val then ext V i.val c else 0) +
      (if i.val = k.val + 1 then ext V i.val c else 0) := by
    intro i
    rw [ext_fin]
    simp only [repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i.val = k.val + 1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = k.val then ext V m c else 0) d,
    Fin.sum_univ_eq_sum_range (fun m => if m = k.val + 1 then ext V m c else 0) d]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h1 : k.val ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have h2 : k.val + 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  simp [h1, h2]

lemma conjT_repMat_mul {d : ℕ} {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G)) (i : Fin d)
    (c : n) :
    (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c =
      ext M i.val c + (if 0 < i.val then ext M (i.val - 1) c else 0) := by
  have hi := i.isLt
  rw [mul_apply]
  have e : ∀ k : Fin (d - 1), conjT (repMat (G := G) d) i k * M k c =
      (if k.val = i.val then ext M k.val c else 0) +
      (if k.val + 1 = i.val then ext M k.val c else 0) := by
    intro k
    rw [ext_fin]
    simp only [conjT, repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      have h3 : ¬ k.val + 1 = i.val := by omega
      have h4 : k.val = i.val := h1.symm
      rw [if_pos (Or.inl h1), if_pos h4, if_neg h3, star_one', one_mul, add_zero]
    · by_cases h2 : i.val = k.val + 1
      · have h3 : k.val + 1 = i.val := h2.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        rw [if_pos (Or.inr h2), if_neg h4, if_pos h3, star_one', one_mul, zero_add]
      · have h3 : ¬ k.val + 1 = i.val := fun h => h2 h.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        have h5 : ¬ (i.val = k.val ∨ i.val = k.val + 1) := by omega
        rw [if_neg h5, if_neg h4, if_neg h3, star_zero', zero_mul, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = i.val then ext M m c else 0) (d - 1),
    Fin.sum_univ_eq_sum_range (fun m => if m + 1 = i.val then ext M m c else 0) (d - 1)]
  rw [Finset.sum_ite_eq']
  congr 1
  · split_ifs with h
    · rfl
    · rw [ext_ge M _ (by simpa using h)]
  · by_cases h0 : 0 < i.val
    · have e2 : ∀ m ∈ Finset.range (d - 1), (if m + 1 = i.val then ext M m c else 0) =
          (if m = i.val - 1 then ext M m c else 0) := by
        intro m _
        by_cases hm : m = i.val - 1
        · have : m + 1 = i.val := by omega
          rw [if_pos this, if_pos hm]
        · have : ¬ m + 1 = i.val := by omega
          rw [if_neg this, if_neg hm]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
      have : i.val - 1 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
      simp [this, h0]
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro m _
      have : ¬ m + 1 = i.val := by omega
      simp [this]

lemma sum_ext_range {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (c : n) (N : ℕ)
    (hN : k ≤ N) : ∑ m ∈ Finset.range N, ext M m c = ∑ m ∈ Finset.range k, ext M m c := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    by_cases h : k ≤ N
    · rw [Finset.sum_range_succ, ih h, ext_ge M N h, add_zero]
    · have : k = N + 1 := by omega
      subst this
      rfl

lemma colsum_conjT_repMat {d : ℕ} (hd : 1 ≤ d) {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G))
    (c : n) : ∑ i : Fin d, (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c = 0 := by
  simp only [conjT_repMat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun m => ext M m c + if 0 < m then ext M (m - 1) c else 0) d,
    Finset.sum_add_distrib]
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  rw [Finset.sum_range_succ' (fun m => if 0 < m then ext M (m - 1) c else 0)]
  simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
  rw [sum_ext_range M c (n' + 1) (by omega)]
  have : n' + 1 - 1 = n' := by omega
  simp only [this]
  exact GA_add_self _

lemma qvec_inl {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (i : Fin d) (j : Fin 2) (g : G) : qvec V U (Sum.inl ((i, j), g)) = (V i j).coeff g := rfl

lemma qvec_inr {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (k : Fin (d - 1)) (l : Fin 1) (g : G) : qvec V U (Sum.inr ((k, l), g)) = (U k l).coeff g := rfl

lemma mul_row2 {r : ℕ} (T : Matrix (Fin r) (Fin 1) (GA G)) (b₀ b₁ : GA G) (m : Fin r) (j : Fin 2) :
    (T * row2 b₀ b₁) m j = T m 0 * ![b₀, b₁] j := by
  rw [mul_apply, Fin.sum_univ_one]
  rfl

lemma ext_coeff_ne {a : GA G} (h : a ≠ 0) : ∃ g, a.coeff g ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  ext g
  simp [hc g]


section L7
variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]

lemma mul_coeff_right (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

lemma coeff_fsum' {ι : Type*} (t : Finset ι) (f : ι → GA G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

lemma one_mat_coeff {n : Type*} [DecidableEq n] (j j' : n) (x : GA G) (g : G) :
    (x * (1 : Matrix n n (GA G)) j j').coeff g = if j = j' then x.coeff g else 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma one_mat_coeff' {n : Type*} [DecidableEq n] (j j' : n) (x : GA G) (g : G) :
    ((1 : Matrix n n (GA G)) j j' * x).coeff g = if j = j' then x.coeff g else 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma L7_HX_mulVec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHX A B *ᵥ qvec V U = bvec (vecM (A * V + U * B)) := by
  funext p
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [lpHX, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, qvec, Sum.elim_inl, Sum.elim_inr, matL, matR, bvec, vecM,
    Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, coeff_fsum']
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [Finset.sum_eq_single j]
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff, if_neg (Ne.symm hj'), zero_mul]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff', if_neg (Ne.symm hi'), zero_mul]
    · simp

lemma L7_HZ_mulVec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHZ A B *ᵥ qvec V U = bvec (vecM (V * conjT B + conjT A * U)) := by
  funext p
  obtain ⟨⟨i, l⟩, h⟩ := p
  simp only [lpHZ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, qvec, Sum.elim_inl, Sum.elim_inr, matL, matR, bvec, vecM,
    Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, coeff_fsum']
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff', if_neg (Ne.symm hi'), zero_mul]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single l]
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      try simp only [conjT]
    · intro l' _ hl'
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff, if_neg (Ne.symm hl'), zero_mul]
    · simp

lemma L7_vecMul_HX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) (S : Matrix m₁ n₂ (GA G)) :
    bvec (vecM S) ᵥ* lpHX A B = qvec (conjT A * S) (S * conjT B) := by
  funext q
  rcases q with ⟨⟨i', j'⟩, g⟩ | ⟨⟨i', l⟩, g⟩
  · simp only [lpHX, vecMul, dotProduct, Matrix.fromCols_apply_inl, qvec, Sum.elim_inl, matL,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single j']
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff, if_neg hj, mul_zero]
    · simp
  · simp only [lpHX, vecMul, dotProduct, Matrix.fromCols_apply_inr, qvec, Sum.elim_inr, matR,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      try simp only [conjT]
      try rw [mul_comm]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff', if_neg hi, mul_zero]
    · simp

lemma L7_vecMul_HZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) (T : Matrix n₁ m₂ (GA G)) :
    bvec (vecM T) ᵥ* lpHZ A B = qvec (T * B) (A * T) := by
  funext q
  rcases q with ⟨⟨i', j⟩, g⟩ | ⟨⟨k, l'⟩, g⟩
  · simp only [lpHZ, vecMul, dotProduct, Matrix.fromCols_apply_inl, qvec, Sum.elim_inl, matR,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff', if_pos rfl, mul_comm]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff', if_neg hi, mul_zero]
    · simp
  · simp only [lpHZ, vecMul, dotProduct, Matrix.fromCols_apply_inr, qvec, Sum.elim_inr, matL,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single l']
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff, if_neg hl, mul_zero]
    · simp

lemma bvec_surj {m n : Type*} (y : (m × n) × G → ZMod 2) :
    ∃ S : Matrix m n (GA G), y = bvec (vecM S) :=
  ⟨fun i j => ofBin (fun g => y ((i, j), g)), by funext p; simp [bvec, vecM, ofBin_coeff]⟩

lemma bvec_inj {m n : Type*} {S S' : Matrix m n (GA G)} (h : bvec (vecM S) = bvec (vecM S')) :
    S = S' := by
  funext i j
  ext g
  exact congrFun h ((i, j), g)

lemma bvec_eq_zero {m n : Type*} {S : Matrix m n (GA G)} : bvec (vecM S) = 0 ↔ S = 0 := by
  constructor
  · intro h
    apply bvec_inj
    rw [h]
    funext p
    simp [bvec, vecM]
  · rintro rfl
    funext p
    simp [bvec, vecM]

lemma qvec_surj (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    ∃ (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)), x = qvec V U := by
  obtain ⟨V, hV⟩ := bvec_surj (fun p => x (Sum.inl p))
  obtain ⟨U, hU⟩ := bvec_surj (fun p => x (Sum.inr p))
  refine ⟨V, U, ?_⟩
  funext q
  rcases q with p | p
  · exact congrFun hV p
  · exact congrFun hU p

lemma qvec_inj {V V' : Matrix n₁ n₂ (GA G)} {U U' : Matrix m₁ m₂ (GA G)}
    (h : qvec V U = qvec V' U') : V = V' ∧ U = U' := by
  constructor
  · apply bvec_inj
    funext p
    exact congrFun h (Sum.inl p)
  · apply bvec_inj
    funext p
    exact congrFun h (Sum.inr p)

lemma L7_kerX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHX A B *ᵥ qvec V U = 0 ↔ A * V + U * B = 0 := by
  rw [L7_HX_mulVec, bvec_eq_zero]

lemma L7_kerZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHZ A B *ᵥ qvec V U = 0 ↔ V * conjT B + conjT A * U = 0 := by
  rw [L7_HZ_mulVec, bvec_eq_zero]

lemma mem_rowSpace_iff {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2))
    (x : n → ZMod 2) : x ∈ rowSpace H ↔ ∃ c : m → ZMod 2, x = c ᵥ* H := by
  unfold rowSpace
  have key : ∀ c : m → ZMod 2, ∑ i, c i • H i = c ᵥ* H := fun c => (vecMul_eq_sum c H).symm
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2) (v := fun i => H i)).mp hx
    exact ⟨c, by rw [← hc, key]⟩
  · rintro ⟨c, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2) (v := fun i => H i)).mpr ⟨c, key c⟩

lemma L7_rsX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    x ∈ rowSpace (lpHX A B) ↔ ∃ S : Matrix m₁ n₂ (GA G), x = qvec (conjT A * S) (S * conjT B) := by
  rw [mem_rowSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨S, rfl⟩ := bvec_surj c
    exact ⟨S, L7_vecMul_HX A B S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨bvec (vecM S), (L7_vecMul_HX A B S).symm⟩

lemma L7_rsZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    x ∈ rowSpace (lpHZ A B) ↔ ∃ T : Matrix n₁ m₂ (GA G), x = qvec (T * B) (A * T) := by
  rw [mem_rowSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨T, rfl⟩ := bvec_surj c
    exact ⟨T, L7_vecMul_HZ A B T⟩
  · rintro ⟨T, rfl⟩
    exact ⟨bvec (vecM T), (L7_vecMul_HZ A B T).symm⟩

end L7

lemma coeff_fsum {ι : Type*} (t : Finset ι) (f : ι → GA G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := coeff_fsum' t f g

/-- The binary kernel equation of `R(M)` in ring form. -/
lemma matR_mulVec_gen {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (GA G))
    (w : n → GA G) (r : m) (h : G) :
    (matR M *ᵥ bvec w) (r, h) = (∑ c, w c * star (M r c)).coeff h := by
  rw [coeff_fsum]
  simp only [mulVec, dotProduct, matR, bvec]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_coeff]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]

lemma rowsum_V_conjT_gen {m n : Type*} [Fintype m] [Fintype n] {d : ℕ} (M : Matrix m n (GA G))
    (V : Matrix (Fin d) n (GA G)) (i : Fin d) (r : m) :
    (V * conjT M) i r = ∑ c, V i c * star (M r c) := by
  rw [mul_apply]
  rfl

/-- Every nontrivial `X̄` logical of `LP(Rep(d), M)` yields a nonzero codeword of `ker R(M)` of no
larger weight. -/
lemma xlog_codeword_gen {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : Matrix m₂ n₂ (GA G)) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G → ZMod 2)
    (hx : IsXLogical (lpHX (repMat d) M) (lpHZ (repMat d) M) x) :
    ∃ v : n₂ × G → ZMod 2, matR M *ᵥ v = 0 ∧ v ≠ 0 ∧ hammingNorm v ≤ hammingNorm x := by
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hZ := (L7_kerZ (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) M V U).mp hx.1
  have hrowEq : ∀ (i : Fin d) (r : m₂), ∑ c, V i c * star (M r c) =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * U) i r := by
    intro i r
    have := congrFun (congrFun hZ i) r
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    rw [rowsum_V_conjT_gen] at this
    exact GA_eq_of_add_eq_zero this
  let w : n₂ → GA G := fun c => ∑ i, V i c
  have hw : ∀ r, ∑ c, w c * star (M r c) = 0 := by
    intro r
    have e : ∑ c, w c * star (M r c) = ∑ i, ∑ c, V i c * star (M r c) := by
      simp only [w, Finset.sum_mul]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl (fun i _ => hrowEq i r)]
    exact colsum_conjT_repMat hd U r
  have hker : matR M *ᵥ bvec w = 0 := by
    funext p
    obtain ⟨r, h⟩ := p
    rw [matR_mulVec_gen, hw]
    rfl
  by_cases hw0 : ∀ c, w c = 0
  · exfalso
    let S : Matrix (Fin (d - 1)) n₂ (GA G) :=
      fun k c => ∑ l ∈ Finset.range (k.val + 1), ext V l c
    have hextS : ∀ (m : ℕ) (c : n₂), ext S m c =
        if m < d - 1 then ∑ l ∈ Finset.range (m + 1), ext V l c else 0 := by
      intro m c
      by_cases hm : m < d - 1
      · simp [ext, hm, S]
      · simp [ext, hm]
    have hwsum : ∀ c : n₂, ∑ l ∈ Finset.range d, ext V l c = 0 := by
      intro c
      rw [← Fin.sum_univ_eq_sum_range (fun l => ext V l c) d]
      have := hw0 c
      simp only [w] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => ext_fin V i c)
    have hV : V = conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * S := by
      funext i j
      rw [conjT_repMat_mul, hextS, ← ext_fin V i j]
      have hi := i.isLt
      by_cases hlt : i.val < d - 1
      · rw [if_pos hlt]
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega,
            Finset.sum_range_succ]
          have := GA_add_self (∑ x ∈ Finset.range i.val, ext V x j)
          calc ext V i.val j = ext V i.val j + (∑ x ∈ Finset.range i.val, ext V x j +
                ∑ x ∈ Finset.range i.val, ext V x j) := by rw [this, add_zero]
            _ = _ := by abel
        · have : i.val = 0 := by omega
          rw [if_neg h0, this]
          simp
      · rw [if_neg hlt, zero_add]
        have hi' : i.val = d - 1 := by omega
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega]
          have := hwsum j
          have hr : Finset.range d = Finset.range (d - 1 + 1) := by congr 1; omega
          rw [hr, Finset.sum_range_succ] at this
          rw [hi']
          exact (GA_eq_of_add_eq_zero (by rw [← this])).symm
        · rw [if_neg h0]
          have h1 : d = 1 := by omega
          have := hwsum j
          have hr : Finset.range d = Finset.range 1 := by rw [h1]
          rw [hr, Finset.sum_range_one] at this
          have h3 : i.val = 0 := by omega
          rw [h3]
          exact this
    have hU : U = S * conjT M := by
      funext k r
      have hk := k.isLt
      rw [rowsum_V_conjT_gen]
      simp only [S, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e : ∀ m ∈ Finset.range (k.val + 1), ∑ c, ext V m c * star (M r c) =
          ext U m r + (if 0 < m then ext U (m - 1) r else 0) := by
        intro m hm
        have hm' : m < d := by simp at hm; omega
        have := hrowEq ⟨m, hm'⟩ r
        rw [conjT_repMat_mul] at this
        simp only at this
        rw [← this]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← ext_fin V ⟨m, hm'⟩ c]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun m => if 0 < m then ext U (m - 1) r else 0)]
      simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
      rw [Finset.sum_range_succ, ← ext_fin U k r]
      have := GA_add_self (∑ x ∈ Finset.range k.val, ext U x r)
      calc ext U k.val r = ext U k.val r + (∑ x ∈ Finset.range k.val, ext U x r +
            ∑ x ∈ Finset.range k.val, ext U x r) := by rw [this, add_zero]
        _ = _ := by abel
    exact hx.2 ((L7_rsX _ _ _).mpr ⟨S, by rw [← hV, ← hU]⟩)
  · push Not at hw0
    obtain ⟨c0, hc0⟩ := hw0
    refine ⟨bvec w, hker, ?_, ?_⟩
    · intro h0
      obtain ⟨g, hg⟩ := ext_coeff_ne hc0
      exact hg (congrFun h0 (c0, g))
    · unfold hammingNorm
      have hsel : ∀ q : n₂ × G, bvec w q ≠ 0 → ∃ i : Fin d, (V i q.1).coeff q.2 ≠ 0 := by
        intro q hq
        simp only [bvec, w, coeff_fsum] at hq
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        exact ⟨i, hi⟩
      classical
      let f : n₂ × G → LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G := fun q =>
        if hq : bvec w q ≠ 0 then Sum.inl ((Classical.choose (hsel q hq), q.1), q.2)
        else Sum.inl ((⟨0, by omega⟩, q.1), q.2)
      have hinj : Set.InjOn f {q | bvec w q ≠ 0} := by
        intro q hq q' hq' hqq
        simp only [Set.mem_setOf_eq] at hq hq'
        simp only [f, hq, hq', ne_eq, not_false_eq_true, dif_pos, Sum.inl.injEq,
          Prod.mk.injEq] at hqq
        exact Prod.ext hqq.1.2 hqq.2
      calc (Finset.univ.filter fun q => bvec w q ≠ 0).card =
            ((Finset.univ.filter fun q => bvec w q ≠ 0).image f).card := by
              rw [Finset.card_image_of_injOn]
              intro q hq q' hq' hqq
              exact hinj (by simpa using hq) (by simpa using hq') hqq
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hq, ne_eq,
            not_false_eq_true, dif_pos]
          exact Classical.choose_spec (hsel q hq)

lemma star_ite (P : Prop) [Decidable P] : star (if P then (1 : GA G) else 0) = if P then 1 else 0 := by
  split_ifs
  · exact star_one'
  · exact star_zero'

lemma sum_mul_star_repMat {d : ℕ} (x : Fin d → GA G) (k : Fin (d - 1)) :
    ∑ i, x i * star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k i) =
      x ⟨k.val, by omega⟩ + x ⟨k.val + 1, by omega⟩ := by
  have hk := k.isLt
  have e : ∀ i : Fin d, x i * star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k i) =
      (if i = ⟨k.val, by omega⟩ then x i else 0) + (if i = ⟨k.val + 1, by omega⟩ then x i else 0) := by
    intro i
    simp only [repMat]
    rw [star_ite]
    by_cases h1 : i.val = k.val
    · have h1' : i = ⟨k.val, by omega⟩ := Fin.ext h1
      have h2 : ¬ i = ⟨k.val + 1, by omega⟩ := fun h => by rw [h] at h1; simp at h1
      rw [if_pos (Or.inl h1), if_pos h1', if_neg h2, mul_one, add_zero]
    · have h1' : ¬ i = ⟨k.val, by omega⟩ := fun h => h1 (by rw [h])
      by_cases h2 : i.val = k.val + 1
      · have h2' : i = ⟨k.val + 1, by omega⟩ := Fin.ext h2
        rw [if_pos (Or.inr h2), if_neg h1', if_pos h2', mul_one, zero_add]
      · have h2' : ¬ i = ⟨k.val + 1, by omega⟩ := fun h => h2 (by rw [h])
        have h5 : ¬ (i.val = k.val ∨ i.val = k.val + 1) := by omega
        rw [if_neg h5, if_neg h1', if_neg h2', mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- Nonzero codewords of `ker R([Rep(d) ⊕ B ; η])` have weight at least `min(d, d_B)`. -/
lemma merge_codeword_weight (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (v : (Fin d ⊕ Fin 2) × G → ZMod 2)
    (hv : matR (mergeFactor d (row2 b₀ b₁)) *ᵥ v = 0) (hv0 : v ≠ 0) :
    min (d : ℕ∞) (dR (row2 b₀ b₁)) ≤ (hammingNorm v : ℕ∞) := by
  let w : Fin d ⊕ Fin 2 → GA G := fun c => ofBin (fun g => v (c, g))
  have hbw : bvec w = v := by
    funext q
    simp [bvec, w, ofBin_coeff]
  have hrow : ∀ r, ∑ c, w c * star (mergeFactor d (row2 b₀ b₁) r c) = 0 := by
    intro r
    ext h
    rw [← matR_mulVec_gen, hbw, hv]
    rfl
  -- the three kinds of rows
  have hrep : ∀ k : Fin (d - 1), w (Sum.inl ⟨k.val, by omega⟩) + w (Sum.inl ⟨k.val + 1, by omega⟩) = 0 := by
    intro k
    have := hrow (Sum.inl (Sum.inl k))
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, star_zero', mul_zero,
      Finset.sum_const_zero, add_zero] at this
    rw [sum_mul_star_repMat (fun i => w (Sum.inl i)) k] at this
    exact this
  have hB : ∑ j, w (Sum.inr j) * star (![b₀, b₁] j) = 0 := by
    have := hrow (Sum.inl (Sum.inr 0))
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero', mul_zero,
      Finset.sum_const_zero, zero_add] at this
    exact this
  have heta : w (Sum.inl ⟨0, by omega⟩) + w (Sum.inr 0) = 0 := by
    have := hrow (Sum.inr 0)
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inr, etaRow, star_ite, mul_ite, mul_one,
      mul_zero] at this
    rw [Finset.sum_ite_eq'] at this
    have e1 : ∑ i : Fin d, (if i.val = 0 then w (Sum.inl i) else 0) = w (Sum.inl ⟨0, by omega⟩) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · simp
    rw [e1] at this
    simpa using this
  -- all repetition entries are equal
  have hconst : ∀ m : ℕ, ∀ hm : m < d, w (Sum.inl ⟨m, hm⟩) = w (Sum.inl ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have := hrep ⟨m, by omega⟩
      rw [← ih (by omega)]
      exact (GA_eq_of_add_eq_zero this).symm
  by_cases h0 : w (Sum.inl ⟨0, by omega⟩) = 0
  · -- the `B` part is a nonzero codeword of `ker R(B)`
    have hinr0 : w (Sum.inr 0) = 0 := by
      rw [h0, zero_add] at heta
      exact heta
    let wB : Fin 2 → GA G := fun j => w (Sum.inr j)
    have hkerB : matR (row2 b₀ b₁) *ᵥ bvec wB = 0 := by
      funext p
      obtain ⟨l, h⟩ := p
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      have e := matR_mulVec_gen (row2 b₀ b₁) wB 0 h
      rw [e]
      simp only [row2, wB]
      rw [hB]
      rfl
    have hwB0 : bvec wB ≠ 0 := by
      intro hz
      apply hv0
      rw [← hbw]
      funext q
      obtain ⟨c, g⟩ := q
      rcases c with i | j
      · simp only [bvec, Pi.zero_apply]
        rw [hconst i.val i.isLt, h0]
        simp
      · exact congrFun hz (j, g)
    have hwt : hammingNorm (bvec wB) ≤ hammingNorm v := by
      unfold hammingNorm
      let f : Fin 2 × G → (Fin d ⊕ Fin 2) × G := fun q => (Sum.inr q.1, q.2)
      have hf : Function.Injective f := by
        intro q q' h
        simp only [f, Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 h.2
      calc _ = ((Finset.univ.filter fun q => bvec wB q ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          rw [← hbw]
          exact hq
    have hdR : dR (row2 b₀ b₁) ≤ (hammingNorm (bvec wB) : ℕ∞) := by
      unfold dR codeDistance
      exact (iInf₂_le (bvec wB) hkerB).trans (iInf_le _ hwB0)
    exact (min_le_right _ _).trans (hdR.trans (by exact_mod_cast hwt))
  · -- every repetition coordinate is nonzero
    have hsel : ∀ i : Fin d, ∃ g, (w (Sum.inl i)).coeff g ≠ 0 := by
      intro i
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, hconst i.val i.isLt]
      exact ext_coeff_ne h0
    choose gf hgf using hsel
    let f : Fin d → (Fin d ⊕ Fin 2) × G := fun i => (Sum.inl i, gf i)
    have hf : Function.Injective f := by
      intro i i' h
      simp only [f, Prod.mk.injEq, Sum.inl.injEq] at h
      exact h.1
    have : d ≤ hammingNorm v := by
      unfold hammingNorm
      calc d = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf]; simp
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
          obtain ⟨i, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          rw [← hbw]
          exact hgf i
    exact (min_le_left _ _).trans (by exact_mod_cast this)

lemma mul_row2' {ρ : Type*} (T : Matrix ρ (Fin 1) (GA G)) (b₀ b₁ : GA G) (m : ρ) (j : Fin 2) :
    (T * row2 b₀ b₁) m j = T m 0 * ![b₀, b₁] j := by
  rw [mul_apply, Fin.sum_univ_one]
  rfl

/-- Cleaning of the repetition part: a vanishing row makes it a stabilizer. -/
lemma rep_clean (b₀ b₁ : GA G) (d : ℕ) (V : Matrix (Fin d) (Fin 2) (GA G))
    (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (hX : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V + U * row2 b₀ b₁ = 0)
    (i : Fin d) (h0 : V i 0 = 0) (h1 : V i 1 = 0) :
    ∃ T : Matrix (Fin d) (Fin 1) (GA G), V = T * row2 b₀ b₁ ∧
      U = (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T := by
  have hk : ∀ m : ℕ, m + 1 < d → ∀ j : Fin 2,
      ext V (m + 1) j = ext V m j + ext U m 0 * ![b₀, b₁] j := by
    intro m hm j
    have := congrFun (congrFun hX ⟨m, by omega⟩) j
    simp only [Matrix.add_apply, repMat_mul, mul_row2', Matrix.zero_apply] at this
    have e : ext U m 0 = U ⟨m, by omega⟩ 0 := by simp [ext, show m < d - 1 by omega]
    rw [e]
    exact GA_eq_of_add_eq_zero (by rw [← this]; abel : ext V (m + 1) j +
      (ext V m j + U ⟨m, by omega⟩ 0 * ![b₀, b₁] j) = 0)
  let s : ℕ → GA G := fun m => ∑ l ∈ Finset.range m, ext U l 0
  have hs : ∀ m : ℕ, m < d → ∀ j : Fin 2, ext V m j = ext V 0 j + s m * ![b₀, b₁] j := by
    intro m
    induction m with
    | zero => intro _ j; simp [s]
    | succ m ih =>
      intro hm j
      rw [hk m hm j, ih (by omega) j]
      simp only [s, Finset.sum_range_succ, add_mul]
      abel
  have hz : ∀ j : Fin 2, ext V i.val j = 0 := by
    intro j
    rw [ext_fin]
    fin_cases j
    · exact h0
    · exact h1
  have hV0 : ∀ j : Fin 2, ext V 0 j = s i.val * ![b₀, b₁] j := by
    intro j
    have := hs i.val i.isLt j
    rw [hz j] at this
    exact (GA_eq_of_add_eq_zero this.symm)
  let T : Matrix (Fin d) (Fin 1) (GA G) := fun m _ => s m.val + s i.val
  refine ⟨T, ?_, ?_⟩
  · funext m j
    rw [mul_row2', ← ext_fin V m j, hs m.val m.isLt j, hV0 j]
    simp only [T, add_mul]
    abel
  · funext k l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rw [repMat_mul]
    have e1 : ext T k.val 0 = s k.val + s i.val := by
      simp [ext, show k.val < d by omega, T]
    have e2 : ext T (k.val + 1) 0 = s (k.val + 1) + s i.val := by
      simp [ext, show k.val + 1 < d by omega, T]
    rw [e1, e2]
    simp only [s, Finset.sum_range_succ, ext_fin]
    have h1 := GA_add_self (∑ x ∈ Finset.range k.val, ext U x 0)
    have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext U x 0)
    rw [← ext_fin U k 0]
    calc ext U k.val 0 = ext U k.val 0 + (∑ x ∈ Finset.range k.val, ext U x 0 +
          ∑ x ∈ Finset.range k.val, ext U x 0) + (∑ x ∈ Finset.range i.val, ext U x 0 +
          ∑ x ∈ Finset.range i.val, ext U x 0) := by rw [h1, h2]; simp
      _ = _ := by abel

lemma merge_mul_inl_inl {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (k : Fin (d - 1)) (c : n) :
    (mergeFactor d M * X) (Sum.inl (Sum.inl k)) c =
      ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * X.submatrix Sum.inl id) k c := by
  rw [mul_apply, Fintype.sum_sum_type, mul_apply]
  simp [mergeFactor]

lemma merge_mul_inl_inr {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (l : Fin 1) (c : n) :
    (mergeFactor d M * X) (Sum.inl (Sum.inr l)) c = (M * X.submatrix Sum.inr id) l c := by
  rw [mul_apply, Fintype.sum_sum_type, mul_apply]
  simp [mergeFactor]

lemma merge_mul_inr {d : ℕ} (hd : 1 ≤ d) {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (r : Fin 1) (c : n) :
    (mergeFactor d M * X) (Sum.inr r) c = X (Sum.inl ⟨0, by omega⟩) c + X (Sum.inr 0) c := by
  rw [mul_apply, Fintype.sum_sum_type]
  simp only [mergeFactor, Matrix.fromRows_apply_inr, etaRow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- Every nontrivial `Z̄` logical of `Merge_II` has weight at least `min(d, d_Z(LP(A, B)))`. -/
lemma zlog_merge_weight (a₀ a₁ b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsZLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
      (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x) :
    min (d : ℕ∞) (lpDZ (row2 a₀ a₁) (row2 b₀ b₁)) ≤ (hammingNorm x : ℕ∞) := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hX := (L7_kerX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) V U).mp hx.1
  let Vrep : Matrix (Fin d) (Fin 2) (GA G) := V.submatrix Sum.inl id
  let Urep : Matrix (Fin (d - 1)) (Fin 1) (GA G) := U.submatrix (fun k => Sum.inl (Sum.inl k)) id
  let VA : Matrix (Fin 2) (Fin 2) (GA G) := V.submatrix Sum.inr id
  let UA : Matrix (Fin 1) (Fin 1) (GA G) := U.submatrix (fun l => Sum.inl (Sum.inr l)) id
  have hrep : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * Vrep + Urep * row2 b₀ b₁ = 0 := by
    funext k j
    have := congrFun (congrFun hX (Sum.inl (Sum.inl k))) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inl_inl, mul_row2'] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_row2']
    exact this
  have hA : row2 a₀ a₁ * VA + UA * row2 b₀ b₁ = 0 := by
    funext l j
    have := congrFun (congrFun hX (Sum.inl (Sum.inr l))) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inl_inr, mul_row2'] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_row2']
    exact this
  have heta : ∀ j : Fin 2, V (Sum.inl ⟨0, by omega⟩) j + V (Sum.inr 0) j +
      U (Sum.inr 0) 0 * ![b₀, b₁] j = 0 := by
    intro j
    have := congrFun (congrFun hX (Sum.inr 0)) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inr hd, mul_row2'] at this
    exact this
  by_cases hall : ∀ i : Fin d, Vrep i 0 ≠ 0 ∨ Vrep i 1 ≠ 0
  · -- all repetition rows are nonzero: weight at least `d`
    have hsel : ∀ i : Fin d, ∃ j : Fin 2, ∃ g : G, (V (Sum.inl i) j).coeff g ≠ 0 := by
      intro i
      rcases hall i with h | h
      · obtain ⟨g, hg⟩ := ext_coeff_ne h
        exact ⟨0, g, hg⟩
      · obtain ⟨g, hg⟩ := ext_coeff_ne h
        exact ⟨1, g, hg⟩
    choose jf gf hjg using hsel
    let f : Fin d → LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G :=
      fun i => Sum.inl ((Sum.inl i, jf i), gf i)
    have hinj : Function.Injective f := by
      intro i i' h
      simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.1.1
    have : d ≤ hammingNorm (qvec V U) := by
      unfold hammingNorm
      calc d = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj]; simp
        _ ≤ _ := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
          obtain ⟨i, rfl⟩ := hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          exact hjg i
    exact (min_le_left _ _).trans (by exact_mod_cast this)
  · push Not at hall
    obtain ⟨i, hi0, hi1⟩ := hall
    obtain ⟨Trep, hVrep, hUrep⟩ := rep_clean b₀ b₁ d Vrep Urep hrep i hi0 hi1
    -- the processor part is a nontrivial logical of `LP(A, B)`
    have hlogA : IsZLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
        (qvec VA UA) := by
      refine ⟨(L7_kerX _ _ VA UA).mpr hA, ?_⟩
      intro hmem
      obtain ⟨t, ht⟩ := (L7_rsZ _ _ _).mp hmem
      obtain ⟨hVA, hUA⟩ := qvec_inj ht
      let T : Matrix (Fin d ⊕ Fin 2) (Fin 1) (GA G) := fun c l => Sum.elim (fun i => Trep i l) (fun a => t a l) c
      have hTrep : T.submatrix Sum.inl id = Trep := by funext i l; rfl
      have hTA : T.submatrix Sum.inr id = t := by funext a l; rfl
      have hV : V = T * row2 b₀ b₁ := by
        funext c j
        rcases c with i' | a
        · have := congrFun (congrFun hVrep i') j
          rw [mul_row2'] at this
          rw [mul_row2']
          exact this
        · have := congrFun (congrFun hVA a) j
          rw [mul_row2'] at this
          rw [mul_row2']
          exact this
      have hU : U = mergeFactor d (row2 a₀ a₁) * T := by
        funext r l
        have hl : l = 0 := Subsingleton.elim _ _
        subst hl
        rcases r with (k | l') | r'
        · rw [merge_mul_inl_inl, hTrep]
          exact congrFun (congrFun hUrep k) 0
        · rw [merge_mul_inl_inr, hTA]
          exact congrFun (congrFun hUA l') 0
        · have hr : r' = 0 := Subsingleton.elim _ _
          subst hr
          rw [merge_mul_inr hd]
          have h1 := heta 1
          have e1 : V (Sum.inl ⟨0, by omega⟩) 1 = T (Sum.inl ⟨0, by omega⟩) 0 * b₁ := by
            rw [hV, mul_row2']; rfl
          have e2 : V (Sum.inr 0) 1 = T (Sum.inr 0) 0 * b₁ := by
            rw [hV, mul_row2']; rfl
          have hb1 : ![b₀, b₁] 1 = b₁ := rfl
          rw [e1, e2, hb1, ← add_mul, ← add_mul] at h1
          have := right_cancel_b hb h1
          exact (GA_eq_of_add_eq_zero (by rw [← this])).symm
      exact hx.2 ((L7_rsZ _ _ _).mpr ⟨T, by rw [← hV, ← hU]⟩)
    have hwt : hammingNorm (qvec VA UA) ≤ hammingNorm (qvec V U) := by
      unfold hammingNorm
      let f : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G →
          LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G := fun q =>
        match q with
        | Sum.inl ((a, j), g) => Sum.inl ((Sum.inr a, j), g)
        | Sum.inr ((l, l'), g) => Sum.inr ((Sum.inl (Sum.inr l), l'), g)
      have hf : Function.Injective f := by
        intro q q' h
        rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩ <;> rcases q' with ⟨⟨a', j'⟩, g'⟩ | ⟨⟨k, k'⟩, g'⟩ <;>
          simp_all [f]
      calc _ = ((Finset.univ.filter fun q => qvec VA UA q ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩
          · exact hq
          · exact hq
    have hDZ : lpDZ (row2 a₀ a₁) (row2 b₀ b₁) ≤ (hammingNorm (qvec VA UA) : ℕ∞) := by
      unfold lpDZ zDistance
      exact iInf₂_le _ hlogA
    exact (min_le_right _ _).trans (hDZ.trans (by exact_mod_cast hwt))

/-- Every nontrivial `Z̄` logical has weight at least `d`. -/
lemma zlog_weight (b₀ b₁ : GA G) (d : ℕ)
    (x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsZLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x) :
    d ≤ hammingNorm x := by
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hX := (L7_kerX (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) (row2 b₀ b₁) V U).mp hx.1
  -- the row recursion
  have hk : ∀ m : ℕ, m + 1 < d → ∀ j : Fin 2,
      ext V (m + 1) j = ext V m j + ext U m 0 * ![b₀, b₁] j := by
    intro m hm j
    have := congrFun (congrFun hX ⟨m, by omega⟩) j
    simp only [Matrix.add_apply, repMat_mul, mul_row2, Matrix.zero_apply] at this
    have e : ext U m 0 = U ⟨m, by omega⟩ 0 := by simp [ext, show m < d - 1 by omega]
    rw [e]
    have := GA_eq_of_add_eq_zero (by rw [← this]; abel : ext V (m + 1) j +
      (ext V m j + U ⟨m, by omega⟩ 0 * ![b₀, b₁] j) = 0)
    exact this
  let s : ℕ → GA G := fun m => ∑ l ∈ Finset.range m, ext U l 0
  have hs : ∀ m : ℕ, m < d → ∀ j : Fin 2, ext V m j = ext V 0 j + s m * ![b₀, b₁] j := by
    intro m
    induction m with
    | zero => intro _ j; simp [s]
    | succ m ih =>
      intro hm j
      rw [hk m hm j, ih (by omega) j]
      simp only [s, Finset.sum_range_succ, add_mul]
      abel
  have hrow : ∀ i : Fin d, V i 0 ≠ 0 ∨ V i 1 ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1⟩ := hc
    have hz : ∀ j : Fin 2, ext V i.val j = 0 := by
      intro j
      rw [ext_fin]
      fin_cases j
      · exact h0
      · exact h1
    have hV0 : ∀ j : Fin 2, ext V 0 j = s i.val * ![b₀, b₁] j := by
      intro j
      have := hs i.val i.isLt j
      rw [hz j] at this
      exact (GA_eq_of_add_eq_zero this.symm)
    let T : Matrix (Fin d) (Fin 1) (GA G) := fun m _ => s m.val + s i.val
    have hTB : V = T * row2 b₀ b₁ := by
      funext m j
      rw [mul_row2, ← ext_fin V m j, hs m.val m.isLt j, hV0 j]
      simp only [T, add_mul]
      abel
    have hAT : U = (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T := by
      funext k l
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      rw [repMat_mul]
      have e1 : ext T k.val 0 = s k.val + s i.val := by
        simp [ext, show k.val < d by omega, T]
      have e2 : ext T (k.val + 1) 0 = s (k.val + 1) + s i.val := by
        simp [ext, show k.val + 1 < d by omega, T]
      rw [e1, e2]
      simp only [s, Finset.sum_range_succ, ext_fin]
      have h1 := GA_add_self (∑ x ∈ Finset.range k.val, ext U x 0)
      have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext U x 0)
      rw [← ext_fin U k 0]
      calc ext U k.val 0 = ext U k.val 0 + (∑ x ∈ Finset.range k.val, ext U x 0 +
            ∑ x ∈ Finset.range k.val, ext U x 0) + (∑ x ∈ Finset.range i.val, ext U x 0 +
            ∑ x ∈ Finset.range i.val, ext U x 0) := by rw [h1, h2]; simp
        _ = _ := by abel
    exact hx.2 ((L7_rsZ _ _ _).mpr ⟨T, by rw [← hTB, ← hAT]⟩)
  -- counting
  have hsel : ∀ i : Fin d, ∃ j : Fin 2, ∃ g : G, (V i j).coeff g ≠ 0 := by
    intro i
    rcases hrow i with h | h
    · obtain ⟨g, hg⟩ := ext_coeff_ne h
      exact ⟨0, g, hg⟩
    · obtain ⟨g, hg⟩ := ext_coeff_ne h
      exact ⟨1, g, hg⟩
  choose jf gf hjg using hsel
  let f : Fin d → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G :=
    fun i => Sum.inl ((i, jf i), gf i)
  have hinj : Function.Injective f := by
    intro i i' h
    simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1.1
  unfold hammingNorm
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [qvec_inl]
      exact hjg i

/-- The explicit weight-`d` logical `Z̄`: the identity in every entry of the first column. -/
lemma zlog_example (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    ∃ x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2,
      IsZLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x ∧
      hammingNorm x ≤ d := by
  let V₀ : Matrix (Fin d) (Fin 2) (GA G) := fun _ j => if j = 0 then 1 else 0
  refine ⟨qvec V₀ 0, ⟨?_, ?_⟩, ?_⟩
  · rw [L7_kerX]
    funext k j
    simp only [Matrix.add_apply, repMat_mul, Matrix.zero_mul, Matrix.zero_apply, add_zero]
    have e1 : ext V₀ k.val j = if j = 0 then 1 else 0 := by
      simp [ext, show k.val < d by omega, V₀]
    have e2 : ext V₀ (k.val + 1) j = if j = 0 then 1 else 0 := by
      simp [ext, show k.val + 1 < d by omega, V₀]
    rw [e1, e2, GA_add_self]
  · intro hmem
    obtain ⟨T, hT⟩ := (L7_rsZ _ _ _).mp hmem
    obtain ⟨hV, -⟩ := qvec_inj hT
    let i0 : Fin d := ⟨0, by omega⟩
    have h1 := congrFun (congrFun hV i0) 1
    have h0 := congrFun (congrFun hV i0) 0
    rw [mul_row2] at h1 h0
    have hv1 : V₀ i0 1 = 0 := by simp [V₀]
    have hv0 : V₀ i0 0 = 1 := by simp [V₀]
    have hb1 : ![b₀, b₁] 1 = b₁ := rfl
    have hb0 : ![b₀, b₁] 0 = b₀ := rfl
    rw [hv1, hb1] at h1
    rw [hv0, hb0] at h0
    have hT0 : T i0 0 = 0 := right_cancel_b hb h1.symm
    rw [hT0, zero_mul] at h0
    exact one_ne_zero h0
  · unfold hammingNorm
    let f : Fin d → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G := fun i => Sum.inl ((i, 0), 1)
    calc _ ≤ (Finset.univ.image f).card := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rcases q with ⟨⟨i, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩
          · rw [qvec_inl] at hq
            simp only [V₀] at hq
            by_cases hj : j = 0
            · subst hj
              by_cases hg : g = 1
              · subst hg
                exact ⟨i, rfl⟩
              · exfalso
                apply hq
                simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
                  Ne.symm hg]
            · exfalso
              apply hq
              simp [hj]
          · exfalso
            apply hq
            rw [qvec_inr]
            simp
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp

lemma lpDZ_eq (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    lpDZ (repMat d) (row2 b₀ b₁) = (d : ℕ∞) := by
  unfold lpDZ zDistance
  apply le_antisymm
  · obtain ⟨x, hx, hw⟩ := zlog_example b₀ b₁ hb d hd
    exact (iInf₂_le x hx).trans (by exact_mod_cast hw)
  · apply le_iInf₂
    intro x hx
    exact_mod_cast zlog_weight b₀ b₁ d x hx

lemma qvec_add {m₁ n₁ m₂ n₂ : Type*} (V V' : Matrix n₁ n₂ (GA G)) (U U' : Matrix m₁ m₂ (GA G)) :
    qvec (V + V') (U + U') = qvec V U + qvec V' U' := by
  funext q
  rcases q with p | p <;> simp [qvec, bvec, vecM]

lemma merge_conjT_inl {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (S : Matrix ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) n (GA G)) (i : Fin d) (j : n) :
    (conjT (mergeFactor d M) * S) (Sum.inl i) j =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) *
        S.submatrix (fun k => Sum.inl (Sum.inl k)) id) i j +
      (if i.val = 0 then S (Sum.inr 0) j else 0) := by
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_apply]
  simp only [conjT, mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, star_zero', zero_mul,
    Finset.sum_const_zero, add_zero, etaRow, star_ite, Matrix.submatrix_apply, id, Fin.sum_univ_one]
  split_ifs <;> simp

lemma merge_conjT_inr {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (S : Matrix ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) n (GA G)) (a : Fin 2) (j : n) :
    (conjT (mergeFactor d M) * S) (Sum.inr a) j =
      star (M 0 a) * S (Sum.inl (Sum.inr 0)) j + (if a = 0 then S (Sum.inr 0) j else 0) := by
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [conjT, mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero', zero_mul,
    Finset.sum_const_zero, zero_add, etaRow, star_ite, Fin.sum_univ_one]
  split_ifs <;> simp

lemma mul_merge_inl {d : ℕ} {ι : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (T : Matrix ι ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G)) (i : ι) (c : Fin d) :
    (T * mergeFactor d M) i (Sum.inl c) =
      (T.submatrix id (fun k => Sum.inl (Sum.inl k)) *
        (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))) i c +
      (if c.val = 0 then T i (Sum.inr 0) else 0) := by
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_apply]
  simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, etaRow, Matrix.submatrix_apply, id, Fin.sum_univ_one]
  split_ifs <;> simp

lemma mul_merge_inr {d : ℕ} {ι : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (T : Matrix ι ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G)) (i : ι) (j : Fin 2) :
    (T * mergeFactor d M) i (Sum.inr j) =
      T i (Sum.inl (Sum.inr 0)) * M 0 j + (if j = 0 then T i (Sum.inr 0) else 0) := by
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, etaRow, Fin.sum_univ_one]
  split_ifs <;> simp

lemma rowsum_repMat (d : ℕ) (k : Fin (d - 1)) :
    ∑ c, (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k c = 0 := by
  have := sum_mul_star_repMat (G := G) (fun _ => (1 : GA G)) k
  simp only [one_mul] at this
  have e : ∀ c, star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k c) =
      (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k c := by
    intro c
    simp only [repMat]
    exact star_ite _
  simp only [e] at this
  rw [this]
  exact GA_add_self 1

lemma rowsum_mul_repMat {d : ℕ} {ι : Type*} (X : Matrix ι (Fin (d - 1)) (GA G)) (i : ι) :
    ∑ c, (X * (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))) i c = 0 := by
  simp only [mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum, rowsum_repMat, mul_zero]

lemma qvec_inl' {m₁ n₁ m₂ n₂ : Type*} (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G))
    (i : n₁) (j : n₂) (g : G) : qvec V U (Sum.inl ((i, j), g)) = (V i j).coeff g := rfl

lemma qvec_inr' {m₁ n₁ m₂ n₂ : Type*} (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G))
    (k : m₁) (l : m₂) (g : G) : qvec V U (Sum.inr ((k, l), g)) = (U k l).coeff g := rfl

lemma wt_le_of_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (u : α → ZMod 2)
    (v : β → ZMod 2) (f : α → β) (hf : ∀ q, u q ≠ 0 → v (f q) ≠ 0)
    (hinj : ∀ q q', u q ≠ 0 → u q' ≠ 0 → f q = f q' → q = q') : hammingNorm u ≤ hammingNorm v := by
  unfold hammingNorm
  calc (Finset.univ.filter fun q => u q ≠ 0).card =
        ((Finset.univ.filter fun q => u q ≠ 0).image f).card := by
          rw [Finset.card_image_of_injOn]
          intro q hq q' hq' h
          exact hinj q q' (by simpa using hq) (by simpa using hq') h
    _ ≤ _ := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf q hq

lemma matrix_add_self {m n : Type*} (X : Matrix m n (GA G)) : X + X = 0 := by
  funext i j
  exact GA_add_self _

lemma matrix_eq_of_add_eq {m n : Type*} {X Y Z : Matrix m n (GA G)} (h : X + Y = Z) : X = Z + Y := by
  rw [← h, add_assoc, matrix_add_self, add_zero]

/-- Part (i) of Lemma 6. -/
lemma xlog_processor_weight (a₀ a₁ b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsXLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
      (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x)
    (hsupp : ∀ q, ¬ IsProcessorQubitII q → x q = 0)
    (s : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hs : s ∈ rowSpace (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))) :
    lpD (row2 a₀ a₁) (row2 b₀ b₁) ≤ (hammingNorm (x + s) : ℕ∞) := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  obtain ⟨S, rfl⟩ := (L7_rsX _ _ _).mp hs
  set A := row2 a₀ a₁ with hAdef
  set B := row2 b₀ b₁ with hBdef
  have hVrep : ∀ i j, V (Sum.inl i) j = 0 := by
    intro i j
    ext g
    have := hsupp (Sum.inl ((Sum.inl i, j), g)) (by simp [IsProcessorQubitII])
    rw [qvec_inl'] at this
    rw [this]
    simp
  have hUrep : ∀ k l, U (Sum.inl (Sum.inl k)) l = 0 := by
    intro k l
    ext g
    have := hsupp (Sum.inr ((Sum.inl (Sum.inl k), l), g)) (by simp [IsProcessorQubitII])
    rw [qvec_inr'] at this
    rw [this]
    simp
  have hUeta : ∀ r l, U (Sum.inr r) l = 0 := by
    intro r l
    ext g
    have := hsupp (Sum.inr ((Sum.inr r, l), g)) (by simp [IsProcessorQubitII])
    rw [qvec_inr'] at this
    rw [this]
    simp
  have hZ := (L7_kerZ (mergeFactor d A) B V U).mp hx.1
  let VA : Matrix (Fin 2) (Fin 2) (GA G) := V.submatrix Sum.inr id
  let UA : Matrix (Fin 1) (Fin 1) (GA G) := U.submatrix (fun l => Sum.inl (Sum.inr l)) id
  let SA : Matrix (Fin 1) (Fin 2) (GA G) := S.submatrix (fun l => Sum.inl (Sum.inr l)) id
  have hconjA : ∀ (X : Matrix (Fin 1) (Fin 2) (GA G)) (a : Fin 2) (j : Fin 2),
      (conjT A * X) a j = star (A 0 a) * X 0 j := by
    intro X a j
    rw [mul_apply, Fin.sum_univ_one]
    rfl
  have hconjA1 : ∀ (X : Matrix (Fin 1) (Fin 1) (GA G)) (a : Fin 2) (l : Fin 1),
      (conjT A * X) a l = star (A 0 a) * X 0 l := by
    intro X a l
    rw [mul_apply, Fin.sum_univ_one]
    rfl
  have hkerA : VA * conjT B + conjT A * UA = 0 := by
    funext a l
    have := congrFun (congrFun hZ (Sum.inr a)) l
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_conjT_inr, hUeta, ite_self,
      add_zero] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, hconjA1]
    rw [mul_apply] at this ⊢
    exact this
  let p' := qvec (VA + conjT A * SA) (UA + SA * conjT B)
  have hlog : IsXLogical (lpHX A B) (lpHZ A B) p' := by
    refine ⟨(L7_kerZ A B _ _).mpr ?_, ?_⟩
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      calc VA * conjT B + conjT A * (SA * conjT B) + (conjT A * UA + conjT A * (SA * conjT B))
          = (VA * conjT B + conjT A * UA) + (conjT A * (SA * conjT B) + conjT A * (SA * conjT B)) := by
            abel
        _ = 0 := by rw [hkerA, matrix_add_self, add_zero]
    · intro hmem
      obtain ⟨S', hS'⟩ := (L7_rsX A B _).mp hmem
      obtain ⟨h1, h2⟩ := qvec_inj hS'
      have h1' : VA = conjT A * (S' + SA) := by
        rw [Matrix.mul_add]; exact matrix_eq_of_add_eq h1
      have h2' : UA = (S' + SA) * conjT B := by
        rw [Matrix.add_mul]; exact matrix_eq_of_add_eq h2
      let S'' : Matrix ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin 2) (GA G) := fun r j =>
        Sum.elim (fun r1 => Sum.elim (fun _ => 0) (fun l => (S' + SA) l j) r1) (fun _ => 0) r
      have hV : V = conjT (mergeFactor d A) * S'' := by
        funext c j
        rcases c with i | a
        · rw [merge_conjT_inl, hVrep]
          have : S''.submatrix (fun k => Sum.inl (Sum.inl k)) id = 0 := by funext k j; rfl
          rw [this, Matrix.mul_zero]
          simp [S'']
        · rw [merge_conjT_inr]
          have e := congrFun (congrFun h1' a) j
          rw [hconjA] at e
          simp only [VA, Matrix.submatrix_apply, id] at e
          rw [e]
          simp [S'']
      have hU : U = S'' * conjT B := by
        funext r l
        have hl : l = 0 := Subsingleton.elim _ _
        subst hl
        rw [mul_apply]
        rcases r with (k | l') | r'
        · rw [hUrep]
          simp [S'']
        · have e := congrFun (congrFun h2' l') 0
          simp only [UA, Matrix.submatrix_apply, id] at e
          rw [e, mul_apply]
          rfl
        · rw [hUeta]
          simp [S'']
      exact hx.2 ((L7_rsX _ _ _).mpr ⟨S'', by rw [← hV, ← hU]⟩)
  -- weight comparison
  rw [← qvec_add]
  set V' := V + conjT (mergeFactor d A) * S with hV'
  set U' := U + S * conjT B with hU'
  let Seta : Fin 2 → GA G := fun j => S (Sum.inr 0) j
  have hproc : ∀ a j, (VA + conjT A * SA) a j = V' (Sum.inr a) j + (if a = 0 then Seta j else 0) := by
    intro a j
    simp only [hV', Matrix.add_apply, merge_conjT_inr, hconjA]
    simp only [VA, SA, Matrix.submatrix_apply, id, Seta]
    have := GA_add_self (if a = 0 then S (Sum.inr 0) j else 0)
    calc V (Sum.inr a) j + star (A 0 a) * S (Sum.inl (Sum.inr 0)) j
        = V (Sum.inr a) j + star (A 0 a) * S (Sum.inl (Sum.inr 0)) j +
          ((if a = 0 then S (Sum.inr 0) j else 0) + (if a = 0 then S (Sum.inr 0) j else 0)) := by
          rw [this, add_zero]
      _ = _ := by abel
  have hcol : ∀ j, ∑ i : Fin d, V' (Sum.inl i) j = Seta j := by
    intro j
    simp only [hV', Matrix.add_apply, hVrep, zero_add, merge_conjT_inl]
    rw [Finset.sum_add_distrib, colsum_conjT_repMat hd, zero_add]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
    · simp [Seta]
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  have hUA : ∀ l l', (UA + SA * conjT B) l l' = U' (Sum.inl (Sum.inr l)) l' := by
    intro l l'
    simp only [hU', Matrix.add_apply, UA, SA, Matrix.submatrix_apply, id]
    congr 1
  have hex : ∀ j g, (Seta j).coeff g ≠ 0 → ∃ i : Fin d, (V' (Sum.inl i) j).coeff g ≠ 0 := by
    intro j g h
    rw [← hcol j, coeff_fsum] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, hi⟩
  let iSel : Fin 2 → G → Fin d := fun j g =>
    if h : ∃ i : Fin d, (V' (Sum.inl i) j).coeff g ≠ 0 then Classical.choose h else ⟨0, by omega⟩
  let f : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G →
      LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G := fun q =>
    match q with
    | Sum.inl ((a, j), g) => if (V' (Sum.inr a) j).coeff g ≠ 0 then Sum.inl ((Sum.inr a, j), g)
        else Sum.inl ((Sum.inl (iSel j g), j), g)
    | Sum.inr ((l, l'), g) => Sum.inr ((Sum.inl (Sum.inr l), l'), g)
  have hwt : hammingNorm p' ≤ hammingNorm (qvec V' U') := by
    apply wt_le_of_inj p' (qvec V' U') f
    · intro q hq
      rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩
      · simp only [p', qvec_inl', hproc, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at hq
        simp only [f]
        by_cases h : (V' (Sum.inr a) j).coeff g ≠ 0
        · rw [if_pos h, qvec_inl']
          exact h
        · rw [if_neg h, qvec_inl']
          push Not at h
          rw [h, zero_add] at hq
          have hS : (Seta j).coeff g ≠ 0 := by
            by_cases ha : a = 0
            · simpa [ha] using hq
            · simp [ha] at hq
          have hE := hex j g hS
          simp only [iSel, dif_pos hE]
          exact Classical.choose_spec hE
      · simp only [p', qvec_inr', hUA] at hq
        simp only [f, qvec_inr']
        exact hq
    · intro q q' hq hq' hqq
      rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩ <;> rcases q' with ⟨⟨a', j'⟩, g'⟩ | ⟨⟨k, k'⟩, g'⟩
      · simp only [p', qvec_inl', hproc, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at hq hq'
        simp only [f] at hqq
        by_cases h : (V' (Sum.inr a) j).coeff g ≠ 0 <;>
          by_cases h' : (V' (Sum.inr a') j').coeff g' ≠ 0
        · rw [if_pos h, if_pos h'] at hqq
          simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hqq
          obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
          rw [h1, h2, h3]
        · rw [if_pos h, if_neg h'] at hqq
          simp at hqq
        · rw [if_neg h, if_pos h'] at hqq
          simp at hqq
        · rw [if_neg h, if_neg h'] at hqq
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hqq
          obtain ⟨⟨_, h2⟩, h3⟩ := hqq
          push Not at h h'
          rw [h, zero_add] at hq
          rw [h', zero_add] at hq'
          have ha : a = 0 := by by_contra hc; simp [hc] at hq
          have ha' : a' = 0 := by by_contra hc; simp [hc] at hq'
          rw [ha, ha', h2, h3]
      · simp [f] at hqq
        split_ifs at hqq <;> simp at hqq
      · simp [f] at hqq
        split_ifs at hqq <;> simp at hqq
      · simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hqq
        obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
        simp only [Sum.inl.injEq, Sum.inr.injEq] at h1
        rw [h1, h2, h3]
  have hDX : lpD A B ≤ (hammingNorm p' : ℕ∞) := by
    unfold lpD cssDistance xDistance
    exact (min_le_left _ _).trans (iInf₂_le _ hlog)
  exact hDX.trans (by exact_mod_cast hwt)

/-- Part (ii) of Lemma 6. -/
lemma zlog_port_weight (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (z : LPQubit (Fin (d - 1)) (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) G → ZMod 2)
    (hz : IsZLogical (lpHX (repMat d) (mergeFactor d (row2 b₀ b₁)))
      (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁))) z)
    (hsupp : ∀ q, ¬ IsPortQubitI q → z q = 0)
    (s : LPQubit (Fin (d - 1)) (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) G → ZMod 2)
    (hs : s ∈ rowSpace (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁)))) :
    lpDZ (repMat d) (row2 b₀ b₁) ≤ (hammingNorm (z + s) : ℕ∞) := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj z
  obtain ⟨T, rfl⟩ := (L7_rsZ _ _ _).mp hs
  set A := (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) with hAdef
  have hVrep : ∀ i c, V i (Sum.inl c) = 0 := by
    intro i c
    ext g
    have := hsupp (Sum.inl ((i, Sum.inl c), g)) (by simp [IsPortQubitI])
    rw [qvec_inl'] at this
    rw [this]
    simp
  have hUrep : ∀ k c, U k (Sum.inl (Sum.inl c)) = 0 := by
    intro k c
    ext g
    have := hsupp (Sum.inr ((k, Sum.inl (Sum.inl c)), g)) (by simp [IsPortQubitI])
    rw [qvec_inr'] at this
    rw [this]
    simp
  have hUeta : ∀ k r, U k (Sum.inr r) = 0 := by
    intro k r
    ext g
    have := hsupp (Sum.inr ((k, Sum.inr r), g)) (by simp [IsPortQubitI])
    rw [qvec_inr'] at this
    rw [this]
    simp
  have hX := (L7_kerX A (mergeFactor d (row2 b₀ b₁)) V U).mp hz.1
  let Vp : Matrix (Fin d) (Fin 2) (GA G) := V.submatrix id Sum.inr
  let Up : Matrix (Fin (d - 1)) (Fin 1) (GA G) := U.submatrix id (fun l => Sum.inl (Sum.inr l))
  let t : Matrix (Fin d) (Fin 1) (GA G) := T.submatrix id (fun l => Sum.inl (Sum.inr l))
  have hkerp : A * Vp + Up * (row2 b₀ b₁) = 0 := by
    funext k j
    have := congrFun (congrFun hX k) (Sum.inr j)
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_merge_inr, hUeta, ite_self,
      add_zero] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_row2']
    rw [mul_apply] at this ⊢
    exact this
  let p' := qvec (Vp + t * (row2 b₀ b₁)) (Up + A * t)
  have hlog : IsZLogical (lpHX A (row2 b₀ b₁)) (lpHZ A (row2 b₀ b₁)) p' := by
    refine ⟨(L7_kerX A (row2 b₀ b₁) _ _).mpr ?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
      calc A * Vp + A * t * (row2 b₀ b₁) + (Up * (row2 b₀ b₁) + A * t * (row2 b₀ b₁))
          = (A * Vp + Up * (row2 b₀ b₁)) + (A * t * (row2 b₀ b₁) + A * t * (row2 b₀ b₁)) := by abel
        _ = 0 := by rw [hkerp, matrix_add_self, add_zero]
    · intro hmem
      obtain ⟨t', ht'⟩ := (L7_rsZ A (row2 b₀ b₁) _).mp hmem
      obtain ⟨h1, h2⟩ := qvec_inj ht'
      have h1' : Vp = (t' + t) * (row2 b₀ b₁) := by
        rw [Matrix.add_mul]; exact matrix_eq_of_add_eq h1
      have h2' : Up = A * (t' + t) := by
        rw [Matrix.mul_add]; exact matrix_eq_of_add_eq h2
      let T'' : Matrix (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G) := fun i r =>
        Sum.elim (fun r1 => Sum.elim (fun _ => 0) (fun l => (t' + t) i l) r1) (fun _ => 0) r
      have hV : V = T'' * (mergeFactor d (row2 b₀ b₁)) := by
        funext i c
        rcases c with c' | j
        · rw [mul_merge_inl, hVrep]
          have : T''.submatrix id (fun k => Sum.inl (Sum.inl k)) = 0 := by funext i k; rfl
          rw [this, Matrix.zero_mul]
          simp [T'']
        · rw [mul_merge_inr]
          have e := congrFun (congrFun h1' i) j
          rw [mul_row2'] at e
          simp only [Vp, Matrix.submatrix_apply, id] at e
          rw [e]
          have h1 : T'' i (Sum.inl (Sum.inr 0)) = (t' + t) i 0 := rfl
          have h2 : T'' i (Sum.inr 0) = 0 := rfl
          have h3 : row2 b₀ b₁ 0 j = ![b₀, b₁] j := rfl
          rw [h1, h2, h3, ite_self, add_zero]
      have hU : U = A * T'' := by
        funext k r
        rw [hAdef, repMat_mul]
        have hk := k.isLt
        have e1 : ∀ r, ext T'' k.val r = T'' ⟨k.val, by omega⟩ r := by
          intro r; simp [ext, show k.val < d by omega]
        have e2 : ∀ r, ext T'' (k.val + 1) r = T'' ⟨k.val + 1, by omega⟩ r := by
          intro r; simp [ext, show k.val + 1 < d by omega]
        rw [e1, e2]
        rcases r with (c | l) | r'
        · rw [hUrep]
          simp [T'']
        · have e := congrFun (congrFun h2' k) l
          rw [hAdef, repMat_mul] at e
          simp only [Up, Matrix.submatrix_apply, id] at e
          rw [e]
          simp only [ext, show k.val < d by omega, show k.val + 1 < d by omega, dif_pos]
          rfl
        · rw [hUeta]
          simp [T'']
      exact hz.2 ((L7_rsZ _ _ _).mpr ⟨T'', by rw [← hV, ← hU]⟩)
  -- weight comparison
  rw [← qvec_add]
  set V' := V + T * (mergeFactor d (row2 b₀ b₁)) with hV'
  set U' := U + A * T with hU'
  let tau : Fin d → GA G := fun i => T i (Sum.inr 0)
  have hport : ∀ i j, (Vp + t * (row2 b₀ b₁)) i j = V' i (Sum.inr j) + (if j = 0 then tau i else 0) := by
    intro i j
    simp only [hV', Matrix.add_apply, mul_merge_inr, mul_row2']
    simp only [Vp, t, Matrix.submatrix_apply, id, tau]
    have hB0 : row2 b₀ b₁ 0 j = ![b₀, b₁] j := rfl
    rw [hB0]
    have := GA_add_self (if j = 0 then T i (Sum.inr 0) else 0)
    calc V i (Sum.inr j) + T i (Sum.inl (Sum.inr 0)) * ![b₀, b₁] j
        = V i (Sum.inr j) + T i (Sum.inl (Sum.inr 0)) * ![b₀, b₁] j +
          ((if j = 0 then T i (Sum.inr 0) else 0) + (if j = 0 then T i (Sum.inr 0) else 0)) := by
          rw [this, add_zero]
      _ = _ := by abel
  have hrow : ∀ i, ∑ c : Fin d, V' i (Sum.inl c) = tau i := by
    intro i
    simp only [hV', Matrix.add_apply, hVrep, zero_add, mul_merge_inl]
    rw [Finset.sum_add_distrib, rowsum_mul_repMat, zero_add]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
    · simp [tau]
    · intro c _ hc
      have : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [this]
    · simp
  have hUp : ∀ k l, (Up + A * t) k l = U' k (Sum.inl (Sum.inr l)) := by
    intro k l
    simp only [hU', Matrix.add_apply, Up, t, Matrix.submatrix_apply, id]
    congr 1
  have hex : ∀ i g, (tau i).coeff g ≠ 0 → ∃ c : Fin d, (V' i (Sum.inl c)).coeff g ≠ 0 := by
    intro i g h
    rw [← hrow i, coeff_fsum] at h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨c, hc⟩
  let cSel : Fin d → G → Fin d := fun i g =>
    if h : ∃ c : Fin d, (V' i (Sum.inl c)).coeff g ≠ 0 then Classical.choose h else ⟨0, by omega⟩
  let f : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G →
      LPQubit (Fin (d - 1)) (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) G := fun q =>
    match q with
    | Sum.inl ((i, j), g) => if (V' i (Sum.inr j)).coeff g ≠ 0 then Sum.inl ((i, Sum.inr j), g)
        else Sum.inl ((i, Sum.inl (cSel i g)), g)
    | Sum.inr ((k, l), g) => Sum.inr ((k, Sum.inl (Sum.inr l)), g)
  have hwt : hammingNorm p' ≤ hammingNorm (qvec V' U') := by
    apply wt_le_of_inj p' (qvec V' U') f
    · intro q hq
      rcases q with ⟨⟨i, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩
      · simp only [p', qvec_inl', hport, MonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply] at hq
        simp only [f]
        by_cases h : (V' i (Sum.inr j)).coeff g ≠ 0
        · rw [if_pos h, qvec_inl']
          exact h
        · rw [if_neg h, qvec_inl']
          push Not at h
          rw [h, zero_add] at hq
          have hS : (tau i).coeff g ≠ 0 := by
            by_cases hj : j = 0
            · simpa [hj] using hq
            · simp [hj] at hq
          have hE := hex i g hS
          simp only [cSel, dif_pos hE]
          exact Classical.choose_spec hE
      · simp only [p', qvec_inr', hUp] at hq
        simp only [f, qvec_inr']
        exact hq
    · intro q q' hq hq' hqq
      rcases q with ⟨⟨i, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩ <;> rcases q' with ⟨⟨i', j'⟩, g'⟩ | ⟨⟨k', l'⟩, g'⟩
      · simp only [p', qvec_inl', hport, MonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply] at hq hq'
        simp only [f] at hqq
        by_cases h : (V' i (Sum.inr j)).coeff g ≠ 0 <;>
          by_cases h' : (V' i' (Sum.inr j')).coeff g' ≠ 0
        · rw [if_pos h, if_pos h'] at hqq
          simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hqq
          obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
          rw [h1, h2, h3]
        · rw [if_pos h, if_neg h'] at hqq
          simp at hqq
        · rw [if_neg h, if_pos h'] at hqq
          simp at hqq
        · rw [if_neg h, if_neg h'] at hqq
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hqq
          obtain ⟨⟨h1, _⟩, h3⟩ := hqq
          push Not at h h'
          rw [h, zero_add] at hq
          rw [h', zero_add] at hq'
          have hj : j = 0 := by by_contra hc; simp [hc] at hq
          have hj' : j' = 0 := by by_contra hc; simp [hc] at hq'
          rw [h1, hj, hj', h3]
      · simp [f] at hqq
        split_ifs at hqq <;> simp at hqq
      · simp [f] at hqq
        split_ifs at hqq <;> simp at hqq
      · simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hqq
        obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
        simp only [Sum.inl.injEq, Sum.inr.injEq] at h2
        rw [h1, h2, h3]
  have hDZ : lpDZ A (row2 b₀ b₁) ≤ (hammingNorm p' : ℕ∞) := by
    unfold lpDZ zDistance
    exact iInf₂_le _ hlog
  exact hDZ.trans (by exact_mod_cast hwt)

lemma telescope_U {d : ℕ} {n : Type*} (U : Matrix (Fin (d - 1)) n (GA G)) (r : n) (k : ℕ)
    (hk : k < d - 1) :
    ∑ m ∈ Finset.range (k + 1), (ext U m r + (if 0 < m then ext U (m - 1) r else 0)) = ext U k r := by
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ' (fun m => if 0 < m then ext U (m - 1) r else 0)]
  simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
  rw [Finset.sum_range_succ]
  have := GA_add_self (∑ x ∈ Finset.range k, ext U x r)
  calc ∑ x ∈ Finset.range k, ext U x r + ext U k r + ∑ x ∈ Finset.range k, ext U x r
      = ext U k r + (∑ x ∈ Finset.range k, ext U x r + ∑ x ∈ Finset.range k, ext U x r) := by abel
    _ = ext U k r := by rw [this, add_zero]

/-- Part (i) of Lemma 5: cleaning onto the processor qubits. -/
lemma clean_processor (a₀ a₁ b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) *ᵥ x = 0) :
    ∃ x', x' - x ∈ rowSpace (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) ∧
      ∀ q, ¬ IsProcessorQubitII q → x' q = 0 := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hZ := (L7_kerZ _ _ V U).mp hx
  let Vrep : Matrix (Fin d) (Fin 2) (GA G) := V.submatrix Sum.inl id
  let Urep : Matrix (Fin (d - 1)) (Fin 1) (GA G) := U.submatrix (fun k => Sum.inl (Sum.inl k)) id
  let Ueta : GA G := U (Sum.inr 0) 0
  have hVB : ∀ (c : Fin d ⊕ Fin 2), (V * conjT (row2 b₀ b₁)) c 0 =
      ∑ j, V c j * star (![b₀, b₁] j) := by
    intro c
    rw [mul_apply]
    rfl
  have hrowEq : ∀ i : Fin d, ∑ j, Vrep i j * star (![b₀, b₁] j) =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * Urep) i 0 +
        (if i.val = 0 then Ueta else 0) := by
    intro i
    have := congrFun (congrFun hZ (Sum.inl i)) 0
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_conjT_inl, hVB] at this
    exact GA_eq_of_add_eq_zero this
  let Seta : Fin 2 → GA G := fun j => ∑ i, Vrep i j
  let P : ℕ → Fin 2 → GA G := fun m j => ∑ l ∈ Finset.range (m + 1), ext Vrep l j
  let S : Matrix ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin 2) (GA G) := fun r j =>
    Sum.elim (fun r1 => Sum.elim (fun k => Seta j + P k.val j) (fun _ => 0) r1) (fun _ => Seta j) r
  have hSrep : S.submatrix (fun k => Sum.inl (Sum.inl k)) id = fun k j => Seta j + P k.val j := by
    funext k j; rfl
  have hextS : ∀ m j, ext (S.submatrix (fun k => Sum.inl (Sum.inl k)) id) m j =
      if m < d - 1 then Seta j + P m j else 0 := by
    intro m j
    rw [hSrep]
    by_cases hm : m < d - 1
    · simp [ext, hm]
    · simp [ext, hm]
  have hSetaSum : ∀ j, ∑ l ∈ Finset.range d, ext Vrep l j = Seta j := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun l => ext Vrep l j) d]
    exact Finset.sum_congr rfl (fun i _ => ext_fin Vrep i j)
  -- the three cleaning identities
  have hK1 : ∀ i j, V (Sum.inl i) j + (conjT (mergeFactor d (row2 a₀ a₁)) * S) (Sum.inl i) j = 0 := by
    intro i j
    rw [merge_conjT_inl, conjT_repMat_mul, hextS]
    have hi := i.isLt
    have hV : V (Sum.inl i) j = ext Vrep i.val j := (ext_fin Vrep i j).symm
    rw [hV]
    have hS0 : S (Sum.inr 0) j = Seta j := rfl
    rw [hS0]
    by_cases hlt : i.val < d - 1
    · rw [if_pos hlt]
      by_cases h0 : 0 < i.val
      · rw [if_pos h0, hextS, if_pos (by omega), if_neg (by omega), add_zero]
        have eP1 : P i.val j = ∑ x ∈ Finset.range i.val, ext Vrep x j + ext Vrep i.val j := by
          simp only [P]; rw [Finset.sum_range_succ]
        have eP2 : P (i.val - 1) j = ∑ x ∈ Finset.range i.val, ext Vrep x j := by
          simp only [P]; rw [show i.val - 1 + 1 = i.val by omega]
        rw [eP1, eP2]
        have h1 := GA_add_self (Seta j)
        have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext Vrep x j)
        have h3 := GA_add_self (ext Vrep i.val j)
        calc ext Vrep i.val j + (Seta j + (∑ x ∈ Finset.range i.val, ext Vrep x j + ext Vrep i.val j)
            + (Seta j + ∑ x ∈ Finset.range i.val, ext Vrep x j))
            = (ext Vrep i.val j + ext Vrep i.val j) + (Seta j + Seta j) +
              (∑ x ∈ Finset.range i.val, ext Vrep x j + ∑ x ∈ Finset.range i.val, ext Vrep x j) := by
              abel
          _ = 0 := by rw [h1, h2, h3]; simp
      · have hi0 : i.val = 0 := by omega
        rw [if_neg h0, hi0, if_pos rfl]
        simp only [P, zero_add, Finset.sum_range_one]
        have h1 := GA_add_self (Seta j)
        have h3 := GA_add_self (ext Vrep 0 j)
        calc ext Vrep 0 j + (Seta j + ext Vrep 0 j + 0 + Seta j)
            = (ext Vrep 0 j + ext Vrep 0 j) + (Seta j + Seta j) := by abel
          _ = 0 := by rw [h1, h3, add_zero]
    · rw [if_neg hlt, zero_add]
      have hi' : i.val = d - 1 := by omega
      by_cases h0 : 0 < i.val
      · rw [if_pos h0, hextS, if_pos (by omega), if_neg (by omega), add_zero]
        simp only [P, show i.val - 1 + 1 = i.val by omega]
        have hsum := hSetaSum j
        have hr : Finset.range d = Finset.range (d - 1 + 1) := by congr 1; omega
        rw [hr, Finset.sum_range_succ] at hsum
        rw [hi', ← hsum]
        have h2 := GA_add_self (∑ x ∈ Finset.range (d - 1), ext Vrep x j)
        have h3 := GA_add_self (ext Vrep (d - 1) j)
        calc ext Vrep (d - 1) j + (∑ x ∈ Finset.range (d - 1), ext Vrep x j + ext Vrep (d - 1) j +
              ∑ x ∈ Finset.range (d - 1), ext Vrep x j)
            = (ext Vrep (d - 1) j + ext Vrep (d - 1) j) +
              (∑ x ∈ Finset.range (d - 1), ext Vrep x j + ∑ x ∈ Finset.range (d - 1), ext Vrep x j) := by
              abel
          _ = 0 := by rw [h2, h3, add_zero]
      · have hi0 : i.val = 0 := by omega
        rw [if_neg h0, hi0, if_pos rfl, zero_add]
        have hd1 : d = 1 := by omega
        have hsum := hSetaSum j
        have hr : Finset.range d = Finset.range 1 := by rw [hd1]
        rw [hr, Finset.sum_range_one] at hsum
        rw [hsum]
        exact GA_add_self _
  have hSetaB : ∑ j, Seta j * star (![b₀, b₁] j) = Ueta := by
    have e : ∑ j, Seta j * star (![b₀, b₁] j) = ∑ i, ∑ j, Vrep i j * star (![b₀, b₁] j) := by
      simp only [Seta, Finset.sum_mul]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl (fun i _ => hrowEq i), Finset.sum_add_distrib,
      colsum_conjT_repMat hd Urep 0, zero_add]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
    · simp
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  have hPB : ∀ k : Fin (d - 1), ∑ j, P k.val j * star (![b₀, b₁] j) = Urep k 0 + Ueta := by
    intro k
    have hk := k.isLt
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ m ∈ Finset.range (k.val + 1), ∑ j, ext Vrep m j * star (![b₀, b₁] j) =
        (ext Urep m 0 + (if 0 < m then ext Urep (m - 1) 0 else 0)) + (if m = 0 then Ueta else 0) := by
      intro m hm
      have hm' : m < d := by simp at hm; omega
      have := hrowEq ⟨m, hm'⟩
      rw [conjT_repMat_mul] at this
      simp only at this
      rw [← this]
      exact Finset.sum_congr rfl (fun j _ => by rw [← ext_fin Vrep ⟨m, hm'⟩ j])
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, telescope_U Urep 0 k.val hk, ext_fin,
      Finset.sum_ite_eq']
    simp
  have hK2 : ∀ k, U (Sum.inl (Sum.inl k)) 0 + (S * conjT (row2 b₀ b₁)) (Sum.inl (Sum.inl k)) 0 = 0 := by
    intro k
    rw [mul_apply]
    have e : ∑ j, S (Sum.inl (Sum.inl k)) j * conjT (row2 b₀ b₁) j 0 =
        ∑ j, Seta j * star (![b₀, b₁] j) + ∑ j, P k.val j * star (![b₀, b₁] j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      show (Seta j + P k.val j) * star (row2 b₀ b₁ 0 j) = _
      rw [add_mul]
      rfl
    rw [e, hSetaB, hPB]
    have h1 := GA_add_self Ueta
    have h2 := GA_add_self (Urep k 0)
    calc U (Sum.inl (Sum.inl k)) 0 + (Ueta + (Urep k 0 + Ueta))
        = (Urep k 0 + Urep k 0) + (Ueta + Ueta) := by simp only [Urep, Matrix.submatrix_apply, id]; abel
      _ = 0 := by rw [h1, h2, add_zero]
  have hK3 : U (Sum.inr 0) 0 + (S * conjT (row2 b₀ b₁)) (Sum.inr 0) 0 = 0 := by
    rw [mul_apply]
    have e : ∑ j, S (Sum.inr 0) j * conjT (row2 b₀ b₁) j 0 = ∑ j, Seta j * star (![b₀, b₁] j) := by
      rfl
    rw [e, hSetaB]
    exact GA_add_self _
  refine ⟨qvec V U + qvec (conjT (mergeFactor d (row2 a₀ a₁)) * S) (S * conjT (row2 b₀ b₁)), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (L7_rsX _ _ _).mpr ⟨S, rfl⟩
  · intro q hq
    rw [← qvec_add]
    rcases q with ⟨⟨c, j⟩, g⟩ | ⟨⟨r, l⟩, g⟩
    · rcases c with i | a
      · rw [qvec_inl']
        simp only [Matrix.add_apply]
        rw [hK1]
        simp
      · exact absurd ⟨a, rfl⟩ hq
    · have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      rcases r with (k | l') | r'
      · rw [qvec_inr']
        simp only [Matrix.add_apply]
        rw [hK2]
        simp
      · exact absurd ⟨l', rfl⟩ hq
      · have hr : r' = 0 := Subsingleton.elim _ _
        subst hr
        rw [qvec_inr']
        simp only [Matrix.add_apply]
        rw [hK3]
        simp

lemma mul_repMat_eq {d : ℕ} {ι : Type*} (X : Matrix ι (Fin (d - 1)) (GA G)) (i : ι) (c : Fin d) :
    (X * (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))) i c =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * X.transpose) c i := by
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [conjT, Matrix.transpose_apply, repMat]
  split_ifs
  · rw [star_one', mul_one, one_mul]
  · rw [star_zero', mul_zero, zero_mul]

/-- A pure sequence identity behind the cleaning of a repetition block. -/
lemma seq_clean (d : ℕ) (hd : 1 ≤ d) (f : ℕ → GA G) (τ : GA G)
    (hτ : ∑ m ∈ Finset.range d, f m = τ) (c : ℕ) (hc : c < d) :
    f c + ((if c < d - 1 then τ + ∑ l ∈ Finset.range (c + 1), f l else 0) +
      (if 0 < c then (if c - 1 < d - 1 then τ + ∑ l ∈ Finset.range (c - 1 + 1), f l else 0) else 0) +
      (if c = 0 then τ else 0)) = 0 := by
  by_cases hlt : c < d - 1
  · rw [if_pos hlt]
    by_cases h0 : 0 < c
    · rw [if_pos h0, if_pos (by omega), if_neg (by omega), add_zero,
        show c - 1 + 1 = c by omega, Finset.sum_range_succ]
      have h1 := GA_add_self τ
      have h2 := GA_add_self (∑ x ∈ Finset.range c, f x)
      have h3 := GA_add_self (f c)
      calc f c + (τ + (∑ x ∈ Finset.range c, f x + f c) + (τ + ∑ x ∈ Finset.range c, f x))
          = (f c + f c) + (τ + τ) + (∑ x ∈ Finset.range c, f x + ∑ x ∈ Finset.range c, f x) := by
            abel
        _ = 0 := by rw [h1, h2, h3]; simp
    · have hc0 : c = 0 := by omega
      subst hc0
      simp only [lt_irrefl, if_false, if_true, zero_add, Finset.sum_range_one, add_zero]
      have h1 := GA_add_self τ
      have h3 := GA_add_self (f 0)
      calc f 0 + (τ + f 0 + τ) = (f 0 + f 0) + (τ + τ) := by abel
        _ = 0 := by rw [h1, h3, add_zero]
  · rw [if_neg hlt, zero_add]
    have hc' : c = d - 1 := by omega
    by_cases h0 : 0 < c
    · rw [if_pos h0, if_pos (by omega), if_neg (by omega), add_zero, show c - 1 + 1 = c by omega]
      have hr : Finset.range d = Finset.range (d - 1 + 1) := by congr 1; omega
      rw [hr, Finset.sum_range_succ] at hτ
      rw [hc', ← hτ]
      have h2 := GA_add_self (∑ x ∈ Finset.range (d - 1), f x)
      have h3 := GA_add_self (f (d - 1))
      calc f (d - 1) + (∑ x ∈ Finset.range (d - 1), f x + f (d - 1) + ∑ x ∈ Finset.range (d - 1), f x)
          = (f (d - 1) + f (d - 1)) +
            (∑ x ∈ Finset.range (d - 1), f x + ∑ x ∈ Finset.range (d - 1), f x) := by abel
        _ = 0 := by rw [h2, h3, add_zero]
    · have hc0 : c = 0 := by omega
      subst hc0
      rw [if_neg h0, if_pos rfl, zero_add]
      have hd1 : d = 1 := by omega
      have hr : Finset.range d = Finset.range 1 := by rw [hd1]
      rw [hr, Finset.sum_range_one] at hτ
      rw [hτ]
      exact GA_add_self _

/-- Data of the port cleaning. -/
def pTau {d : ℕ} (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G)) (i : Fin d) : GA G :=
  ∑ c, V i (Sum.inl c)

def pF {d : ℕ} (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G)) (i : Fin d) (m : ℕ) : GA G :=
  if h : m < d then V i (Sum.inl ⟨m, h⟩) else 0

def pQ {d : ℕ} (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G)) (i : Fin d) (m : ℕ) : GA G :=
  ∑ l ∈ Finset.range (m + 1), pF V i l

def pT {d : ℕ} (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G)) :
    Matrix (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G) := fun i r =>
  Sum.elim (fun r1 => Sum.elim (fun k => pTau V i + pQ V i k.val) (fun _ => 0) r1) (fun _ => pTau V i) r

lemma pF_sum {d : ℕ} (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G)) (i : Fin d) :
    ∑ m ∈ Finset.range d, pF V i m = pTau V i := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => pF V i m) d]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [pF, c.isLt]

lemma port_P1 (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d) (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G))
    (i : Fin d) (c : Fin d) :
    V i (Sum.inl c) + (pT V * mergeFactor d (row2 b₀ b₁)) i (Sum.inl c) = 0 := by
  rw [mul_merge_inl, mul_repMat_eq, conjT_repMat_mul]
  have hc := c.isLt
  have hV : V i (Sum.inl c) = pF V i c.val := by simp [pF, hc]
  have hE : ∀ m, ext (pT V |>.submatrix id (fun k => Sum.inl (Sum.inl k))).transpose m i =
      if m < d - 1 then pTau V i + ∑ l ∈ Finset.range (m + 1), pF V i l else 0 := by
    intro m
    by_cases hm : m < d - 1
    · simp [ext, hm, pT, pQ, Matrix.transpose_apply]
    · simp [ext, hm]
  have hT0 : pT V i (Sum.inr 0) = pTau V i := rfl
  rw [hV, hE, hE, hT0]
  have key := seq_clean d hd (pF V i) (pTau V i) (pF_sum V i) c.val hc
  have hcond : (c.val = 0) = ((c : ℕ) = 0) := rfl
  simpa [add_assoc] using key

lemma port_hD (b₀ b₁ : GA G) (d : ℕ) (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G))
    (U : Matrix (Fin (d - 1)) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G))
    (hX : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V + U * mergeFactor d (row2 b₀ b₁) = 0)
    (k : Fin (d - 1)) (c : Fin d) :
    V ⟨k.val, by omega⟩ (Sum.inl c) + V ⟨k.val + 1, by omega⟩ (Sum.inl c) =
      (U.submatrix id (fun c => Sum.inl (Sum.inl c)) * (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))) k c +
        (if c.val = 0 then U k (Sum.inr 0) else 0) := by
  have hk := k.isLt
  have := congrFun (congrFun hX k) (Sum.inl c)
  simp only [Matrix.add_apply, Matrix.zero_apply, repMat_mul, mul_merge_inl] at this
  have e1 : ext V k.val (Sum.inl c) = V ⟨k.val, by omega⟩ (Sum.inl c) := by
    simp [ext, show k.val < d by omega]
  have e2 : ext V (k.val + 1) (Sum.inl c) = V ⟨k.val + 1, by omega⟩ (Sum.inl c) := by
    simp [ext, show k.val + 1 < d by omega]
  rw [e1, e2] at this
  exact GA_eq_of_add_eq_zero this

lemma port_htau2 (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d) (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G))
    (U : Matrix (Fin (d - 1)) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G))
    (hX : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V + U * mergeFactor d (row2 b₀ b₁) = 0)
    (k : Fin (d - 1)) :
    pTau V ⟨k.val, by omega⟩ + pTau V ⟨k.val + 1, by omega⟩ = U k (Sum.inr 0) := by
  have hk := k.isLt
  simp only [pTau]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun c _ => port_hD b₀ b₁ d V U hX k c),
    Finset.sum_add_distrib, rowsum_mul_repMat, zero_add]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
  · simp
  · intro c _ hc
    have : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [this]
  · simp

lemma port_hQ2 (b₀ b₁ : GA G) (d : ℕ) (V : Matrix (Fin d) (Fin d ⊕ Fin 2) (GA G))
    (U : Matrix (Fin (d - 1)) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (GA G))
    (hX : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V + U * mergeFactor d (row2 b₀ b₁) = 0)
    (k : Fin (d - 1)) (c' : Fin (d - 1)) :
    pQ V ⟨k.val, by omega⟩ c'.val + pQ V ⟨k.val + 1, by omega⟩ c'.val =
      U k (Sum.inl (Sum.inl c')) + U k (Sum.inr 0) := by
  have hk := k.isLt
  have hc' := c'.isLt
  simp only [pQ]
  rw [← Finset.sum_add_distrib]
  have e : ∀ m ∈ Finset.range (c'.val + 1), pF V ⟨k.val, by omega⟩ m + pF V ⟨k.val + 1, by omega⟩ m =
      (ext (U.submatrix id (fun c => Sum.inl (Sum.inl c))).transpose m k +
        (if 0 < m then ext (U.submatrix id (fun c => Sum.inl (Sum.inl c))).transpose (m - 1) k else 0)) +
        (if m = 0 then U k (Sum.inr 0) else 0) := by
    intro m hm
    have hm' : m < d := by simp at hm; omega
    have := port_hD b₀ b₁ d V U hX k ⟨m, hm'⟩
    rw [mul_repMat_eq, conjT_repMat_mul] at this
    simp only at this
    simp only [pF, hm', dif_pos]
    rw [this]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    telescope_U (U.submatrix id (fun c => Sum.inl (Sum.inl c))).transpose k c'.val hc',
    Finset.sum_ite_eq']
  simp [ext, hc']

/-- Part (ii) of Lemma 5: cleaning onto the port qubits. -/
lemma clean_port (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (z : LPQubit (Fin (d - 1)) (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) G → ZMod 2)
    (hz : lpHX (repMat d) (mergeFactor d (row2 b₀ b₁)) *ᵥ z = 0) :
    ∃ z', z' - z ∈ rowSpace (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁))) ∧
      ∀ q, ¬ IsPortQubitI q → z' q = 0 := by
  obtain ⟨V, U, rfl⟩ := qvec_surj z
  have hX := (L7_kerX _ _ V U).mp hz
  have hP2 : ∀ k c', U k (Sum.inl (Sum.inl c')) +
      ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * pT V) k (Sum.inl (Sum.inl c')) = 0 := by
    intro k c'
    have hk := k.isLt
    rw [repMat_mul]
    have e1 : ext (pT V) k.val (Sum.inl (Sum.inl c')) =
        pTau V ⟨k.val, by omega⟩ + pQ V ⟨k.val, by omega⟩ c'.val := by
      simp [ext, show k.val < d by omega, pT]
    have e2 : ext (pT V) (k.val + 1) (Sum.inl (Sum.inl c')) =
        pTau V ⟨k.val + 1, by omega⟩ + pQ V ⟨k.val + 1, by omega⟩ c'.val := by
      simp [ext, show k.val + 1 < d by omega, pT]
    rw [e1, e2]
    have h := port_htau2 b₀ b₁ d hd V U hX k
    have h' := port_hQ2 b₀ b₁ d V U hX k c'
    calc U k (Sum.inl (Sum.inl c')) + (pTau V ⟨k.val, by omega⟩ + pQ V ⟨k.val, by omega⟩ c'.val +
          (pTau V ⟨k.val + 1, by omega⟩ + pQ V ⟨k.val + 1, by omega⟩ c'.val))
        = U k (Sum.inl (Sum.inl c')) + (pTau V ⟨k.val, by omega⟩ + pTau V ⟨k.val + 1, by omega⟩) +
          (pQ V ⟨k.val, by omega⟩ c'.val + pQ V ⟨k.val + 1, by omega⟩ c'.val) := by abel
      _ = (U k (Sum.inl (Sum.inl c')) + U k (Sum.inl (Sum.inl c'))) +
          (U k (Sum.inr 0) + U k (Sum.inr 0)) := by rw [h, h']; abel
      _ = 0 := by rw [GA_add_self, GA_add_self, add_zero]
  have hP3 : ∀ k, U k (Sum.inr 0) +
      ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * pT V) k (Sum.inr 0) = 0 := by
    intro k
    have hk := k.isLt
    rw [repMat_mul]
    have e1 : ext (pT V) k.val (Sum.inr 0) = pTau V ⟨k.val, by omega⟩ := by
      simp [ext, show k.val < d by omega, pT]
    have e2 : ext (pT V) (k.val + 1) (Sum.inr 0) = pTau V ⟨k.val + 1, by omega⟩ := by
      simp [ext, show k.val + 1 < d by omega, pT]
    rw [e1, e2, port_htau2 b₀ b₁ d hd V U hX k]
    exact GA_add_self _
  refine ⟨qvec V U + qvec (pT V * mergeFactor d (row2 b₀ b₁))
    ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * pT V), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (L7_rsZ _ _ _).mpr ⟨pT V, rfl⟩
  · intro q hq
    rw [← qvec_add]
    rcases q with ⟨⟨i, c⟩, g⟩ | ⟨⟨k, r⟩, g⟩
    · rcases c with c' | j
      · rw [qvec_inl']
        simp only [Matrix.add_apply]
        rw [port_P1 b₀ b₁ d hd V i c']
        simp
      · exact absurd ⟨j, rfl⟩ hq
    · rcases r with (c' | l') | r'
      · rw [qvec_inr']
        simp only [Matrix.add_apply]
        rw [hP2]
        simp
      · exact absurd ⟨l', rfl⟩ hq
      · have hr : r' = 0 := Subsingleton.elim _ _
        subst hr
        rw [qvec_inr']
        simp only [Matrix.add_apply]
        rw [hP3]
        simp

/-- Every nontrivial `Z̄` logical of `LP(Rep(d), M)` has weight at least `d`. -/
lemma zlog_rep_gen {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : Matrix m₂ n₂ (GA G)) (d : ℕ)
    (z : LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G → ZMod 2)
    (hz : IsZLogical (lpHX (repMat d) M) (lpHZ (repMat d) M) z) : d ≤ hammingNorm z := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj z
  have hX := (L7_kerX (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) M V U).mp hz.1
  have hk : ∀ m : ℕ, m + 1 < d → ∀ c : n₂,
      ext V (m + 1) c = ext V m c + ∑ r, ext U m r * M r c := by
    intro m hm c
    have := congrFun (congrFun hX ⟨m, by omega⟩) c
    simp only [Matrix.add_apply, repMat_mul, Matrix.zero_apply] at this
    rw [mul_apply] at this
    have e : ∀ r, ext U m r = U ⟨m, by omega⟩ r := by intro r; simp [ext, show m < d - 1 by omega]
    simp only [e]
    exact GA_eq_of_add_eq_zero (by rw [← this]; abel)
  let s : ℕ → m₂ → GA G := fun m r => ∑ l ∈ Finset.range m, ext U l r
  have hs : ∀ m : ℕ, m < d → ∀ c : n₂, ext V m c = ext V 0 c + ∑ r, s m r * M r c := by
    intro m
    induction m with
    | zero => intro _ c; simp [s]
    | succ m ih =>
      intro hm c
      rw [hk m hm c, ih (by omega) c]
      simp only [s, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
      abel
  have hrow : ∀ i : Fin d, ∃ c : n₂, V i c ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    have hV0 : ∀ c, ext V 0 c = ∑ r, s i.val r * M r c := by
      intro c
      have := hs i.val i.isLt c
      rw [ext_fin, hc c] at this
      exact GA_eq_of_add_eq_zero this.symm
    let T : Matrix (Fin d) m₂ (GA G) := fun m r => s m.val r + s i.val r
    have hTM : V = T * M := by
      funext m c
      rw [mul_apply, ← ext_fin V m c, hs m.val m.isLt c, hV0 c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [T, add_mul]
      abel
    have hAT : U = (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T := by
      funext k r
      rw [repMat_mul]
      have e1 : ext T k.val r = s k.val r + s i.val r := by
        simp [ext, show k.val < d by omega, T]
      have e2 : ext T (k.val + 1) r = s (k.val + 1) r + s i.val r := by
        simp [ext, show k.val + 1 < d by omega, T]
      rw [e1, e2]
      simp only [s, Finset.sum_range_succ]
      have h1 := GA_add_self (∑ x ∈ Finset.range k.val, ext U x r)
      have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext U x r)
      rw [← ext_fin U k r]
      calc ext U k.val r = ext U k.val r + (∑ x ∈ Finset.range k.val, ext U x r +
            ∑ x ∈ Finset.range k.val, ext U x r) + (∑ x ∈ Finset.range i.val, ext U x r +
            ∑ x ∈ Finset.range i.val, ext U x r) := by rw [h1, h2]; simp
        _ = _ := by abel
    exact hz.2 ((L7_rsZ _ _ _).mpr ⟨T, by rw [← hTM, ← hAT]⟩)
  have hsel : ∀ i : Fin d, ∃ c : n₂, ∃ g : G, (V i c).coeff g ≠ 0 := by
    intro i
    obtain ⟨c, hc⟩ := hrow i
    obtain ⟨g, hg⟩ := ext_coeff_ne hc
    exact ⟨c, g, hg⟩
  choose cf gf hcg using hsel
  let f : Fin d → LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G := fun i => Sum.inl ((i, cf i), gf i)
  have hinj : Function.Injective f := by
    intro i i' h
    simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1.1
  unfold hammingNorm
  calc d = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hinj]; simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact hcg i

/-- `d(R(Rep(d))) ≥ d`. -/
lemma dR_rep_ge (d : ℕ) (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ dR (repMat (G := G) d) := by
  unfold dR codeDistance
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hv0 => ?_
  classical
  let w : Fin d → GA G := fun c => ofBin (fun g => v (c, g))
  have hbw : bvec w = v := by
    funext q
    simp [bvec, w, ofBin_coeff]
  have hrow : ∀ k, ∑ c, w c * star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k c) = 0 := by
    intro k
    ext h
    rw [← matR_mulVec_gen, hbw, hv]
    rfl
  have hconst : ∀ m : ℕ, ∀ hm : m < d, w ⟨m, hm⟩ = w ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have := hrow ⟨m, by omega⟩
      rw [sum_mul_star_repMat] at this
      rw [← ih (by omega)]
      exact (GA_eq_of_add_eq_zero this).symm
  have h0 : w ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    apply hv0
    rw [← hbw]
    funext q
    obtain ⟨c, g⟩ := q
    simp only [bvec, Pi.zero_apply]
    rw [show c = ⟨c.val, c.isLt⟩ from rfl, hconst c.val c.isLt, h0]
    simp
  have hsel : ∀ c : Fin d, ∃ g, (w c).coeff g ≠ 0 := by
    intro c
    rw [show c = ⟨c.val, c.isLt⟩ from rfl, hconst c.val c.isLt]
    exact ext_coeff_ne h0
  choose gf hgf using hsel
  let f : Fin d → Fin d × G := fun c => (c, gf c)
  have hf : Function.Injective f := by
    intro c c' h
    simp only [f, Prod.mk.injEq] at h
    exact h.1
  have : d ≤ hammingNorm v := by
    unfold hammingNorm
    calc d = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf]; simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨c, rfl⟩ := hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rw [← hbw]
        exact hgf c
  exact_mod_cast this

/-- The antipode is anti-multiplicative. -/
lemma star_mul' (x y : GA G) : star (x * y) = star y * star x := by
  ext g
  rw [star_coeff, mul_coeff, mul_coeff]
  simp only [star_coeff]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a => ?_)
  have e1 : (g * a)⁻¹ = a⁻¹ * g⁻¹ := _root_.mul_inv_rev g a
  have e2 : (a⁻¹ * g⁻¹ * g)⁻¹ = a := by rw [mul_assoc, inv_mul_cancel, mul_one, inv_inv]
  simp only [Equiv.coe_mulLeft]
  rw [e1, e2, mul_comm]

lemma left_cancel_star {a : GA G} (ha : IsUnit (Lrep a)) {s : GA G} (hs : star a * s = 0) :
    s = 0 := by
  obtain ⟨u, hu⟩ := ha
  -- a right inverse of `a`
  let y : G → ZMod 2 := (↑u⁻¹ : Matrix G G (ZMod 2)) *ᵥ (fun h => (1 : GA G).coeff h)
  have hb : a * ofBin y = 1 := by
    ext g
    rw [mul_coeff_right]
    simp only [ofBin_coeff]
    have : (Lrep a *ᵥ y) g = (1 : GA G).coeff g := by
      simp only [y, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
    rw [← this]
    simp only [mulVec, dotProduct, Lrep, leftReg]
  have e : star (ofBin y) * star a = 1 := by rw [← star_mul', hb, star_one']
  calc s = star (ofBin y) * star a * s := by rw [e, one_mul]
    _ = star (ofBin y) * (star a * s) := by rw [mul_assoc]
    _ = 0 := by rw [hs, mul_zero]

/-- `d_X(LP(A, B)) ≤ d_B` for `A = [a₀ a₁]` with `L(a₁)` invertible. -/
lemma lpDX_le_dR (a₀ a₁ b₀ b₁ : GA G) (ha : IsUnit (Lrep a₁)) :
    lpDX (row2 a₀ a₁) (row2 b₀ b₁) ≤ dR (row2 b₀ b₁) := by
  classical
  unfold lpDX xDistance dR codeDistance
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hv0 => ?_
  let w : Fin 2 → GA G := fun j => ofBin (fun g => v (j, g))
  have hbw : bvec w = v := by
    funext q
    simp [bvec, w, ofBin_coeff]
  have hw : ∑ j, w j * star (![b₀, b₁] j) = 0 := by
    ext h
    show (∑ j, w j * star (row2 b₀ b₁ 0 j)).coeff h = _
    rw [← matR_mulVec_gen (row2 b₀ b₁) w 0 h, hbw, hv]
    rfl
  let V : Matrix (Fin 2) (Fin 2) (GA G) := fun a j => if a = 0 then w j else 0
  have hlog : IsXLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
      (qvec V 0) := by
    refine ⟨(L7_kerZ _ _ V 0).mpr ?_, ?_⟩
    · funext a l
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero]
      rw [mul_apply]
      by_cases ha0 : a = 0
      · simp only [V, ha0, if_true]
        exact hw
      · simp [V, ha0]
    · intro hmem
      obtain ⟨S, hS⟩ := (L7_rsX _ _ _).mp hmem
      obtain ⟨hV, -⟩ := qvec_inj hS
      have hS0 : ∀ j, S 0 j = 0 := by
        intro j
        have e := congrFun (congrFun hV 1) j
        rw [mul_apply, Fin.sum_univ_one] at e
        have h1 : V 1 j = 0 := by simp [V]
        rw [h1] at e
        exact left_cancel_star ha e.symm
      apply hv0
      rw [← hbw]
      funext q
      obtain ⟨j, g⟩ := q
      have e := congrFun (congrFun hV 0) j
      rw [mul_apply, Fin.sum_univ_one, hS0 j, mul_zero] at e
      have : w j = 0 := by simpa [V] using e
      simp [bvec, this]
  let f : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G → Fin 2 × G := fun q => match q with
      | Sum.inl ((_, j), g) => (j, g)
      | Sum.inr ((_, _), g) => (0, g)
  have hwt : hammingNorm (qvec V (0 : Matrix (Fin 1) (Fin 1) (GA G))) ≤ hammingNorm v := by
    apply wt_le_of_inj (qvec V (0 : Matrix (Fin 1) (Fin 1) (GA G))) v f
    · intro q hq
      rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩
      · simp only [qvec_inl'] at hq
        by_cases ha0 : a = 0
        · simp only [V, ha0, if_true, w, ofBin_coeff] at hq
          exact hq
        · simp [V, ha0] at hq
      · simp [qvec_inr'] at hq
    · intro q q' hq hq' h
      rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩ <;> rcases q' with ⟨⟨a', j'⟩, g'⟩ | ⟨⟨k', l'⟩, g'⟩
      · simp only [qvec_inl'] at hq hq'
        have ha0 : a = 0 := by by_contra hc; simp [V, hc] at hq
        have ha0' : a' = 0 := by by_contra hc; simp [V, hc] at hq'
        simp only [f, Prod.mk.injEq] at h
        rw [ha0, ha0', h.1, h.2]
      · simp [qvec_inr'] at hq'
      · simp [qvec_inr'] at hq
      · simp [qvec_inr'] at hq
  exact (iInf₂_le _ hlog).trans (by exact_mod_cast hwt)

lemma css_rs_ker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) (s : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2)
    (hs : s ∈ rowSpace (lpHX A B)) : lpHZ A B *ᵥ s = 0 := by
  obtain ⟨S, rfl⟩ := (L7_rsX A B s).mp hs
  rw [L7_kerZ, Matrix.mul_assoc]
  exact matrix_add_self _

/-- Every nontrivial `X̄` logical of `Merge_II` has weight at least `d(LP(A, B))`. -/
lemma xlog_merge_weight (a₀ a₁ b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsXLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
      (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x) :
    lpD (row2 a₀ a₁) (row2 b₀ b₁) ≤ (hammingNorm x : ℕ∞) := by
  obtain ⟨x', hdiff, hsupp⟩ := clean_processor a₀ a₁ b₀ b₁ d hd x hx.1
  have hlog : IsXLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
      (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x' := by
    refine ⟨?_, ?_⟩
    · have e : x' = x + (x' - x) := by abel
      rw [e, Matrix.mulVec_add, hx.1, css_rs_ker _ _ _ hdiff, add_zero]
    · intro hmem
      apply hx.2
      have e : x = x' - (x' - x) := by abel
      rw [e]
      exact Submodule.sub_mem _ hmem hdiff
  have hs : x - x' ∈ rowSpace (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) := by
    have e : x - x' = -(x' - x) := by abel
    rw [e]
    exact Submodule.neg_mem _ hdiff
  have := xlog_processor_weight a₀ a₁ b₀ b₁ d hd x' hlog hsupp (x - x') hs
  have e : x' + (x - x') = x := by abel
  rwa [e] at this

lemma lpDX_rep_ge {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : Matrix m₂ n₂ (GA G)) (d : ℕ) (hd : 1 ≤ d) : dR M ≤ lpDX (repMat d) M := by
  unfold lpDX xDistance
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨v, hv, hv0, hw⟩ := xlog_codeword_gen M d hd x hx
  have h1 : dR M ≤ (hammingNorm v : ℕ∞) := by
    unfold dR codeDistance
    exact (iInf₂_le v hv).trans (iInf_le _ hv0)
  exact h1.trans (by exact_mod_cast hw)

lemma lpDZ_rep_ge {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : Matrix m₂ n₂ (GA G)) (d : ℕ) : (d : ℕ∞) ≤ lpDZ (repMat d) M := by
  unfold lpDZ zDistance
  refine le_iInf₂ fun z hz => ?_
  exact_mod_cast zlog_rep_gen M d z hz

lemma Lrep_mulVec (a : GA G) (f : G → ZMod 2) :
    Lrep a *ᵥ f = fun y => (a * ofBin f).coeff y := by
  funext y
  rw [mul_coeff_right]
  simp only [mulVec, dotProduct, Lrep, leftReg, ofBin_coeff]

lemma Rrep_mulVec (b : GA G) (f : G → ZMod 2) :
    Rrep b *ᵥ f = fun y => (ofBin f * star b).coeff y := by
  funext y
  rw [mul_coeff]
  simp only [mulVec, dotProduct, Rrep, ofBin_coeff, star_coeff]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [_root_.mul_inv_rev, inv_inv, mul_comm]

lemma gOf_coeff (g h : G) : (gOf g).coeff h = if h = g then 1 else 0 := by
  simp only [gOf, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

lemma ofBin_oneAt (g : G) : ofBin (oneAt g) = gOf g := by
  ext h
  rw [ofBin_coeff, gOf_coeff]
  rfl

lemma ofBin_zero : ofBin (0 : G → ZMod 2) = 0 := by
  ext h
  rw [ofBin_coeff]
  simp

lemma ofBin_inj {f f' : G → ZMod 2} (h : ofBin f = ofBin f') : f = f' := by
  funext x
  have := congrArg (fun p : GA G => p.coeff x) h
  simpa [ofBin_coeff] using this

lemma vec_zero_iff (x : GA G) : (fun y => x.coeff y) = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext y
    have := congrFun h y
    simpa using this
  · rintro rfl
    funext y
    simp

lemma gOf_one : gOf (1 : G) = 1 := rfl

lemma gOf_mul_coeff (g : G) (x : GA G) (h : G) : (gOf g * x).coeff h = x.coeff (g⁻¹ * h) := by
  rw [mul_coeff, Finset.sum_eq_single g]
  · rw [gOf_coeff, if_pos rfl, one_mul]
  · intro k _ hk
    rw [gOf_coeff, if_neg hk, zero_mul]
  · simp

lemma mul_gOf_coeff (g : G) (x : GA G) (h : G) : (x * gOf g).coeff h = x.coeff (h * g⁻¹) := by
  rw [mul_coeff_right, Finset.sum_eq_single g]
  · rw [gOf_coeff, if_pos rfl, mul_one]
  · intro k _ hk
    rw [gOf_coeff, if_neg hk, mul_zero]
  · simp

lemma rank_of_surj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (H : Matrix m n (ZMod 2))
    (h : ∀ y, ∃ x, H *ᵥ x = y) : H.rank = Fintype.card m := by
  unfold Matrix.rank
  have : LinearMap.range H.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr (fun y => by
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, by rw [Matrix.mulVecLin_apply, hx]⟩)
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

def mitV (d₁ d₂ d₃ d₄ : G → ZMod 2) : Matrix (Fin 2) (Fin 2) (GA G) :=
  Matrix.of fun i j => ofBin (![![d₁, d₂], ![d₃, d₄]] i j)

def mitU (d₅ : G → ZMod 2) : Matrix (Fin 1) (Fin 1) (GA G) := Matrix.of fun _ _ => ofBin d₅

lemma mittenVec_eq (d₁ d₂ d₃ d₄ d₅ : G → ZMod 2) :
    mittenVec d₁ d₂ d₃ d₄ d₅ = qvec (mitV d₁ d₂ d₃ d₄) (mitU d₅) := by
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩
  · rw [qvec_inl']
    simp only [mitV, Matrix.of_apply, ofBin_coeff]
    rfl
  · rw [qvec_inr']
    simp only [mitU, Matrix.of_apply, ofBin_coeff]
    rfl

lemma vec_add_self (y : G → ZMod 2) : y + y = 0 := by
  funext x
  exact zmod2_add_self _

lemma vec_eq_of_add {y z : G → ZMod 2} (h : y + z = 0) : z = y := by
  funext x
  have hx := congrFun h x
  simp only [Pi.add_apply, Pi.zero_apply] at hx
  have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact key _ _ hx

lemma ofBin_coeffs (x : GA G) : ofBin (fun y => x.coeff y) = x := by
  ext y
  rw [ofBin_coeff]

lemma ring_of_vec {x : GA G} (h : (fun y => x.coeff y) = 0) : x = 0 := (vec_zero_iff x).mp h

lemma matL_mulVec_gen {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (GA G))
    (u : n → GA G) (i : m) (h : G) :
    (matL M *ᵥ bvec u) (i, h) = (∑ k, M i k * u k).coeff h := by
  rw [coeff_fsum]
  simp only [mulVec, dotProduct, matL, bvec]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_coeff_right]

lemma pivotIdx_self {r c : ℕ} (p : Fin r ↪ Fin c) (k : Fin r) (h : p k ∈ Set.range p) :
    pivotIdx p (p k) h = k := by
  unfold pivotIdx
  exact Equiv.ofInjective_symm_apply p.injective k

/-- Extension by zero of a vector on the pivots. -/
def pivExt {r c : ℕ} (p : Fin r ↪ Fin c) (x : Fin r → GA G) : Fin c → GA G :=
  fun j => if h : j ∈ Set.range p then x (pivotIdx p j h) else 0

lemma pivExt_apply {r c : ℕ} (p : Fin r ↪ Fin c) (x : Fin r → GA G) (k : Fin r) :
    pivExt p x (p k) = x k := by
  simp only [pivExt, Set.mem_range_self, dif_pos, pivotIdx_self]

lemma pivExt_free {r c : ℕ} (p : Fin r ↪ Fin c) (x : Fin r → GA G) (j : Fin c)
    (hj : j ∉ Set.range p) : pivExt p x j = 0 := by
  simp [pivExt, hj]

lemma sum_pivExt_left {r c : ℕ} (p : Fin r ↪ Fin c) (F : Fin c → GA G) (x : Fin r → GA G) :
    ∑ j, F j * pivExt p x j = ∑ k, F (p k) * x k := by
  classical
  symm
  calc ∑ k, F (p k) * x k = ∑ k, F (p k) * pivExt p x (p k) := by
        simp only [pivExt_apply]
    _ = ∑ j ∈ Finset.univ.map p, F j * pivExt p x j := by rw [Finset.sum_map]
    _ = ∑ j, F j * pivExt p x j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have : j ∉ Set.range p := by
          intro hr
          obtain ⟨k, rfl⟩ := hr
          exact hj (Finset.mem_map_of_mem p (Finset.mem_univ k))
        rw [pivExt_free p x j this, mul_zero]

lemma sum_pivExt_right {r c : ℕ} (p : Fin r ↪ Fin c) (F : Fin c → GA G) (x : Fin r → GA G) :
    ∑ j, pivExt p x j * F j = ∑ k, x k * F (p k) := by
  classical
  symm
  calc ∑ k, x k * F (p k) = ∑ k, pivExt p x (p k) * F (p k) := by
        simp only [pivExt_apply]
    _ = ∑ j ∈ Finset.univ.map p, pivExt p x j * F j := by rw [Finset.sum_map]
    _ = ∑ j, pivExt p x j * F j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have : j ∉ Set.range p := by
          intro hr
          obtain ⟨k, rfl⟩ := hr
          exact hj (Finset.mem_map_of_mem p (Finset.mem_univ k))
        rw [pivExt_free p x j this, zero_mul]

lemma epsVec_piv {r c : ℕ} (p : Fin r ↪ Fin c) (α : FreeCol p) (g : G) (k : Fin r) :
    epsVec p α g (p k) = 0 := by
  unfold epsVec
  rw [if_neg]
  intro h
  exact α.2 ⟨k, h⟩

lemma canonVL_eq {r c : ℕ} (A : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (α : FreeCol p) (g : G) :
    canonVL A p α g = fun j => pivExt p (fun k => ofBin (fun h' =>
      (-((matL (pivotBlock A p))⁻¹ *ᵥ (matL A *ᵥ bvec (epsVec p α g)))) (k, h'))) j +
      epsVec p α g j := by
  funext j
  unfold canonVL pivExt
  by_cases hj : j ∈ Set.range p
  · rw [dif_pos hj, dif_pos hj]
    obtain ⟨k, rfl⟩ := hj
    rw [epsVec_piv, add_zero]
  · rw [dif_neg hj, dif_neg hj, zero_add]

lemma canonVR_eq {r c : ℕ} (B : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (β : FreeCol p) (g : G) :
    canonVR B p β g = fun j => pivExt p (fun k => ofBin (fun h' =>
      (-((matR (pivotBlock B p))⁻¹ *ᵥ (matR B *ᵥ bvec (epsVec p β g)))) (k, h'))) j +
      epsVec p β g j := by
  funext j
  unfold canonVR pivExt
  by_cases hj : j ∈ Set.range p
  · rw [dif_pos hj, dif_pos hj]
    obtain ⟨k, rfl⟩ := hj
    rw [epsVec_piv, add_zero]
  · rw [dif_neg hj, dif_neg hj, zero_add]

lemma bvec_ofBin {n : Type*} (y : n × G → ZMod 2) :
    bvec (fun k => ofBin (fun h' => y (k, h'))) = y := by
  funext q
  obtain ⟨k, h⟩ := q
  simp [bvec, ofBin_coeff]

lemma bvec_inj' {n : Type*} {u u' : n → GA G} (h : bvec u = bvec u') : u = u' := by
  funext k
  ext g
  exact congrFun h (k, g)

lemma bvec_add {n : Type*} (u u' : n → GA G) : bvec (u + u') = bvec u + bvec u' := by
  funext q
  simp [bvec]

lemma bvec_neg {n : Type*} (u : n → GA G) : bvec (-u) = -bvec u := by
  funext q
  simp [bvec]

/-- The canonical vector `v_A^{α,g}` lies in `ker A`. -/
lemma canonVL_ker {r c : ℕ} (A : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (hA : SquareInvL A p) (α : FreeCol p) (g : G) (i : Fin r) :
    ∑ j, A i j * canonVL A p α g j = 0 := by
  have hdet : IsUnit (matL (pivotBlock A p)).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  set w := epsVec p α g with hw
  set y := -((matL (pivotBlock A p))⁻¹ *ᵥ (matL A *ᵥ bvec w)) with hy
  set yt : Fin r → GA G := fun k => ofBin (fun h' => y (k, h')) with hyt
  rw [canonVL_eq]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_pivExt_left]
  -- binary identity
  have hinv : matL (pivotBlock A p) *ᵥ y = -(matL A *ᵥ bvec w) := by
    rw [hy, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have h1 : bvec (fun i => ∑ k, A i (p k) * yt k) = -(bvec (fun i => ∑ j, A i j * w j)) := by
    funext q
    obtain ⟨i', h⟩ := q
    have e1 := matL_mulVec_gen (pivotBlock A p) yt i' h
    have e2 := matL_mulVec_gen A w i' h
    rw [hyt, bvec_ofBin] at e1
    have := congrFun hinv (i', h)
    rw [e1, Pi.neg_apply, e2] at this
    simp only [bvec, pivotBlock, Matrix.submatrix_apply, id, Pi.neg_apply]
    exact this
  have h2 : (fun i => ∑ k, A i (p k) * yt k) = -(fun i => ∑ j, A i j * w j) := by
    apply bvec_inj'
    rw [h1, bvec_neg]
  have := congrFun h2 i
  simp only [Pi.neg_apply] at this
  rw [this]
  exact neg_add_cancel _

/-- The canonical vector `v_B^{β,g}` lies in the kernel of the right action of `B`. -/
lemma canonVR_ker {r c : ℕ} (B : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (hB : SquareInvR B p) (β : FreeCol p) (g : G) (i : Fin r) :
    ∑ j, canonVR B p β g j * star (B i j) = 0 := by
  have hdet : IsUnit (matR (pivotBlock B p)).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  set w := epsVec p β g with hw
  set y := -((matR (pivotBlock B p))⁻¹ *ᵥ (matR B *ᵥ bvec w)) with hy
  set yt : Fin r → GA G := fun k => ofBin (fun h' => y (k, h')) with hyt
  rw [canonVR_eq]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_pivExt_right p (fun j => star (B i j))]
  have hinv : matR (pivotBlock B p) *ᵥ y = -(matR B *ᵥ bvec w) := by
    rw [hy, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have h1 : bvec (fun i => ∑ k, yt k * star (B i (p k))) =
      -(bvec (fun i => ∑ j, w j * star (B i j))) := by
    funext q
    obtain ⟨i', h⟩ := q
    have e1 := matR_mulVec_gen (pivotBlock B p) yt i' h
    have e2 := matR_mulVec_gen B w i' h
    rw [hyt, bvec_ofBin] at e1
    have := congrFun hinv (i', h)
    rw [e1, Pi.neg_apply, e2] at this
    simp only [bvec, pivotBlock, Matrix.submatrix_apply, id, Pi.neg_apply]
    exact this
  have h2 : (fun i => ∑ k, yt k * star (B i (p k))) = -(fun i => ∑ j, w j * star (B i j)) := by
    apply bvec_inj'
    rw [h1, bvec_neg]
  have := congrFun h2 i
  simp only [Pi.neg_apply] at this
  rw [this]
  exact neg_add_cancel _

lemma canonVL_free {r c : ℕ} (A : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (α : FreeCol p) (g : G) (α' : FreeCol p) : canonVL A p α g α'.1 = epsVec p α g α'.1 := by
  unfold canonVL
  rw [dif_neg α'.2]

lemma canonVR_free {r c : ℕ} (B : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c)
    (β : FreeCol p) (g : G) (β' : FreeCol p) : canonVR B p β g β'.1 = epsVec p β g β'.1 := by
  unfold canonVR
  rw [dif_neg β'.2]

lemma card_freeCol {r c : ℕ} (p : Fin r ↪ Fin c) : Fintype.card (FreeCol p) = c - r := by
  classical
  have h1 : Fintype.card {j // j ∈ Set.range p} = r := by
    have := Fintype.card_congr (Equiv.ofInjective p p.injective)
    rw [Fintype.card_fin] at this
    convert this.symm
  rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]

theorem thm4_main {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    lpK A B = (((c₁ - r₁) * (c₂ - r₂) * Fintype.card G : ℕ) : ℤ) ∧
    IsCanonicalLogicalBasis (lpHX A B) (lpHZ A B)
      (fun t : FreeCol pA × FreeCol pB × G => thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2)
      (fun t : FreeCol pA × FreeCol pB × G => thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2) ∧
    IsSingleQubitLogicalBasis (lpHX A B) (lpHZ A B)
      (fun t : FreeCol pA × FreeCol pB × G => thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2)
      (fun t : FreeCol pA × FreeCol pB × G => thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2) := by
  classical
  -- surjectivity of the check matrices
  have hXsurj : ∀ y, ∃ x, lpHX A B *ᵥ x = y := by
    intro y
    obtain ⟨Y, rfl⟩ := bvec_surj y
    have hcol : ∀ j : Fin c₂, ∃ xj : Fin r₁ → GA G, ∀ i, ∑ k, A i (pA k) * xj k = Y i j := by
      intro j
      obtain ⟨u, hu⟩ := hA
      let z := (↑u⁻¹ : Matrix (Fin r₁ × G) (Fin r₁ × G) (ZMod 2)) *ᵥ bvec (fun i => Y i j)
      refine ⟨fun k => ofBin (fun h => z (k, h)), ?_⟩
      have hz : matL (pivotBlock A pA) *ᵥ z = bvec (fun i => Y i j) := by
        simp only [z, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
      have : (fun i => ∑ k, A i (pA k) * ofBin (fun h => z (k, h))) = fun i => Y i j := by
        apply bvec_inj'
        funext q
        obtain ⟨i, h⟩ := q
        have e := matL_mulVec_gen (pivotBlock A pA) (fun k => ofBin (fun h => z (k, h))) i h
        rw [bvec_ofBin, hz] at e
        simp only [bvec, pivotBlock, Matrix.submatrix_apply, id] at e ⊢
        exact e.symm
      intro i
      exact congrFun this i
    choose xf hxf using hcol
    refine ⟨qvec (Matrix.of fun i j => pivExt pA (xf j) i) (0 : Matrix (Fin r₁) (Fin r₂) (GA G)), ?_⟩
    rw [L7_HX_mulVec]
    congr 2
    funext i j
    simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero, mul_apply,
      Matrix.of_apply]
    rw [sum_pivExt_left]
    exact hxf j i
  have hZsurj : ∀ y, ∃ x, lpHZ A B *ᵥ x = y := by
    intro y
    obtain ⟨Y, rfl⟩ := bvec_surj y
    have hrow : ∀ i : Fin c₁, ∃ xi : Fin r₂ → GA G, ∀ r, ∑ k, xi k * star (B r (pB k)) = Y i r := by
      intro i
      obtain ⟨u, hu⟩ := hB
      let z := (↑u⁻¹ : Matrix (Fin r₂ × G) (Fin r₂ × G) (ZMod 2)) *ᵥ bvec (fun r => Y i r)
      refine ⟨fun k => ofBin (fun h => z (k, h)), ?_⟩
      have hz : matR (pivotBlock B pB) *ᵥ z = bvec (fun r => Y i r) := by
        simp only [z, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
      have : (fun r => ∑ k, ofBin (fun h => z (k, h)) * star (B r (pB k))) = fun r => Y i r := by
        apply bvec_inj'
        funext q
        obtain ⟨r, h⟩ := q
        have e := matR_mulVec_gen (pivotBlock B pB) (fun k => ofBin (fun h => z (k, h))) r h
        rw [bvec_ofBin, hz] at e
        simp only [bvec, pivotBlock, Matrix.submatrix_apply, id] at e ⊢
        exact e.symm
      intro r
      exact congrFun this r
    choose xf hxf using hrow
    refine ⟨qvec (Matrix.of fun i j => pivExt pB (xf i) j) (0 : Matrix (Fin r₁) (Fin r₂) (GA G)), ?_⟩
    rw [L7_HZ_mulVec]
    congr 2
    funext i r
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero, mul_apply, conjT,
      Matrix.of_apply]
    rw [sum_pivExt_right pB (fun j => star (B r j))]
    exact hxf i r
  have hK : lpK A B = (((c₁ - r₁) * (c₂ - r₂) * Fintype.card G : ℕ) : ℤ) := by
    unfold lpK cssDim
    rw [rank_of_surj _ hXsurj, rank_of_surj _ hZsurj]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : r₁ ≤ c₁ := hr₁.le
    have h2 : r₂ ≤ c₂ := hr₂.le
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring
  have hXker : ∀ t : FreeCol pA × FreeCol pB × G,
      lpHZ A B *ᵥ thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2 = 0 := by
    intro t
    unfold thm4X
    rw [L7_kerZ]
    funext i r
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero, mul_apply, conjT,
      tensR, mul_assoc]
    rw [← Finset.mul_sum, canonVR_ker B pB hB, mul_zero]
  have hZker : ∀ t : FreeCol pA × FreeCol pB × G,
      lpHX A B *ᵥ thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2 = 0 := by
    intro t
    unfold thm4Z
    rw [L7_kerX]
    funext i j
    simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero, mul_apply, tensR,
      ← mul_assoc]
    rw [← Finset.sum_mul, canonVL_ker A pA hA, zero_mul]
  have hdot : ∀ t t' : FreeCol pA × FreeCol pB × G,
      thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2 ⬝ᵥ thm4Z (r₂ := r₂) A pA pB t'.1 t'.2.1 t'.2.2 =
        if t = t' then 1 else 0 := by
    rintro ⟨α, β, g⟩ ⟨α', β', g'⟩
    unfold thm4X thm4Z
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, qvec_inl', qvec_inr',
      Matrix.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, tensR]
    rw [Finset.sum_eq_single α.1]
    · rw [Finset.sum_eq_single β'.1]
      · rw [canonVR_free, canonVL_free]
        simp only [epsVec]
        by_cases hb : β'.1 = β.1
        · by_cases ha : α.1 = α'.1
          · rw [if_pos hb, if_pos ha]
            simp only [if_true]
            have hβ : β = β' := Subtype.ext hb.symm
            have hα : α = α' := Subtype.ext ha
            simp only [gOf_one, mul_one, gOf_coeff, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, if_true]
            by_cases hg : g = g'
            · subst hβ hα hg; simp
            · rw [if_neg (Ne.symm hg), if_neg]
              intro h
              simp only [Prod.mk.injEq] at h
              exact hg h.2.2
          · rw [if_neg ha]
            simp only [mul_zero, zero_mul, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
              Pi.zero_apply, Finset.sum_const_zero]
            rw [if_neg]
            intro h
            simp only [Prod.mk.injEq] at h
            exact ha (congrArg Subtype.val h.1)
        · rw [if_neg hb]
          simp only [mul_zero, zero_mul, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
            Pi.zero_apply, Finset.sum_const_zero]
          rw [if_neg]
          intro h
          simp only [Prod.mk.injEq] at h
          exact hb (congrArg Subtype.val h.2.1).symm
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro h _
        simp [epsVec, hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro h _
      simp [epsVec, hi]
    · simp
  have hcanon : IsCanonicalLogicalBasis (lpHX A B) (lpHZ A B)
      (fun t : FreeCol pA × FreeCol pB × G => thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2)
      (fun t : FreeCol pA × FreeCol pB × G => thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2) := by
    refine ⟨?_, hXker, hZker, hdot⟩
    have hc : (Fintype.card (FreeCol pA × FreeCol pB × G) : ℤ) =
        (((c₁ - r₁) * (c₂ - r₂) * Fintype.card G : ℕ) : ℤ) := by
      rw [Fintype.card_prod, Fintype.card_prod, card_freeCol, card_freeCol]
      push_cast
      ring
    rw [hc, ← hK]
    rfl
  exact ⟨hK, hcanon, MittenQLDPC.lemma_1 _ _ (MittenQLDPC.proposition_1 A B) _ _ hcanon⟩

section Kunneth
open TensorProduct
variable {r₁ c₁ r₂ c₂ : ℕ}

lemma Lpiv_inj (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA)
    (y : Fin r₁ → GA G) (hy : ∀ k, ∑ l, A k (pA l) * y l = 0) : y = 0 := by
  obtain ⟨u, hu⟩ := hA
  have h0 : matL (pivotBlock A pA) *ᵥ bvec y = 0 := by
    funext q
    obtain ⟨k, h⟩ := q
    rw [matL_mulVec_gen]
    simp only [pivotBlock, Matrix.submatrix_apply, id, hy k]
    rfl
  have : bvec y = 0 := by
    have := congrArg (fun v => (↑u⁻¹ : Matrix (Fin r₁ × G) (Fin r₁ × G) (ZMod 2)) *ᵥ v) h0
    simp only [← hu, mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    exact this
  funext l
  ext h
  have := congrFun this (l, h)
  simpa [bvec] using this

lemma Lpiv_surj (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA)
    (t : Fin r₁ → GA G) : ∃ y : Fin r₁ → GA G, ∀ k, ∑ l, A k (pA l) * y l = t k := by
  obtain ⟨u, hu⟩ := hA
  let z := (↑u⁻¹ : Matrix (Fin r₁ × G) (Fin r₁ × G) (ZMod 2)) *ᵥ bvec t
  refine ⟨fun l => ofBin (fun h => z (l, h)), ?_⟩
  have hz : matL (pivotBlock A pA) *ᵥ z = bvec t := by
    simp only [z, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have : (fun k => ∑ l, A k (pA l) * ofBin (fun h => z (l, h))) = t := by
    apply bvec_inj'
    funext q
    obtain ⟨k, h⟩ := q
    have e := matL_mulVec_gen (pivotBlock A pA) (fun l => ofBin (fun h => z (l, h))) k h
    rw [bvec_ofBin, hz] at e
    simp only [bvec, pivotBlock, Matrix.submatrix_apply, id] at e ⊢
    exact e.symm
  intro k
  exact congrFun this k

lemma matR_transpose_mulVec {r : ℕ} (M : Matrix (Fin r) (Fin r) (GA G)) (y : Fin r → GA G) :
    (matR M)ᵀ *ᵥ bvec y = bvec (fun l => ∑ k, y k * M k l) := by
  funext q
  obtain ⟨l, h⟩ := q
  simp only [mulVec, dotProduct, Matrix.transpose_apply, matR, bvec, coeff_fsum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_coeff]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [mul_comm]

lemma Rpiv_inj (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (pB : Fin r₂ ↪ Fin c₂) (hB : SquareInvR B pB)
    (y : Fin r₂ → GA G) (hy : ∀ l, ∑ k, y k * B k (pB l) = 0) : y = 0 := by
  have hT : IsUnit (matR (pivotBlock B pB))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hB
  obtain ⟨u, hu⟩ := hT
  have h0 : (matR (pivotBlock B pB))ᵀ *ᵥ bvec y = 0 := by
    rw [matR_transpose_mulVec]
    funext q
    obtain ⟨l, h⟩ := q
    simp only [bvec, pivotBlock, Matrix.submatrix_apply, id, hy l]
    rfl
  have : bvec y = 0 := by
    have := congrArg (fun v => (↑u⁻¹ : Matrix (Fin r₂ × G) (Fin r₂ × G) (ZMod 2)) *ᵥ v) h0
    simp only [← hu, mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    exact this
  funext k
  ext h
  have := congrFun this (k, h)
  simpa [bvec] using this

lemma Rpiv_surj (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (pB : Fin r₂ ↪ Fin c₂) (hB : SquareInvR B pB)
    (t : Fin r₂ → GA G) : ∃ y : Fin r₂ → GA G, ∀ l, ∑ k, y k * B k (pB l) = t l := by
  have hT : IsUnit (matR (pivotBlock B pB))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hB
  obtain ⟨u, hu⟩ := hT
  let z := (↑u⁻¹ : Matrix (Fin r₂ × G) (Fin r₂ × G) (ZMod 2)) *ᵥ bvec t
  refine ⟨fun k => ofBin (fun h => z (k, h)), ?_⟩
  have hz : (matR (pivotBlock B pB))ᵀ *ᵥ z = bvec t := by
    simp only [z, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have : (fun l => ∑ k, ofBin (fun h => z (k, h)) * B k (pB l)) = t := by
    apply bvec_inj'
    have e := matR_transpose_mulVec (pivotBlock B pB) (fun k => ofBin (fun h => z (k, h)))
    rw [bvec_ofBin, hz] at e
    simp only [pivotBlock, Matrix.submatrix_apply, id] at e
    exact e.symm
  intro l
  exact congrFun this l

lemma extendFree_free {r c : ℕ} (p : Fin r ↪ Fin c) (z : FreeCol p → GA G) (α : FreeCol p) :
    extendFree p z α.1 = z α := by
  simp [extendFree, α.2]

lemma extendFree_piv {r c : ℕ} (p : Fin r ↪ Fin c) (z : FreeCol p → GA G) (l : Fin r) :
    extendFree p z (p l) = 0 := by
  simp [extendFree]

lemma vec_eq_pivExt {r c : ℕ} (p : Fin r ↪ Fin c) (d : Fin c → GA G)
    (hd : ∀ α : FreeCol p, d α.1 = 0) : d = pivExt p (fun l => d (p l)) := by
  funext j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨l, rfl⟩ := hj
    rw [pivExt_apply]
  · rw [pivExt_free p _ j hj]
    exact hd ⟨j, hj⟩

lemma imDualB_eq (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (w : Fin c₂ → GA G) :
    w ∈ imDualB B ↔ ∃ y : Fin r₂ → GA G, w = y ᵥ* B := by
  let F : (Fin r₂ → GA G) →ₗ[ZMod 2] (Fin c₂ → GA G) :=
    { toFun := fun y => y ᵥ* B
      map_add' := fun y y' => by
        funext j
        simp only [vecMul, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext j
        simp only [vecMul, dotProduct, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [smul_mul_assoc] }
  have : imDualB B = LinearMap.range F := by
    unfold imDualB
    have e : (Set.range fun y : Fin r₂ → GA G => y ᵥ* B) = ↑(LinearMap.range F) := by
      rw [LinearMap.coe_range]
      rfl
    rw [e, Submodule.span_eq]
  rw [this, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

lemma mem_kerA (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (x : Fin c₁ → GA G) :
    x ∈ kerA A ↔ A *ᵥ x = 0 := Iff.rfl

lemma kc_part1 (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA) :
    Function.Bijective (fun x : kerA A => fun α : FreeCol pA => (x : Fin c₁ → GA G) α.1) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    apply Subtype.ext
    simp only at h ⊢
    have hd : ∀ α : FreeCol pA, (x - x') α.1 = 0 := by
      intro α
      have := congrFun h α
      simp [this]
    have hAd : A *ᵥ (x - x') = 0 := by
      rw [Matrix.mulVec_sub, (mem_kerA A x).mp hx, (mem_kerA A x').mp hx', sub_zero]
    have hpiv : (fun l => (x - x') (pA l)) = 0 := by
      apply Lpiv_inj A pA hA
      intro k
      have := congrFun hAd k
      rw [vec_eq_pivExt pA (x - x') hd] at this
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      rw [sum_pivExt_left] at this
      exact this
    have := vec_eq_pivExt pA (x - x') hd
    rw [hpiv] at this
    have h0 : pivExt pA (0 : Fin r₁ → GA G) = 0 := by
      funext j
      simp [pivExt]
    rw [h0] at this
    exact sub_eq_zero.mp this
  · intro z
    obtain ⟨y, hy⟩ := Lpiv_surj A pA hA (fun k => -∑ j, A k j * extendFree pA z j)
    refine ⟨⟨pivExt pA y + extendFree pA z, ?_⟩, ?_⟩
    · rw [mem_kerA]
      funext k
      simp only [mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.zero_apply]
      rw [sum_pivExt_left, hy k, neg_add_cancel]
    · funext α
      simp only [Pi.add_apply]
      rw [pivExt_free pA y α.1 α.2, zero_add, extendFree_free]

lemma kc_part2 (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA) :
    ∀ y : Fin r₁ → GA G, ∃ x : Fin c₁ → GA G, A *ᵥ x = y := by
  intro y
  obtain ⟨yp, hyp⟩ := Lpiv_surj A pA hA y
  refine ⟨pivExt pA yp, ?_⟩
  funext k
  simp only [mulVec, dotProduct]
  rw [sum_pivExt_left, hyp k]

lemma kc_part3 (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (pB : Fin r₂ ↪ Fin c₂) (hB : SquareInvR B pB) :
    ∀ y : Fin r₂ → GA G, y ᵥ* B = 0 → y = 0 := by
  intro y hy
  apply Rpiv_inj B pB hB y
  intro l
  have := congrFun hy (pB l)
  simpa [vecMul, dotProduct] using this

lemma kc_part4 (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (pB : Fin r₂ ↪ Fin c₂) (hB : SquareInvR B pB) :
    Function.Bijective (fun z : FreeCol pB → GA G =>
      (Submodule.Quotient.mk (extendFree pB z) : H0B B)) := by
  constructor
  · intro z z' h
    simp only at h
    rw [Submodule.Quotient.eq, imDualB_eq] at h
    obtain ⟨y, hy⟩ := h
    have hy0 : y = 0 := by
      apply Rpiv_inj B pB hB y
      intro l
      have := congrFun hy (pB l)
      simp only [Pi.sub_apply, extendFree_piv, sub_zero] at this
      simpa [vecMul, dotProduct] using this.symm
    rw [hy0, Matrix.zero_vecMul] at hy
    funext α
    have := congrFun hy α.1
    simp only [Pi.sub_apply, extendFree_free, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy⟩ := Rpiv_surj B pB hB (fun l => w (pB l))
    refine ⟨fun α => w α.1 - (y ᵥ* B) α.1, ?_⟩
    simp only
    rw [Submodule.Quotient.eq, imDualB_eq]
    refine ⟨-y, ?_⟩
    funext j
    rw [Matrix.neg_vecMul]
    by_cases hj : j ∈ Set.range pB
    · obtain ⟨l, rfl⟩ := hj
      simp only [Pi.sub_apply, extendFree_piv, zero_sub, Pi.neg_apply]
      congr 1
      rw [← hy l]
      simp [vecMul, dotProduct]
    · simp only [Pi.sub_apply, Pi.neg_apply]
      have := extendFree_free pB (fun α => w α.1 - (y ᵥ* B) α.1) ⟨j, hj⟩
      simp only at this
      rw [this]
      abel

lemma rs_le_kerHX (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    rowSpace (lpHZ A B) ≤ kerHX A B := by
  intro s hs
  obtain ⟨T, rfl⟩ := (L7_rsZ A B s).mp hs
  show (lpHX A B).mulVecLin (qvec (T * B) (A * T)) = 0
  rw [Matrix.mulVecLin_apply, L7_kerX, Matrix.mul_assoc]
  exact matrix_add_self _

lemma kc_part6 (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    Module.finrank (ZMod 2) (H1Q A B) = (c₁ - r₁) * (c₂ - r₂) * Fintype.card G := by
  have hK := (thm4_main hr₁ hr₂ A B pA pB hA hB).1
  unfold lpK cssDim at hK
  have h1 := Submodule.finrank_quotient_add_finrank
    ((rowSpace (lpHZ A B)).comap (kerHX A B).subtype)
  have h2 : Module.finrank (ZMod 2) ((rowSpace (lpHZ A B)).comap (kerHX A B).subtype) =
      (lpHZ A B).rank := by
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (rs_le_kerHX A B)),
      Matrix.rank_eq_finrank_span_row]
    rfl
  have h3 := LinearMap.finrank_range_add_finrank_ker (lpHX A B).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have h4 : Module.finrank (ZMod 2) (LinearMap.range (lpHX A B).mulVecLin) = (lpHX A B).rank := rfl
  rw [h4] at h3
  rw [h2] at h1
  have : (Module.finrank (ZMod 2) (H1Q A B) : ℤ) = ((c₁ - r₁) * (c₂ - r₂) * Fintype.card G : ℕ) := by
    rw [← hK]
    have e1 : (Module.finrank (ZMod 2) (H1Q A B) : ℤ) + ((lpHZ A B).rank : ℤ) =
        (Module.finrank (ZMod 2) (kerHX A B) : ℤ) := by exact_mod_cast h1
    have e2 : ((lpHX A B).rank : ℤ) + (Module.finrank (ZMod 2) (kerHX A B) : ℤ) =
        (Fintype.card (LPQubit (Fin r₁) (Fin c₁) (Fin r₂) (Fin c₂) G) : ℤ) := by exact_mod_cast h3
    linarith
  exact_mod_cast this

lemma GA_sum_single (x : GA G) : x = ∑ g, x.coeff g • gOf g := by
  ext h
  rw [coeff_fsum]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, gOf_coeff, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma kunnethVec_mem_kerHX (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (x : Fin c₁ → GA G) (hx : x ∈ kerA A) (z : Fin c₂ → GA G) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) x z ∈ kerHX A B := by
  show (lpHX A B).mulVecLin (qvec (tensR x z) 0) = 0
  rw [Matrix.mulVecLin_apply, L7_kerX]
  funext i j
  simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero, mul_apply, tensR,
    ← mul_assoc]
  rw [← Finset.sum_mul]
  have := congrFun ((mem_kerA A x).mp hx) i
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  rw [this, zero_mul]

lemma kunnethVec_mem_rs (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (x : Fin c₁ → GA G) (hx : x ∈ kerA A) (z : Fin c₂ → GA G) (hz : z ∈ imDualB B) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) x z ∈ rowSpace (lpHZ A B) := by
  obtain ⟨y, rfl⟩ := (imDualB_eq B z).mp hz
  rw [L7_rsZ]
  refine ⟨tensR x y, ?_⟩
  unfold kunnethVec
  congr 1
  · funext i j
    simp only [tensR, mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  · funext k l
    have := congrFun ((mem_kerA A x).mp hx) k
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [Matrix.zero_apply, mul_apply, tensR, ← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]

lemma kunnethVec_add_left (x x' : Fin c₁ → GA G) (z : Fin c₂ → GA G) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) (x + x') z =
      kunnethVec (r₁ := r₁) (r₂ := r₂) x z + kunnethVec (r₁ := r₁) (r₂ := r₂) x' z := by
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩ <;>
    simp [kunnethVec, qvec_inl', qvec_inr', tensR, add_mul]

lemma kunnethVec_add_right (x : Fin c₁ → GA G) (z z' : Fin c₂ → GA G) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) x (z + z') =
      kunnethVec (r₁ := r₁) (r₂ := r₂) x z + kunnethVec (r₁ := r₁) (r₂ := r₂) x z' := by
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩ <;>
    simp [kunnethVec, qvec_inl', qvec_inr', tensR, mul_add]

lemma kunnethVec_smul_left (c : ZMod 2) (x : Fin c₁ → GA G) (z : Fin c₂ → GA G) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) (c • x) z = c • kunnethVec (r₁ := r₁) (r₂ := r₂) x z := by
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩ <;>
    simp [kunnethVec, qvec_inl', qvec_inr', tensR, smul_mul_assoc]

lemma kunnethVec_smul_right (c : ZMod 2) (x : Fin c₁ → GA G) (z : Fin c₂ → GA G) :
    kunnethVec (r₁ := r₁) (r₂ := r₂) x (c • z) = c • kunnethVec (r₁ := r₁) (r₂ := r₂) x z := by
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩ <;>
    simp [kunnethVec, qvec_inl', qvec_inr', tensR, mul_smul_comm]

/-- The bilinear map `(x, z) ↦ [x ⊗ z]`. -/
def PhiK (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    kerA A →ₗ[ZMod 2] (Fin c₂ → GA G) →ₗ[ZMod 2] H1Q A B :=
  LinearMap.mk₂ (ZMod 2) (fun x z => Submodule.Quotient.mk
      ⟨kunnethVec (r₁ := r₁) (r₂ := r₂) (x : Fin c₁ → GA G) z, kunnethVec_mem_kerHX A B x x.2 z⟩)
    (fun x x' z => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_add]
      exact kunnethVec_add_left _ _ _)
    (fun c x z => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_smul]
      exact kunnethVec_smul_left _ _ _)
    (fun x z z' => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_add]
      exact kunnethVec_add_right _ _ _)
    (fun c x z => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_smul]
      exact kunnethVec_smul_right _ _ _)

lemma PhiK_apply (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (x : kerA A) (z : Fin c₂ → GA G) :
    PhiK A B x z = Submodule.Quotient.mk
      ⟨kunnethVec (r₁ := r₁) (r₂ := r₂) (x : Fin c₁ → GA G) z, kunnethVec_mem_kerHX A B x x.2 z⟩ :=
  rfl

lemma PhiK_vanish (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    imDualB B ≤ LinearMap.ker (PhiK A B).flip := by
  intro z hz
  rw [LinearMap.mem_ker]
  ext x
  rw [LinearMap.flip_apply, PhiK_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact kunnethVec_mem_rs A B x x.2 z hz

def kappaK (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    kerA A ⊗[ZMod 2] H0B B →ₗ[ZMod 2] H1Q A B :=
  TensorProduct.lift ((imDualB B).liftQ (PhiK A B).flip (PhiK_vanish A B)).flip

lemma kappaK_tmul (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (x : kerA A) (z : Fin c₂ → GA G) :
    kappaK A B (x ⊗ₜ Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ⟨kunnethVec (r₁ := r₁) (r₂ := r₂) (x : Fin c₁ → GA G) z, kunnethVec_mem_kerHX A B x x.2 z⟩ := by
  rw [kappaK, TensorProduct.lift.tmul, LinearMap.flip_apply, Submodule.liftQ_apply,
    LinearMap.flip_apply, PhiK_apply]

lemma balRel_le_ker (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    balRel A B ≤ LinearMap.ker (kappaK A B) := by
  unfold balRel
  rw [Submodule.span_le]
  rintro t ⟨x, x', a, z, hx', rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, kappaK_tmul, kappaK_tmul, sub_eq_zero]
  congr 1
  apply Subtype.ext
  funext q
  rcases q with ⟨⟨i, j⟩, h⟩ | ⟨⟨k, l⟩, h⟩
  · simp only [kunnethVec, qvec_inl', tensR, hx', mul_assoc]
  · simp only [kunnethVec, qvec_inr']

lemma mem_kerA_mul (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (v : Fin c₁ → GA G) (hv : v ∈ kerA A)
    (a : GA G) : (fun i => v i * a) ∈ kerA A := by
  rw [mem_kerA]
  funext k
  have := congrFun ((mem_kerA A v).mp hv) k
  simp only [mulVec, dotProduct, Pi.zero_apply] at this ⊢
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, this, zero_mul]

lemma canonVL_mem (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA)
    (α : FreeCol pA) (g : G) : canonVL A pA α g ∈ kerA A := by
  rw [mem_kerA]
  funext i
  simp only [mulVec, dotProduct, Pi.zero_apply]
  exact canonVL_ker A pA hA α g i

def xK (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA)
    (α : FreeCol pA) (g : G) : kerA A :=
  ⟨canonVL A pA α g, canonVL_mem A pA hA α g⟩

lemma canonVL_mul (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (hA : SquareInvL A pA)
    (α : FreeCol pA) (g : G) : (fun i => canonVL A pA α 1 i * gOf g) = canonVL A pA α g := by
  have hinj := (kc_part1 A pA hA).1
  have := @hinj ⟨_, mem_kerA_mul A _ (canonVL_mem A pA hA α 1) (gOf g)⟩ (xK A pA hA α g) (by
    funext α'
    simp only [xK]
    rw [canonVL_free, canonVL_free]
    simp only [epsVec]
    split_ifs
    · rw [gOf_one, one_mul]
    · rw [zero_mul])
  exact congrArg Subtype.val this

lemma epsVec_mul (pB : Fin r₂ ↪ Fin c₂) (β : FreeCol pB) (g : G) :
    (fun j => gOf g * epsVec pB β 1 j) = epsVec pB β g := by
  funext j
  simp only [epsVec]
  split_ifs
  · rw [gOf_one, mul_one]
  · rw [mul_zero]

lemma extendFree_expand (pB : Fin r₂ ↪ Fin c₂) (z : FreeCol pB → GA G) :
    extendFree pB z = ∑ β, ∑ g, (z β).coeff g • epsVec pB β g := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hj : j ∈ Set.range pB
  · obtain ⟨l, rfl⟩ := hj
    rw [extendFree_piv]
    symm
    apply Finset.sum_eq_zero
    intro β _
    apply Finset.sum_eq_zero
    intro g _
    rw [epsVec_piv, smul_zero]
  · have e1 := extendFree_free pB z ⟨j, hj⟩
    simp only at e1
    rw [e1, Finset.sum_eq_single (⟨j, hj⟩ : FreeCol pB)]
    · simp only [epsVec, if_true]
      exact GA_sum_single _
    · intro β _ hβ
      apply Finset.sum_eq_zero
      intro g _
      have : j ≠ β.1 := fun h => hβ (Subtype.ext h.symm)
      simp [epsVec, this]
    · simp

lemma kappaK_range (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    LinearMap.range (kappaK A B) = ⊤ := by
  obtain ⟨-, -, hsq⟩ := thm4_main hr₁ hr₂ A B pA pB hA hB
  obtain ⟨-, -, -, hZb⟩ := hsq
  rw [eq_top_iff]
  rintro q -
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hvX : lpHX A B *ᵥ v = 0 := hv
  obtain ⟨cc, hcc⟩ := hZb.2 v hvX
  have hZmem : ∀ t : FreeCol pA × FreeCol pB × G,
      thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2 ∈ kerHX A B := fun t =>
    kunnethVec_mem_kerHX A B _ (canonVL_mem A pA hA t.1 t.2.2) _
  have key : (Submodule.Quotient.mk ⟨v, hv⟩ : H1Q A B) =
      ∑ t, cc t • kappaK A B (xK A pA hA t.1 t.2.2 ⊗ₜ Submodule.Quotient.mk (epsVec pB t.2.1 1)) := by
    simp only [kappaK_tmul]
    rw [← sub_eq_zero]
    have e : (Submodule.Quotient.mk ⟨v, hv⟩ : H1Q A B) - ∑ t, cc t • (Submodule.Quotient.mk
        ⟨kunnethVec (r₁ := r₁) (r₂ := r₂) ((xK A pA hA t.1 t.2.2 : kerA A) : Fin c₁ → GA G)
          (epsVec pB t.2.1 1), kunnethVec_mem_kerHX A B _ (xK A pA hA t.1 t.2.2).2 _⟩ : H1Q A B) =
        Submodule.Quotient.mk (⟨v, hv⟩ - ∑ t, cc t • (⟨kunnethVec (r₁ := r₁) (r₂ := r₂)
          ((xK A pA hA t.1 t.2.2 : kerA A) : Fin c₁ → GA G) (epsVec pB t.2.1 1),
          kunnethVec_mem_kerHX A B _ (xK A pA hA t.1 t.2.2).2 _⟩ : kerHX A B)) := by
      rw [Submodule.Quotient.mk_sub]
      congr 1
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [map_smul, Submodule.mkQ_apply]
    rw [e, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_sub, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact hcc
  rw [key]
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))

lemma bal_eq (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (x₀ x₁ : kerA A) (a : GA G) (z : Fin c₂ → GA G)
    (h : ∀ i, (x₁ : Fin c₁ → GA G) i = (x₀ : Fin c₁ → GA G) i * a) :
    (balRel A B).mkQ (x₁ ⊗ₜ Submodule.Quotient.mk z) =
      (balRel A B).mkQ (x₀ ⊗ₜ Submodule.Quotient.mk (fun j => a * z j)) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨x₀, x₁, a, z, h, rfl⟩

lemma kappaK_ker (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    LinearMap.ker (kappaK A B) = balRel A B := by
  apply le_antisymm _ (balRel_le_ker A B)
  classical
  let s : FreeCol pA × FreeCol pB × G → (kerA A ⊗[ZMod 2] H0B B) ⧸ balRel A B := fun t =>
    (balRel A B).mkQ (xK A pA hA t.1 t.2.2 ⊗ₜ Submodule.Quotient.mk (epsVec pB t.2.1 1))
  have hs : ∀ (α : FreeCol pA) (β : FreeCol pB) (g : G),
      (balRel A B).mkQ (xK A pA hA α 1 ⊗ₜ Submodule.Quotient.mk (epsVec pB β g)) = s (α, β, g) := by
    intro α β g
    simp only [s]
    rw [← epsVec_mul pB β g]
    symm
    apply bal_eq
    intro i
    simp only [xK]
    rw [← canonVL_mul A pA hA α g]
  have key : ∀ (x : kerA A) (z : Fin c₂ → GA G),
      (balRel A B).mkQ (x ⊗ₜ Submodule.Quotient.mk z) ∈ Submodule.span (ZMod 2) (Set.range s) := by
    intro x z
    let xv : FreeCol pA → kerA A := fun α =>
      ⟨fun i => canonVL A pA α 1 i * (x : Fin c₁ → GA G) α.1,
        mem_kerA_mul A _ (canonVL_mem A pA hA α 1) _⟩
    have hx : x = ∑ α, xv α := by
      apply (kc_part1 A pA hA).1
      funext α'
      simp only [Submodule.coe_sum, Finset.sum_apply, xv]
      rw [Finset.sum_eq_single α']
      · rw [canonVL_free]
        simp only [epsVec, if_true]
        rw [gOf_one, one_mul]
      · intro α _ hα
        rw [canonVL_free]
        have : α'.1 ≠ α.1 := fun h => hα (Subtype.ext h.symm)
        simp [epsVec, this]
      · simp
    rw [hx, TensorProduct.sum_tmul, map_sum]
    apply Submodule.sum_mem
    intro α _
    have h1 : (balRel A B).mkQ (xv α ⊗ₜ Submodule.Quotient.mk z) =
        (balRel A B).mkQ (xK A pA hA α 1 ⊗ₜ
          Submodule.Quotient.mk (fun j => (x : Fin c₁ → GA G) α.1 * z j)) :=
      bal_eq A B _ _ _ _ (fun i => rfl)
    rw [h1]
    obtain ⟨z', hz'⟩ := (kc_part4 B pB hB).2
      (Submodule.Quotient.mk (fun j => (x : Fin c₁ → GA G) α.1 * z j))
    simp only at hz'
    rw [← hz', extendFree_expand]
    have e : (Submodule.Quotient.mk (∑ β, ∑ g, (z' β).coeff g • epsVec pB β g) : H0B B) =
        ∑ β, ∑ g, (z' β).coeff g • (Submodule.Quotient.mk (epsVec pB β g) : H0B B) := by
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [map_smul, Submodule.mkQ_apply]
    rw [e, TensorProduct.tmul_sum, map_sum]
    apply Submodule.sum_mem
    intro β _
    rw [TensorProduct.tmul_sum, map_sum]
    apply Submodule.sum_mem
    intro g _
    rw [TensorProduct.tmul_smul, map_smul]
    apply Submodule.smul_mem
    rw [hs α β g]
    exact Submodule.subset_span ⟨(α, β, g), rfl⟩
  have hspan : Submodule.span (ZMod 2) (Set.range s) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨t, rfl⟩ := (balRel A B).mkQ_surjective y
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul x q =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact key x z
    | add t t' ht ht' => rw [map_add]; exact Submodule.add_mem _ ht ht'
  let κb := (balRel A B).liftQ (kappaK A B) (balRel_le_ker A B)
  have hsurj : Function.Surjective κb := by
    rw [← LinearMap.range_eq_top, Submodule.range_liftQ]
    exact kappaK_range hr₁ hr₂ A B pA pB hA hB
  have hfin : Module.finrank (ZMod 2) ((kerA A ⊗[ZMod 2] H0B B) ⧸ balRel A B) ≤
      Fintype.card (FreeCol pA × FreeCol pB × G) := by
    rw [← finrank_top (ZMod 2), ← hspan]
    exact finrank_range_le_card s
  have hcard : Fintype.card (FreeCol pA × FreeCol pB × G) = Module.finrank (ZMod 2) (H1Q A B) := by
    rw [kc_part6 hr₁ hr₂ A B pA pB hA hB, Fintype.card_prod, Fintype.card_prod, card_freeCol,
      card_freeCol]
    ring
  have hge : Module.finrank (ZMod 2) (H1Q A B) ≤
      Module.finrank (ZMod 2) ((kerA A ⊗[ZMod 2] H0B B) ⧸ balRel A B) := by
    rw [← finrank_top (ZMod 2) (H1Q A B), ← LinearMap.range_eq_top.mpr hsurj]
    exact LinearMap.finrank_range_le κb
  have heq := le_antisymm (hfin.trans hcard.le) hge
  have hinj : Function.Injective κb :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
  intro t ht
  have h1 : κb (Submodule.Quotient.mk t) = 0 := by
    rw [Submodule.liftQ_apply]
    exact ht
  have h0 : (Submodule.Quotient.mk t : (kerA A ⊗[ZMod 2] H0B B) ⧸ balRel A B) = 0 :=
    hinj (h1.trans (map_zero κb).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

end Kunneth

end MagicPortProof

open MagicPortProof TensorProduct in
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    Function.Bijective (fun x : kerA A => fun α : FreeCol pA => (x : Fin c₁ → GA G) α.1) ∧
    (∀ y : Fin r₁ → GA G, ∃ x : Fin c₁ → GA G, A *ᵥ x = y) ∧
    (∀ y : Fin r₂ → GA G, y ᵥ* B = 0 → y = 0) ∧
    Function.Bijective (fun z : FreeCol pB → GA G =>
      (Submodule.Quotient.mk (extendFree pB z) : H0B B)) ∧
    (∃ κ : kerA A ⊗[ZMod 2] H0B B →ₗ[ZMod 2] H1Q A B,
      (∀ (x : kerA A) (z : Fin c₂ → GA G),
        ∃ h : kunnethVec (r₁ := r₁) (r₂ := r₂) (x : Fin c₁ → GA G) z ∈ kerHX A B,
          κ (x ⊗ₜ Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, h⟩) ∧
      LinearMap.range κ = ⊤ ∧ LinearMap.ker κ = balRel A B) ∧
    Module.finrank (ZMod 2) (H1Q A B) = (c₁ - r₁) * (c₂ - r₂) * Fintype.card G := by
  refine ⟨kc_part1 A pA hA, kc_part2 A pA hA, kc_part3 B pB hB, kc_part4 B pB hB,
    ⟨kappaK A B, fun x z => ⟨kunnethVec_mem_kerHX A B x x.2 z, kappaK_tmul A B x z⟩,
      kappaK_range hr₁ hr₂ A B pA pB hA hB, kappaK_ker hr₁ hr₂ A B pA pB hA hB⟩,
    kc_part6 hr₁ hr₂ A B pA pB hA hB⟩
