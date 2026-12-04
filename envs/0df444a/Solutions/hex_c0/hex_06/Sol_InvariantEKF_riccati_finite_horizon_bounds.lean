-- Prove2me | solution 1 for InvariantEKF.riccati_finite_horizon_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T19:16:15.426191+00:00
-- url     : https://prove2.me/submissions/6de89043-a318-4fe8-bc1f-90ada146bae5

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

noncomputable section

namespace RiccatiBoundsProof

open InvariantEKF

/-! ### Matrix, Loewner, and Quadratic-Form Utilities -/

lemma frob_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frob A) ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mulVec_eucNormSq_le_frob_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (frob A) ^ 2 * (x ⬝ᵥ x) := by
  rw [frob_sq]; unfold dotProduct
  calc ∑ i : m, (A *ᵥ x) i * (A *ᵥ x) i
      = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
        congr 1; ext i; simp [mulVec, dotProduct, sq]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x j * x j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j => A i j) x
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x j * x j := by rw [← Finset.sum_mul]

lemma dotProduct_self_nonneg {m : Type*} [Fintype m] (x : m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dotProduct_cauchy_schwarz {m : Type*} [Fintype m] (x y : m → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m) x y

lemma isHermitian_iff_transpose_eq {m : Type*} {A : Matrix m m ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [IsHermitian, conjTranspose]
  constructor <;> intro h <;> ext i j <;> simpa using congr_fun (congr_fun h i) j

lemma posSemidef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosDef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_posSemidef {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosDef) :
    A.PosSemidef := by
  rw [posSemidef_iff_real]; rw [posDef_iff_real] at hA
  exact ⟨hA.1, fun x => if hx : x = 0 then by simp [hx] else le_of_lt (hA.2 x hx)⟩

lemma loewnerLE_iff {m : Type*} [Fintype m] {A B : Matrix m m ℝ} :
    LoewnerLE A B ↔ (B - A)ᵀ = B - A ∧ ∀ x : m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [LoewnerLE, posSemidef_iff_real]
  constructor
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩
    have hx := hq x; rw [sub_mulVec, dotProduct_sub] at hx; linarith
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩
    rw [sub_mulVec, dotProduct_sub]; linarith [hq x]

lemma loewnerLE_refl {m : Type*} [Fintype m] (A : Matrix m m ℝ) : LoewnerLE A A := by
  rw [loewnerLE_iff]; exact ⟨by simp, fun _ => le_rfl⟩

lemma loewnerLE_trans {m : Type*} [Fintype m] {A B C : Matrix m m ℝ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B C) : LoewnerLE A C := by
  rw [loewnerLE_iff] at h1 h2 ⊢
  refine ⟨?_, fun x => le_trans (h1.2 x) (h2.2 x)⟩
  have hca : C - A = (C - B) + (B - A) := by abel
  rw [hca, transpose_add, h2.1, h1.1]

lemma loewnerLE_add {m : Type*} [Fintype m] {A B C D : Matrix m m ℝ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE C D) : LoewnerLE (A + C) (B + D) := by
  rw [loewnerLE_iff] at h1 h2 ⊢
  refine ⟨?_, fun x => by simp only [add_mulVec, dotProduct_add]; linarith [h1.2 x, h2.2 x]⟩
  have hbd : (B + D) - (A + C) = (B - A) + (D - C) := by abel
  rw [hbd, transpose_add, h1.1, h2.1]

lemma loewnerLE_smul {m : Type*} [Fintype m] {A B : Matrix m m ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : LoewnerLE A B) : LoewnerLE (c • A) (c • B) := by
  rw [loewnerLE_iff] at h ⊢
  exact ⟨by rw [← smul_sub, transpose_smul, h.1],
    fun x => by simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2 x) hc⟩

lemma loewnerLE_smul_one_mono {m : Type*} [Fintype m] [DecidableEq m] {a b : ℝ} (hab : a ≤ b) :
    LoewnerLE (a • (1 : Matrix m m ℝ)) (b • (1 : Matrix m m ℝ)) := by
  rw [loewnerLE_iff]
  refine ⟨by simp, fun x => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hab (dotProduct_self_nonneg x)

lemma quad_conj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (M : Matrix m n ℝ)
    (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * A * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (A *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

lemma loewnerLE_conj {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m m ℝ}
    (h : LoewnerLE A B) (M : Matrix m n ℝ) : LoewnerLE (Mᵀ * A * M) (Mᵀ * B * M) := by
  rw [loewnerLE_iff] at h ⊢
  refine ⟨?_, fun x => by rw [quad_conj, quad_conj]; exact h.2 (M *ᵥ x)⟩
  have : Mᵀ * B * M - Mᵀ * A * M = Mᵀ * (B - A) * M := by simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [this, transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]

lemma loewnerLE_conj' {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m m ℝ}
    (h : LoewnerLE A B) (M : Matrix n m ℝ) : LoewnerLE (M * A * Mᵀ) (M * B * Mᵀ) := by
  simpa [transpose_transpose] using loewnerLE_conj h Mᵀ

lemma posSemidef_conj' {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (M : Matrix n m ℝ) : (M * A * Mᵀ).PosSemidef := by
  have h0 : LoewnerLE (0 : Matrix m m ℝ) A := by simpa [LoewnerLE] using hA
  simpa [LoewnerLE] using loewnerLE_conj' h0 M

lemma posDef_of_loewnerLE_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    {c : ℝ} (hc : 0 < c) (h : LoewnerLE (c • (1 : Matrix m m ℝ)) A) : A.PosDef := by
  rw [loewnerLE_iff] at h; rw [posDef_iff_real]
  refine ⟨?_, fun x hx => ?_⟩
  · have hT := h.1; simp only [transpose_sub, transpose_smul, transpose_one] at hT
    calc Aᵀ = (Aᵀ - c • 1) + c • 1 := by abel
      _ = (A - c • 1) + c • 1 := by rw [hT]
      _ = A := by abel
  · have hq := h.2 x; simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have hpos : 0 < x ⬝ᵥ x := by
      have : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i, hi⟩ := this
      calc 0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : m, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith [mul_pos hc hpos]

lemma posDef_isUnit_det {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := (posDef_iff_real.mp hA).2 v hv_ne
  rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

lemma posDef_inv {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) : A⁻¹.PosDef := by
  have hu := posDef_isUnit_det hA
  rw [posDef_iff_real]
  refine ⟨by rw [transpose_nonsing_inv, (posDef_iff_real.mp hA).1], fun x hx => ?_⟩
  have hAx : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0; apply hx
    calc x = (A * A⁻¹) *ᵥ x := by rw [mul_nonsing_inv _ hu, one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ x) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  have hpos := (posDef_iff_real.mp hA).2 (A⁻¹ *ᵥ x) hAx
  have heq : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
  linarith

lemma posDef_add_posSemidef {m : Type*} [Fintype m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [posDef_iff_real] at hA ⊢; rw [posSemidef_iff_real] at hB
  exact ⟨by rw [transpose_add, hA.1, hB.1], fun x hx => by
    rw [add_mulVec, dotProduct_add]; linarith [hA.2 x hx, hB.2 x]⟩

lemma posSemidef_add {m : Type*} [Fintype m] {A B : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A + B).PosSemidef := by
  rw [posSemidef_iff_real] at hA hB ⊢
  exact ⟨by rw [transpose_add, hA.1, hB.1], fun x => by
    rw [add_mulVec, dotProduct_add]; linarith [hA.2 x, hB.2 x]⟩

lemma posSemidef_finset_sum {m α : Type*} [Fintype m] (s : Finset α)
    (F : α → Matrix m m ℝ) (hF : ∀ i ∈ s, (F i).PosSemidef) :
    (∑ i ∈ s, F i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, posSemidef_iff_real]; exact ⟨by simp, fun _ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact posSemidef_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma quad_finset_sum {m α : Type*} [Fintype m] (s : Finset α)
    (F : α → Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((∑ i ∈ s, F i) *ᵥ x) = ∑ i ∈ s, x ⬝ᵥ (F i *ᵥ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih]

lemma loewnerLE_finset_sum_subset {m α : Type*} [Fintype m] [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (F : α → Matrix m m ℝ)
    (hF : ∀ i ∈ t, (F i).PosSemidef) :
    LoewnerLE (∑ i ∈ s, F i) (∑ i ∈ t, F i) := by
  have hdiff : (∑ i ∈ t, F i) - (∑ i ∈ s, F i) = ∑ i ∈ t \ s, F i := by
    rw [← Finset.sum_sdiff hst]; abel
  rw [LoewnerLE, hdiff]
  exact posSemidef_finset_sum (t \ s) F fun i hi => hF i (Finset.sdiff_subset hi)

lemma dotProduct_symm_mulVec {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : Aᵀ = A)
    (x y : m → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA, dotProduct_comm]

lemma loewnerLE_inv_anti {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE A B) : LoewnerLE B⁻¹ A⁻¹ := by
  have huA := posDef_isUnit_det hA; have huB := posDef_isUnit_det hB
  have hsymA := (posDef_iff_real.mp hA).1
  rw [loewnerLE_iff]
  refine ⟨by rw [transpose_sub, (posDef_iff_real.mp (posDef_inv hA)).1,
      (posDef_iff_real.mp (posDef_inv hB)).1], fun x => ?_⟩
  set z := B⁻¹ *ᵥ x; set w := A⁻¹ *ᵥ x - z
  have hBz : B *ᵥ z = x := by rw [mulVec_mulVec, mul_nonsing_inv _ huB, one_mulVec]
  have h1 : 0 ≤ w ⬝ᵥ (A *ᵥ w) := (posSemidef_iff_real.mp (posDef_posSemidef hA)).2 w
  have h2 : 0 ≤ z ⬝ᵥ ((B - A) *ᵥ z) := (posSemidef_iff_real.mp hle).2 z
  have hAw : A *ᵥ w = x - A *ᵥ z := by
    simp only [w, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ huA, one_mulVec]
  have hdot : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ z := by
    rw [dotProduct_symm_mulVec hsymA (A⁻¹ *ᵥ x) z, mulVec_mulVec, mul_nonsing_inv _ huA,
      one_mulVec, dotProduct_comm]
  have hdiff : w ⬝ᵥ (A *ᵥ w) + z ⬝ᵥ ((B - A) *ᵥ z) = x ⬝ᵥ (A⁻¹ *ᵥ x) - x ⬝ᵥ z := by
    rw [hAw, sub_mulVec, dotProduct_sub, hBz, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hdot, dotProduct_comm (A⁻¹ *ᵥ x) x, dotProduct_comm z x]
    ring
  linarith

lemma smul_one_inv {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

lemma loewnerLE_inv_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : LoewnerLE (c • (1 : Matrix m m ℝ)) A) :
    LoewnerLE A⁻¹ (c⁻¹ • (1 : Matrix m m ℝ)) := by
  have hc1 : (c • (1 : Matrix m m ℝ)).PosDef := posDef_of_loewnerLE_smul_one hc (loewnerLE_refl _)
  simpa [smul_one_inv (ne_of_gt hc)] using loewnerLE_inv_anti hc1 hA hle

lemma loewnerLE_inv_smul_one_rev {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : LoewnerLE A (c • (1 : Matrix m m ℝ))) :
    LoewnerLE (c⁻¹ • (1 : Matrix m m ℝ)) A⁻¹ := by
  have hc1 : (c • (1 : Matrix m m ℝ)).PosDef := posDef_of_loewnerLE_smul_one hc (loewnerLE_refl _)
  simpa [smul_one_inv (ne_of_gt hc)] using loewnerLE_inv_anti hA hc1 hle

lemma posSemidef_cauchy_schwarz {m : Type*} [Fintype m] {M : Matrix m m ℝ} (hM : M.PosSemidef)
    (x y : m → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym := (posSemidef_iff_real.mp hM).1; have hq := (posSemidef_iff_real.mp hM).2
  by_cases hy : y ⬝ᵥ (M *ᵥ y) = 0
  · have hxy : x ⬝ᵥ (M *ᵥ y) = 0 := by
      by_contra hne
      set t : ℝ := -(x ⬝ᵥ (M *ᵥ x) + 1) / (2 * (x ⬝ᵥ (M *ᵥ y)))
      have hpos := hq (x + t • y)
      have hexp : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
          x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
        rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          dotProduct_symm_mulVec hsym y x]
        simp only [smul_eq_mul]; ring
      rw [hexp, hy, mul_zero, add_zero] at hpos
      have hcalc : 2 * t * (x ⬝ᵥ (M *ᵥ y)) = -(x ⬝ᵥ (M *ᵥ x) + 1) := by dsimp [t]; field_simp
      linarith
    rw [hxy, hy]; ring_nf; exact le_rfl
  · have hy_pos : 0 < y ⬝ᵥ (M *ᵥ y) := lt_of_le_of_ne (hq y) (Ne.symm hy)
    set t : ℝ := -(x ⬝ᵥ (M *ᵥ y)) / (y ⬝ᵥ (M *ᵥ y))
    have hpos := hq (x + t • y)
    have hexp : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
        x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_symm_mulVec hsym y x]
      simp only [smul_eq_mul]; ring
    rw [hexp] at hpos
    have hcalc : (x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y))) *
        (y ⬝ᵥ (M *ᵥ y)) = (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      dsimp [t]; field_simp; ring
    have hmul := mul_nonneg hpos (le_of_lt hy_pos)
    linarith

lemma posSemidef_mulVec_sq_le {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {C : ℝ}
    (hA : A.PosSemidef) (hC : 0 ≤ C) (hle : LoewnerLE A (C • (1 : Matrix m m ℝ))) (v : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ (A *ᵥ v)) := by
  have hcs := posSemidef_cauchy_schwarz hA (A *ᵥ v) v
  have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ (A *ᵥ v)) ≤ C * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hle).2 (A *ᵥ v)
  have hnn : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := dotProduct_self_nonneg _
  have hqnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := (posSemidef_iff_real.mp hA).2 v
  by_cases h0 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0
  · rw [h0]; exact mul_nonneg hC hqnn
  · have hpos : 0 < (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := lt_of_le_of_ne hnn (Ne.symm h0)
    have hmul := mul_le_mul_of_nonneg_right h1 hqnn; nlinarith

lemma posDef_le_frob_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) : LoewnerLE A (max 1 (frob A) • (1 : Matrix m m ℝ)) := by
  rw [loewnerLE_iff]
  refine ⟨by simp [(posDef_iff_real.mp hA).1], fun x => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hcs := dotProduct_cauchy_schwarz x (A *ᵥ x)
  have hfr := mulVec_eucNormSq_le_frob_sq A x
  have hqnn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := (posSemidef_iff_real.mp (posDef_posSemidef hA)).2 x
  have hxnn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
  have hfn : 0 ≤ frob A := Real.sqrt_nonneg _
  have hsq : (x ⬝ᵥ (A *ᵥ x)) ^ 2 ≤ (frob A * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (A *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := hcs
      _ ≤ (x ⬝ᵥ x) * ((frob A) ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hfr hxnn
      _ = (frob A * (x ⬝ᵥ x)) ^ 2 := by ring
  have hle1 : x ⬝ᵥ (A *ᵥ x) ≤ frob A * (x ⬝ᵥ x) := by
    nlinarith [mul_nonneg hfn hxnn]
  exact le_trans hle1 (mul_le_mul_of_nonneg_right (le_max_right 1 (frob A)) hxnn)

lemma loewnerLE_transpose_bound {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : LoewnerLE (Mᵀ * M) (c • (1 : Matrix m m ℝ))) :
    LoewnerLE (M * Mᵀ) (c • (1 : Matrix m m ℝ)) := by
  rw [loewnerLE_iff] at h ⊢
  refine ⟨by simp [transpose_mul], fun v => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  set u := Mᵀ *ᵥ v
  have hMu : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ c * (u ⬝ᵥ u) := by
    have hq := h.2 u
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have h1 : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
      simpa [Matrix.mul_one] using quad_conj (1 : Matrix m m ℝ) M u
    linarith
  have hlhs : v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = u ⬝ᵥ u := by
    simpa [u, transpose_transpose, Matrix.mul_one] using quad_conj (1 : Matrix m m ℝ) Mᵀ v
  rw [hlhs]
  have hvu : u ⬝ᵥ u = v ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]
  have hcs := dotProduct_cauchy_schwarz v (M *ᵥ u)
  rw [← hvu] at hcs
  by_cases hu0 : u ⬝ᵥ u = 0
  · rw [hu0]; exact mul_nonneg hc (dotProduct_self_nonneg v)
  · have hupos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm hu0)
    have hmul : (u ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (c * (u ⬝ᵥ u)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hMu (dotProduct_self_nonneg v))
    nlinarith

/-! ### Key Algebraic Identities: Dual Variational & Kalman Update -/

/-- Dual variational inequality for `(A + B)⁻¹`: holds for any `A ≻ 0` and `B ⪰ 0` (even if `B` is singular). -/
lemma inv_add_variational {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (x y : Fin d → ℝ) :
    x ⬝ᵥ ((A + B)⁻¹ *ᵥ x) ≤ (x - B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (x - B *ᵥ y)) + y ⬝ᵥ (B *ᵥ y) := by
  have hAB : (A + B).PosDef := posDef_add_posSemidef hA hB
  have huA := posDef_isUnit_det hA
  have huAB := posDef_isUnit_det hAB
  have hsymA := (posDef_iff_real.mp hA).1
  have hsymB := (posSemidef_iff_real.mp hB).1
  set z := (A + B)⁻¹ *ᵥ x
  have hABz : A *ᵥ z + B *ᵥ z = x := by
    rw [← add_mulVec, mulVec_mulVec, mul_nonsing_inv _ huAB, one_mulVec]
  set w := z - y
  have hxBy : x - B *ᵥ y = A *ᵥ z + B *ᵥ w := by
    rw [← hABz]; simp only [w, mulVec_sub]; abel
  have hterm1 : (A *ᵥ z + B *ᵥ w) ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ z + B *ᵥ w)) =
      z ⬝ᵥ (A *ᵥ z) + 2 * (z ⬝ᵥ (B *ᵥ w)) + (B *ᵥ w) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) := by
    have hAinvAz : A⁻¹ *ᵥ (A *ᵥ z) = z := by rw [mulVec_mulVec, nonsing_inv_mul _ huA, one_mulVec]
    have hAz_Ainv : (A *ᵥ z) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) = z ⬝ᵥ (B *ᵥ w) := by
      rw [dotProduct_symm_mulVec (posDef_iff_real.mp (posDef_inv hA)).1, hAinvAz, dotProduct_comm]
    have hBw_z : (B *ᵥ w) ⬝ᵥ z = z ⬝ᵥ (B *ᵥ w) := dotProduct_comm _ _
    rw [mulVec_add, hAinvAz, add_dotProduct, dotProduct_add, dotProduct_add, hAz_Ainv, hBw_z,
      dotProduct_comm (A *ᵥ z) z]
    ring
  have hnn1 : 0 ≤ (B *ᵥ w) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) :=
    (posSemidef_iff_real.mp (posDef_posSemidef (posDef_inv hA))).2 (B *ᵥ w)
  have hnn2 : 0 ≤ w ⬝ᵥ (B *ᵥ w) := (posSemidef_iff_real.mp hB).2 w
  have hwBw : w ⬝ᵥ (B *ᵥ w) = z ⬝ᵥ (B *ᵥ z) - 2 * (z ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (B *ᵥ y) := by
    simp only [w, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [dotProduct_symm_mulVec hsymB y z]; ring
  have hzw : z ⬝ᵥ (B *ᵥ w) = z ⬝ᵥ (B *ᵥ z) - z ⬝ᵥ (B *ᵥ y) := by
    simp only [w, mulVec_sub, dotProduct_sub]
  have hxz : x ⬝ᵥ z = z ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (B *ᵥ z) := by
    rw [← hABz, add_dotProduct, dotProduct_comm (A *ᵥ z) z, dotProduct_comm (B *ᵥ z) z]
  rw [hxBy, hterm1, hzw]
  change x ⬝ᵥ z ≤ _
  rw [hxz]
  linarith

/-- Kalman measurement update properties: `P⁺ ≻ 0`, `(P⁺)⁻¹ = (P⁻)⁻¹ + Hᵀ N⁻¹ H`,
`P⁺ ⪯ P⁻`, and the dual variational upper bound `μᵀ P⁺ μ ≤ (μ - Hᵀ w)ᵀ P⁻ (μ - Hᵀ w) + wᵀ N w`. -/
lemma kalman_update_props {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix (Fin d) (Fin d) ℝ} {H : Matrix ι (Fin d) ℝ} {N : Matrix ι ι ℝ}
    (hP : P.PosDef) (hN : N.PosDef) :
    let L := kalmanGain P H N
    let Pplus := (1 - L * H) * P
    Pplus.PosDef ∧
    Pplus⁻¹ = P⁻¹ + Hᵀ * N⁻¹ * H ∧
    LoewnerLE Pplus P ∧
    ∀ (μ : Fin d → ℝ) (w : ι → ℝ),
      μ ⬝ᵥ (Pplus *ᵥ μ) ≤ (μ - Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ (μ - Hᵀ *ᵥ w)) + w ⬝ᵥ (N *ᵥ w) := by
  intro L Pplus
  have hsymP := (posDef_iff_real.mp hP).1
  have hsymN := (posDef_iff_real.mp hN).1
  have huP := posDef_isUnit_det hP
  have huN := posDef_isUnit_det hN
  set S : Matrix ι ι ℝ := H * P * Hᵀ + N
  have hS_pd : S.PosDef := posDef_add_posSemidef hN (posSemidef_conj' (posDef_posSemidef hP) H) |> fun h => by
    rwa [add_comm] at h
  have huS := posDef_isUnit_det hS_pd
  have hsymS := (posDef_iff_real.mp hS_pd).1
  have hLS : L * S = P * Hᵀ := by
    dsimp [L, kalmanGain, S]; rw [Matrix.mul_assoc, nonsing_inv_mul _ huS, Matrix.mul_one]
  -- Check (1 - L H) P * (P⁻¹ + Hᵀ N⁻¹ H) = 1
  have hPplus_mul_inv : Pplus * (P⁻¹ + Hᵀ * N⁻¹ * H) = 1 := by
    have hL_N : L * N = Pplus * Hᵀ := by
      have h1 : Pplus * Hᵀ = P * Hᵀ - L * (H * P * Hᵀ) := by
        dsimp [Pplus]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have h2 : L * (H * P * Hᵀ) = L * S - L * N := by
        dsimp [S]; rw [Matrix.mul_add]; abel
      rw [h1, h2, hLS]; abel
    calc Pplus * (P⁻¹ + Hᵀ * N⁻¹ * H)
        = (1 - L * H) * (P * P⁻¹) + (Pplus * Hᵀ) * N⁻¹ * H := by
          dsimp [Pplus]; simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = (1 - L * H) + (L * N) * N⁻¹ * H := by rw [mul_nonsing_inv _ huP, Matrix.mul_one, hL_N]
      _ = (1 - L * H) + L * (N * N⁻¹) * H := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ huN, Matrix.mul_one]; abel
  have hinv_pd : (P⁻¹ + Hᵀ * N⁻¹ * H).PosDef :=
    posDef_add_posSemidef (posDef_inv hP) (by simpa [transpose_transpose] using posSemidef_conj' (posDef_posSemidef (posDef_inv hN)) Hᵀ)
  have hu_inv := posDef_isUnit_det hinv_pd
  have hPplus_eq_inv : Pplus = (P⁻¹ + Hᵀ * N⁻¹ * H)⁻¹ := by
    calc Pplus = Pplus * 1 := (Matrix.mul_one Pplus).symm
      _ = Pplus * ((P⁻¹ + Hᵀ * N⁻¹ * H) * (P⁻¹ + Hᵀ * N⁻¹ * H)⁻¹) := by rw [mul_nonsing_inv _ hu_inv]
      _ = (Pplus * (P⁻¹ + Hᵀ * N⁻¹ * H)) * (P⁻¹ + Hᵀ * N⁻¹ * H)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (P⁻¹ + Hᵀ * N⁻¹ * H)⁻¹ := by rw [hPplus_mul_inv, Matrix.one_mul]
  have hPplus_pd : Pplus.PosDef := by rw [hPplus_eq_inv]; exact posDef_inv hinv_pd
  have hPplus_inv : Pplus⁻¹ = P⁻¹ + Hᵀ * N⁻¹ * H := Matrix.inv_eq_right_inv hPplus_mul_inv
  have hPplus_le_P : LoewnerLE Pplus P := by
    have hle_inv : LoewnerLE P⁻¹ Pplus⁻¹ := by
      rw [hPplus_inv, LoewnerLE]
      have hdiff : P⁻¹ + Hᵀ * N⁻¹ * H - P⁻¹ = Hᵀ * N⁻¹ * H := by abel
      rw [hdiff]
      simpa [transpose_transpose] using posSemidef_conj' (posDef_posSemidef (posDef_inv hN)) Hᵀ
    have hback := loewnerLE_inv_anti (posDef_inv hP) (posDef_inv hPplus_pd) hle_inv
    rwa [nonsing_inv_nonsing_inv _ (posDef_isUnit_det hP),
      nonsing_inv_nonsing_inv _ (posDef_isUnit_det hPplus_pd)] at hback
  -- Dual upper bound: μᵀ P⁺ μ = μᵀ P μ - (H P μ)ᵀ S⁻¹ (H P μ) ≤ (μ - Hᵀ w)ᵀ P (μ - Hᵀ w) + wᵀ N w
  have hdual : ∀ (μ : Fin d → ℝ) (w : ι → ℝ),
      μ ⬝ᵥ (Pplus *ᵥ μ) ≤ (μ - Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ (μ - Hᵀ *ᵥ w)) + w ⬝ᵥ (N *ᵥ w) := by
    intro μ w
    set a := H *ᵥ (P *ᵥ μ)
    have hPplus_quad : μ ⬝ᵥ (Pplus *ᵥ μ) = μ ⬝ᵥ (P *ᵥ μ) - a ⬝ᵥ (S⁻¹ *ᵥ a) := by
      have h1 : Pplus = P - P * Hᵀ * S⁻¹ * H * P := by
        dsimp [Pplus, L, kalmanGain, S]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [h1, sub_mulVec, dotProduct_sub]
      congr 1
      have h2 : (P * Hᵀ * S⁻¹ * H * P) *ᵥ μ = P *ᵥ (Hᵀ *ᵥ (S⁻¹ *ᵥ a)) := by
        simp only [a, Matrix.mul_assoc, ← mulVec_mulVec]
      rw [h2, dotProduct_symm_mulVec hsymP μ _, dotProduct_comm, dotProduct_mulVec,
        vecMul_transpose, dotProduct_comm]
    have hrhs : (μ - Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ (μ - Hᵀ *ᵥ w)) + w ⬝ᵥ (N *ᵥ w) =
        μ ⬝ᵥ (P *ᵥ μ) - 2 * (w ⬝ᵥ a) + w ⬝ᵥ (S *ᵥ w) := by
      have h1 : (Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ μ) = w ⬝ᵥ a := by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      have h2 : μ ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ w)) = w ⬝ᵥ a := by
        rw [dotProduct_symm_mulVec hsymP, h1]
      have h3 : (Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ w)) = w ⬝ᵥ ((H * P * Hᵀ) *ᵥ w) := by
        simpa [transpose_transpose] using (quad_conj P Hᵀ w).symm
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
      have hS_w : w ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ ((H * P * Hᵀ) *ᵥ w) + w ⬝ᵥ (N *ᵥ w) := by
        dsimp [S]; rw [add_mulVec, dotProduct_add]
      linarith
    -- Complete the square: (w - S⁻¹ a)ᵀ S (w - S⁻¹ a) = wᵀ S w - 2 wᵀ a + aᵀ S⁻¹ a ≥ 0
    have hsq : 0 ≤ (w - S⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ (w - S⁻¹ *ᵥ a)) :=
      (posSemidef_iff_real.mp (posDef_posSemidef hS_pd)).2 _
    have hSa : S *ᵥ (S⁻¹ *ᵥ a) = a := by rw [mulVec_mulVec, mul_nonsing_inv _ huS, one_mulVec]
    have hwa : (S⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ a := by
      rw [dotProduct_symm_mulVec hsymS, hSa]
    have hcomp : (w - S⁻¹ *ᵥ a) ⬝ᵥ (S *ᵥ (w - S⁻¹ *ᵥ a)) =
        w ⬝ᵥ (S *ᵥ w) - 2 * (w ⬝ᵥ a) + a ⬝ᵥ (S⁻¹ *ᵥ a) := by
      rw [mulVec_sub, hSa, sub_dotProduct, dotProduct_sub, dotProduct_sub, hwa,
        dotProduct_comm (S⁻¹ *ᵥ a) a]
      ring
    linarith
  exact ⟨hPplus_pd, hPplus_inv, hPplus_le_P, hdual⟩

/-! ### Transition Matrix & Multi-Step Bounded Transition -/

lemma hasMatDerivAt_mul {m n p : Type*} [Fintype n]
    {X : ℝ → Matrix m n ℝ} {Y : ℝ → Matrix n p ℝ}
    {DX : Matrix m n ℝ} {DY : Matrix n p ℝ} {t : ℝ}
    (hX : HasMatDerivAt X DX t) (hY : HasMatDerivAt Y DY t) :
    HasMatDerivAt (fun s => X s * Y s) (DX * Y t + X t * DY) t := by
  intro i k
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ => (hX i j).mul (hY j k)

lemma hasMatDerivWithinAt_mul {m n p : Type*} [Fintype n]
    {X : ℝ → Matrix m n ℝ} {Y : ℝ → Matrix n p ℝ}
    {DX : Matrix m n ℝ} {DY : Matrix n p ℝ} {S : Set ℝ} {t : ℝ}
    (hX : HasMatDerivWithinAt X DX S t) (hY : HasMatDerivWithinAt Y DY S t) :
    HasMatDerivWithinAt (fun s => X s * Y s) (DX * Y t + X t * DY) S t := by
  intro i k
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun j _ => (hX i j).mul (hY j k)

lemma hasMatDerivAt_inv {d : ℕ} {X : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hX : HasMatDerivAt X D t) (hu : IsUnit (X t).det) :
    HasMatDerivAt (fun s => (X s)⁻¹) (-(X t)⁻¹ * D * (X t)⁻¹) t := by
  have hcontX : ContinuousAt X t :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hX i j).continuousAt
  have hcont_det : ContinuousAt (fun s => (X s).det) t :=
    continuous_id.matrix_det.continuousAt.comp hcontX
  have hne_det : (X t).det ≠ 0 := isUnit_iff_ne_zero.mp hu
  have hev_unit : ∀ᶠ s in 𝓝 t, IsUnit (X s).det :=
    (hcont_det.eventually_ne hne_det).mono fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hcont_inv : ContinuousAt (fun s => (X s)⁻¹) t := by
    have hinv_eq : (fun s => (X s)⁻¹) = fun s => (X s).det⁻¹ • (X s).adjugate := by
      ext s i j; simp [Matrix.inv_def, Matrix.smul_apply]
    rw [hinv_eq]
    exact (hcont_det.inv₀ hne_det).smul (continuous_id.matrix_adjugate.continuousAt.comp hcontX)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ s in 𝓝[≠] t,
      slope (fun r => (X r)⁻¹ i j) t s = (-((X s)⁻¹ * ((s - t)⁻¹ • (X s - X t)) * (X t)⁻¹)) i j := by
    filter_upwards [nhdsWithin_le_nhds hev_unit, self_mem_nhdsWithin] with s hs_u _
    have hsub : (X s)⁻¹ - (X t)⁻¹ = -(X s)⁻¹ * (X s - X t) * (X t)⁻¹ := by
      calc (X s)⁻¹ - (X t)⁻¹
          = (X s)⁻¹ * (X t * (X t)⁻¹) - ((X s)⁻¹ * X s) * (X t)⁻¹ := by
            rw [mul_nonsing_inv _ hu, nonsing_inv_mul _ hs_u, Matrix.mul_one, Matrix.one_mul]
        _ = (X s)⁻¹ * (X t - X s) * (X t)⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(X s)⁻¹ * (X s - X t) * (X t)⁻¹ := by
            have : X t - X s = -(X s - X t) := by abel
            rw [this, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
    simp only [slope_def_field]
    have hmul : (s - t)⁻¹ * ((X s)⁻¹ i j - (X t)⁻¹ i j) = ((s - t)⁻¹ • ((X s)⁻¹ - (X t)⁻¹)) i j := by simp
    rw [div_eq_inv_mul, hmul, hsub]; simp
  refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
  have hquot : Tendsto (fun s => (s - t)⁻¹ • (X s - X t)) (𝓝[≠] t) (𝓝 D) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => by
      have hab := hasDerivAt_iff_tendsto_slope.mp (hX a b)
      exact hab.congr fun s => by
        change (s - t)⁻¹ • (X s a b - X t a b) = ((s - t)⁻¹ • (X s - X t)) a b
        simp [Matrix.smul_apply, Matrix.sub_apply]
  have hprod : Tendsto (fun s => -((X s)⁻¹ * ((s - t)⁻¹ • (X s - X t)) * (X t)⁻¹))
      (𝓝[≠] t) (𝓝 (-((X t)⁻¹ * D * (X t)⁻¹))) :=
    (((hcont_inv.tendsto.mono_left nhdsWithin_le_nhds).mul hquot).mul tendsto_const_nhds).neg
  simpa [Matrix.neg_mul] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hprod i) j)

lemma transitionMatrix_props {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ} (hPhi : IsTransitionMatrix A Phi) :
    (∀ s t, IsUnit (Phi s t).det) ∧
    (∀ s t u, Phi t u * Phi s t = Phi s u) ∧
    (∀ s t, (Phi s t)⁻¹ = Phi t s) := by
  have hlocal : ∀ t0 : ℝ, ∃ δ > 0, (∀ r ∈ Metric.ball t0 δ, IsUnit (Phi t0 r).det) ∧
      ∀ (Y : ℝ → Matrix (Fin d) (Fin d) ℝ),
        (∀ r ∈ Metric.ball t0 δ, HasMatDerivAt Y (A r * Y r) r) →
        ∀ r ∈ Metric.ball t0 δ, Y r = Phi t0 r * Y t0 := by
    intro t0
    have hcont : ContinuousAt (fun r => (Phi t0 r).det) t0 :=
      continuous_id.matrix_det.continuousAt.comp
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ((hPhi t0).2 t0 i j).continuousAt)
    have h1 : (Phi t0 t0).det = 1 := by rw [(hPhi t0).1, det_one]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont.eventually_ne (by rw [h1]; exact one_ne_zero))
    refine ⟨δ, hδ, fun r hr => isUnit_iff_ne_zero.mpr (hball r hr), fun Y hY r hr => ?_⟩
    have hZ0 : ∀ x ∈ Metric.ball t0 δ, HasMatDerivAt (fun s => (Phi t0 s)⁻¹ * Y s) 0 x := by
      intro x hx
      have hmul := hasMatDerivAt_mul (hasMatDerivAt_inv ((hPhi t0).2 x)
        (isUnit_iff_ne_zero.mpr (hball x hx))) (hY x hx)
      have hzero : -(Phi t0 x)⁻¹ * (A x * Phi t0 x) * (Phi t0 x)⁻¹ * Y x +
          (Phi t0 x)⁻¹ * (A x * Y x) = 0 := by
        calc _ = -(Phi t0 x)⁻¹ * A x * (Phi t0 x * (Phi t0 x)⁻¹) * Y x + (Phi t0 x)⁻¹ * A x * Y x := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
          _ = -(Phi t0 x)⁻¹ * A x * Y x + (Phi t0 x)⁻¹ * A x * Y x := by
              rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball x hx)), Matrix.mul_one]
          _ = 0 := by simp
      rwa [hzero] at hmul
    have hconst : (Phi t0 r)⁻¹ * Y r = (Phi t0 t0)⁻¹ * Y t0 := by
      ext i j
      set f : ℝ → ℝ := fun s => ((Phi t0 s)⁻¹ * Y s) i j
      have hf : ∀ x ∈ Metric.ball t0 δ, HasDerivAt f 0 x := fun x hx => hZ0 x hx i j
      rcases lt_trichotomy r t0 with hlt | rfl | hlt
      · have hsub : Set.Icc r t0 ⊆ Metric.ball t0 δ :=
          (convex_ball t0 δ).ordConnected.out hr (Metric.mem_ball_self hδ)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
          (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt)); linarith
      · rfl
      · have hsub : Set.Icc t0 r ⊆ Metric.ball t0 δ :=
          (convex_ball t0 δ).ordConnected.out (Metric.mem_ball_self hδ) hr
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
          (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt)); linarith
    rw [(hPhi t0).1, inv_one, Matrix.one_mul] at hconst
    calc Y r = (Phi t0 r * (Phi t0 r)⁻¹) * Y r := by
          rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball r hr)), Matrix.one_mul]
      _ = Phi t0 r * ((Phi t0 r)⁻¹ * Y r) := by rw [Matrix.mul_assoc]
      _ = Phi t0 r * Y t0 := by rw [hconst]
  have hunit : ∀ s t, IsUnit (Phi s t).det := by
    intro s; set U : Set ℝ := {r | IsUnit (Phi s r).det}
    have hclopen : IsClopen U := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro t0 ht0
        obtain ⟨δ, hδ, _, huniq⟩ := hlocal t0
        refine ⟨δ, hδ, fun r hr => ?_⟩
        simp only [Set.mem_compl_iff, U, Set.mem_ofPred_eq] at ht0 ⊢
        rw [huniq (fun x => Phi s x) (fun x _ => (hPhi s).2 x) r hr, det_mul]
        intro hu; exact ht0 (IsUnit.mul_iff.mp hu).2
      · rw [Metric.isOpen_iff]; intro t0 ht0
        obtain ⟨δ, hδ, hball_u, huniq⟩ := hlocal t0
        refine ⟨δ, hδ, fun r hr => ?_⟩
        show IsUnit (Phi s r).det
        rw [huniq (fun x => Phi s x) (fun x _ => (hPhi s).2 x) r hr, det_mul]
        exact (hball_u r hr).mul ht0
    have hU : U = Set.univ := hclopen.eq_univ ⟨s, by simp [U, (hPhi s).1]⟩
    intro t
    have htU : t ∈ U := by rw [hU]; trivial
    exact htU
  have hcocycle : ∀ s t u, Phi t u * Phi s t = Phi s u := by
    intro s t u
    have hZ0 : ∀ x : ℝ, HasMatDerivAt (fun r => (Phi t r)⁻¹ * Phi s r) 0 x := by
      intro x
      have hmul := hasMatDerivAt_mul (hasMatDerivAt_inv ((hPhi t).2 x) (hunit t x)) ((hPhi s).2 x)
      have hzero : -(Phi t x)⁻¹ * (A x * Phi t x) * (Phi t x)⁻¹ * Phi s x +
          (Phi t x)⁻¹ * (A x * Phi s x) = 0 := by
        calc _ = -(Phi t x)⁻¹ * A x * (Phi t x * (Phi t x)⁻¹) * Phi s x + (Phi t x)⁻¹ * A x * Phi s x := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
          _ = -(Phi t x)⁻¹ * A x * Phi s x + (Phi t x)⁻¹ * A x * Phi s x := by
              rw [mul_nonsing_inv _ (hunit t x), Matrix.mul_one]
          _ = 0 := by simp
      rwa [hzero] at hmul
    have hconst : (Phi t u)⁻¹ * Phi s u = (Phi t t)⁻¹ * Phi s t := by
      ext i j
      exact is_const_of_deriv_eq_zero (fun x => (hZ0 x i j).differentiableAt)
        (fun x => (hZ0 x i j).deriv) u t
    rw [(hPhi t).1, inv_one, Matrix.one_mul] at hconst
    calc Phi t u * Phi s t = Phi t u * ((Phi t u)⁻¹ * Phi s u) := by rw [hconst]
      _ = (Phi t u * (Phi t u)⁻¹) * Phi s u := by rw [Matrix.mul_assoc]
      _ = Phi s u := by rw [mul_nonsing_inv _ (hunit t u), Matrix.one_mul]
  exact ⟨hunit, hcocycle, fun s t => Matrix.inv_eq_right_inv (by rw [hcocycle t s t, (hPhi t).1])⟩

lemma boundedTransition_one_le_c {d : ℕ} (hd : 0 < d) {dt c : ℝ} (hdt : 0 < dt)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi) (hbdd : BoundedTransition dt Phi c) : 1 ≤ c := by
  have h0 := hbdd 0 0 ⟨by simp, by simp; linarith⟩ 0 ⟨by simp, by simp; linarith⟩
  rw [(hPhi 0).1, transpose_one, Matrix.mul_one] at h0
  have hq := (loewnerLE_iff.mp h0).2 (Pi.single ⟨0, hd⟩ 1)
  simp only [one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
  have h1 : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single ⟨0, hd⟩ 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [h1, mul_one] at hq; exact hq

lemma boundedTransition_steps {d : ℕ} {dt c : ℝ} (hdt : 0 < dt) (hc : 1 ≤ c)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi) (hbdd : BoundedTransition dt Phi c)
    (n : ℕ) : ∀ k : ℕ,
      LoewnerLE ((Phi (((n + k : ℕ) : ℝ) * dt) ((n : ℝ) * dt))ᵀ *
        Phi (((n + k : ℕ) : ℝ) * dt) ((n : ℝ) * dt)) (c ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props hPhi
  intro k; induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_smul, (hPhi _).1, transpose_one, Matrix.mul_one]
    exact loewnerLE_refl _
  | succ k ih =>
    have hsplit : Phi (((n + (k + 1) : ℕ) : ℝ) * dt) ((n : ℝ) * dt) =
        Phi (((n + k : ℕ) : ℝ) * dt) ((n : ℝ) * dt) *
        Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt) := by
      rw [hcocycle]
    have hstep : LoewnerLE
        ((Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))ᵀ *
          Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))
        (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hcast : (((n + (k + 1) : ℕ) : ℝ) * dt) = (((n + k : ℕ) : ℝ) + 1) * dt := by
        push_cast; ring
      rw [hcast]
      exact hbdd (n + k) _ ⟨by linarith, le_rfl⟩ _ ⟨le_rfl, by linarith⟩
    have hconj := loewnerLE_conj ih (Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))
    have hpow : c ^ k • ((Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))ᵀ *
        Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt)) =
        (Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))ᵀ *
        (c ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hle1 : LoewnerLE ((Phi (((n + (k + 1) : ℕ) : ℝ) * dt) ((n : ℝ) * dt))ᵀ *
        Phi (((n + (k + 1) : ℕ) : ℝ) * dt) ((n : ℝ) * dt))
        (c ^ k • ((Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))ᵀ *
          Phi (((n + (k + 1) : ℕ) : ℝ) * dt) (((n + k : ℕ) : ℝ) * dt))) := by
      rw [hpow, hsplit, transpose_mul]
      simpa [Matrix.mul_assoc] using hconj
    have hle2 := loewnerLE_smul (pow_nonneg (by linarith) k) hstep
    rw [smul_smul, ← pow_succ] at hle2
    exact loewnerLE_trans hle1 hle2

/-! ### Interval Integral Helpers for Matrix Gramians -/

lemma intervalIntegrable_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert c s hc ih =>
    have hfun : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hc
    rw [hfun]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hc
    rw [hfun, Finset.sum_insert hc,
      intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s))
        (intervalIntegrable_finset_sum s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integral_mono_subinterval {f : ℝ → ℝ} {c a b d : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hf : IntervalIntegrable f volume c d)
    (hnn : ∀ x ∈ Set.Icc c d, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in c..d, f x := by
  have hsub : ∀ p q : ℝ, c ≤ p → p ≤ q → q ≤ d → Set.uIcc p q ⊆ Set.uIcc c d := fun p q h1 h2 h3 => by
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (le_trans h1 (le_trans h2 h3))]
    exact Set.Icc_subset_Icc h1 h3
  have hca_i : IntervalIntegrable f volume c a := hf.mono_set (hsub c a le_rfl hca (le_trans hab hbd))
  have hab_i : IntervalIntegrable f volume a b := hf.mono_set (hsub a b hca hab hbd)
  have hbd_i : IntervalIntegrable f volume b d := hf.mono_set (hsub b d (le_trans hca hab) hbd le_rfl)
  have had_i : IntervalIntegrable f volume a d := hf.mono_set (hsub a d hca (le_trans hab hbd) le_rfl)
  have h1 := intervalIntegral.integral_add_adjacent_intervals hab_i hbd_i
  have h2 := intervalIntegral.integral_add_adjacent_intervals hca_i had_i
  have hnn1 : 0 ≤ ∫ x in c..a, f x :=
    intervalIntegral.integral_nonneg hca fun x hx => hnn x ⟨hx.1, le_trans hx.2 (le_trans hab hbd)⟩
  have hnn2 : 0 ≤ ∫ x in b..d, f x :=
    intervalIntegral.integral_nonneg hbd fun x hx => hnn x ⟨le_trans (le_trans hca hab) hx.1, hx.2⟩
  linarith

def matInt {d : ℕ} (F : ℝ → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ s in a..b, F s i j

lemma matInt_quad {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun s => F s i j) volume a b) (v : Fin d → ℝ) :
    v ⬝ᵥ (matInt F a b *ᵥ v) = ∫ s in a..b, v ⬝ᵥ (F s *ᵥ v) := by
  have hint_j : ∀ i : Fin d, IntervalIntegrable (fun s => ∑ j : Fin d, F s i j * v j) volume a b := fun i =>
    intervalIntegrable_finset_sum Finset.univ (fun j s => F s i j * v j) a b
      fun j _ => (hF i j).mul_const (v j)
  have hint_i : ∀ i : Fin d, IntervalIntegrable (fun s => v i * ∑ j : Fin d, F s i j * v j) volume a b := fun i =>
    (hint_j i).const_mul (v i)
  have hrhs : (∫ s in a..b, v ⬝ᵥ (F s *ᵥ v)) =
      ∑ i : Fin d, v i * ∑ j : Fin d, (∫ s in a..b, F s i j) * v j := by
    calc (∫ s in a..b, ∑ i : Fin d, v i * ∑ j : Fin d, F s i j * v j)
        = ∑ i : Fin d, ∫ s in a..b, v i * ∑ j : Fin d, F s i j * v j :=
          integral_finset_sum' Finset.univ _ a b fun i _ => hint_i i
      _ = ∑ i : Fin d, v i * ∫ s in a..b, ∑ j : Fin d, F s i j * v j := by
          congr 1; ext i; exact intervalIntegral.integral_const_mul _ _
      _ = ∑ i : Fin d, v i * ∑ j : Fin d, ∫ s in a..b, F s i j * v j := by
          congr 1; ext i; rw [integral_finset_sum' Finset.univ _ a b fun j _ => (hF i j).mul_const _]
      _ = ∑ i : Fin d, v i * ∑ j : Fin d, (∫ s in a..b, F s i j) * v j := by
          congr 1; ext i; congr 1; congr 1; ext j; exact intervalIntegral.integral_mul_const _ _
  rw [hrhs]; rfl

lemma matInt_conj' {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun s => F s i j) volume a b) (M : Matrix (Fin d) (Fin d) ℝ) :
    M * matInt F a b * Mᵀ = matInt (fun s => M * F s * Mᵀ) a b := by
  ext i j
  simp only [matInt, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hint1 : ∀ k : Fin d, IntervalIntegrable (fun s => (∑ l : Fin d, M i l * F s l k) * M j k) volume a b := fun k =>
    (intervalIntegrable_finset_sum Finset.univ (fun l s => M i l * F s l k) a b
      fun l _ => (hF l k).const_mul _).mul_const _
  rw [integral_finset_sum' Finset.univ _ a b fun k _ => hint1 k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_mul_const]
  congr 1
  rw [integral_finset_sum' Finset.univ _ a b fun l _ => (hF l k).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (intervalIntegral.integral_const_mul _ _).symm

lemma matInt_posSemidef {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i j, IntervalIntegrable (fun s => F s i j) volume a b)
    (hpsd : ∀ s ∈ Set.Icc a b, (F s).PosSemidef) :
    (matInt F a b).PosSemidef := by
  rw [posSemidef_iff_real]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [matInt, transpose_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab] at hs
    have hT := (posSemidef_iff_real.mp (hpsd s hs)).1
    exact congr_fun (congr_fun hT i) j
  · rw [matInt_quad hF]
    exact intervalIntegral.integral_nonneg hab fun s hs => (posSemidef_iff_real.mp (hpsd s hs)).2 v

lemma matInt_integrable_conj' {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun s => F s i j) volume a b) (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ i j, IntervalIntegrable (fun s => (M * F s * Mᵀ) i j) volume a b := fun i j => by
  have hfun : (fun s => (M * F s * Mᵀ) i j) =
      fun s => ∑ k : Fin d, (∑ l : Fin d, M i l * F s l k) * M j k := by
    ext s; simp [Matrix.mul_apply]
  rw [hfun]
  exact intervalIntegrable_finset_sum Finset.univ _ a b fun k _ =>
    (intervalIntegrable_finset_sum Finset.univ _ a b fun l _ => (hF l k).const_mul _).mul_const _

/-! ### Riccati Segment Bounds (No Entrywise Integrability of `Q_est` Needed!) -/

lemma riccati_seg_bounds {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi)
    {P Q_est Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ s ∈ Set.Icc a b, HasMatDerivWithinAt P (A s * P s + P s * (A s)ᵀ + Q_est s) (Set.Icc a b) s)
    (hQ_true_psd : ∀ s, (Q_true s).PosSemidef)
    (hQ_est : ∀ s ∈ Set.Icc a b, (Q_est s).PosSemidef ∧
      LoewnerLE ((2 : ℝ)⁻¹ • Q_true s) (Q_est s) ∧ LoewnerLE (Q_est s) ((2 : ℝ) • Q_true s))
    (hQ_int : ∀ i j, IntervalIntegrable (fun s => (Phi s a * Q_true s * (Phi s a)ᵀ) i j) volume a b)
    (hPa_pd : (P a).PosDef) :
    ∀ t ∈ Set.Icc a b,
      let Wt := matInt (fun s => Phi s t * Q_true s * (Phi s t)ᵀ) a t
      (P t).PosDef ∧
      LoewnerLE (Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt) (P t) ∧
      LoewnerLE (P t) (Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ) • Wt) := by
  obtain ⟨hunit, hcocycle, hinv⟩ := transitionMatrix_props hPhi
  set Z : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => Phi s a * P s * (Phi s a)ᵀ
  have hZ_deriv : ∀ s ∈ Set.Icc a b,
      HasMatDerivWithinAt Z (Phi s a * Q_est s * (Phi s a)ᵀ) (Set.Icc a b) s := by
    intro s hs
    have hinv_eq : (fun r => Phi r a) = (fun r => (Phi a r)⁻¹) := funext fun r => (hinv a r).symm
    have hPhi_d : HasMatDerivAt (fun r => Phi r a) (-(Phi s a * A s)) s := by
      rw [hinv_eq]
      have hd := hasMatDerivAt_inv ((hPhi a).2 s) (hunit a s)
      have heq : -(Phi a s)⁻¹ * (A s * Phi a s) * (Phi a s)⁻¹ = -(Phi s a * A s) := by
        calc _ = -((Phi a s)⁻¹ * A s * (Phi a s * (Phi a s)⁻¹)) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(Phi s a * A s) := by rw [mul_nonsing_inv _ (hunit a s), Matrix.mul_one, hinv a s]
      rwa [heq] at hd
    have hPhi_dw : HasMatDerivWithinAt (fun r => Phi r a) (-(Phi s a * A s)) (Set.Icc a b) s :=
      fun i j => (hPhi_d i j).hasDerivWithinAt
    have hPhiT_dw : HasMatDerivWithinAt (fun r => (Phi r a)ᵀ) (-(Phi s a * A s))ᵀ (Set.Icc a b) s :=
      fun i j => hPhi_dw j i
    have h2 := hasMatDerivWithinAt_mul (hasMatDerivWithinAt_mul hPhi_dw (hP s hs)) hPhiT_dw
    have hsimp : (-(Phi s a * A s) * P s + Phi s a * (A s * P s + P s * (A s)ᵀ + Q_est s)) * (Phi s a)ᵀ +
        Phi s a * P s * (-(Phi s a * A s))ᵀ = Phi s a * Q_est s * (Phi s a)ᵀ := by
      simp only [transpose_neg, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]; abel
    rwa [hsimp] at h2
  -- First prove symmetry of Z(t) (hence P(t)) on [a, b] via derivative of (Z - Zᵀ) = 0
  have hZ_sym : ∀ t ∈ Set.Icc a b, (Z t)ᵀ = Z t := by
    intro t ht
    have hZa : (Z a)ᵀ = Z a := by simp [Z, (hPhi a).1, (posDef_iff_real.mp hPa_pd).1]
    ext i j
    set g : ℝ → ℝ := fun s => Z s j i - Z s i j
    have hg_d : ∀ s ∈ Set.Icc a b, HasDerivWithinAt g 0 (Set.Icc a b) s := fun s hs => by
      have hsymQ : (Phi s a * Q_est s * (Phi s a)ᵀ)ᵀ = Phi s a * Q_est s * (Phi s a)ᵀ := by
        simp [transpose_mul, (posSemidef_iff_real.mp (hQ_est s hs).1).1, Matrix.mul_assoc]
      have hij : (Phi s a * Q_est s * (Phi s a)ᵀ) j i - (Phi s a * Q_est s * (Phi s a)ᵀ) i j = 0 := by
        have := congr_fun (congr_fun hsymQ i) j; simp [transpose_apply] at this; linarith
      simpa [g, hij] using (hZ_deriv s hs j i).fun_sub (hZ_deriv s hs i j)
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have := congr_fun (congr_fun hZa i) j; simpa using this
    · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
        (fun s hs => (hg_d s (hsub hs)).continuousWithinAt.mono hsub)
        (fun s hs => (hg_d s (hsub (Set.Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (Set.Ioo_subset_Ioo_right ht.2 hs).1 (Set.Ioo_subset_Ioo_right ht.2 hs).2))
      have hgt : g t = g a := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt)); linarith
      have hga : g a = 0 := by
        have := congr_fun (congr_fun hZa i) j; simp [g, transpose_apply] at this ⊢; linarith
      have : g t = 0 := by linarith
      simp [g, transpose_apply] at this ⊢; linarith
  intro t ht
  have hat : a ≤ t := ht.1
  have hsub_at : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
  have hQ_int_at : ∀ i j, IntervalIntegrable (fun s => (Phi s a * Q_true s * (Phi s a)ᵀ) i j) volume a t :=
    fun i j => (hQ_int i j).mono_set hsub_at
  have hQt_int : ∀ i j, IntervalIntegrable (fun s => (Phi s t * Q_true s * (Phi s t)ᵀ) i j) volume a t := by
    intro i j
    have heq : (fun s => (Phi s t * Q_true s * (Phi s t)ᵀ) i j) =
        fun s => (Phi a t * (Phi s a * Q_true s * (Phi s a)ᵀ) * (Phi a t)ᵀ) i j := by
      ext s
      have h1 : Phi a t * Phi s a = Phi s t := hcocycle s a t
      have hmat : Phi s t * Q_true s * (Phi s t)ᵀ =
          Phi a t * (Phi s a * Q_true s * (Phi s a)ᵀ) * (Phi a t)ᵀ := by
        calc Phi s t * Q_true s * (Phi s t)ᵀ
            = (Phi a t * Phi s a) * Q_true s * (Phi a t * Phi s a)ᵀ := by rw [h1]
          _ = Phi a t * (Phi s a * Q_true s * (Phi s a)ᵀ) * (Phi a t)ᵀ := by
              simp only [transpose_mul, Matrix.mul_assoc]
      rw [hmat]
    rw [heq]; exact matInt_integrable_conj' hQ_int_at (Phi a t) i j
  set Wt := matInt (fun s => Phi s t * Q_true s * (Phi s t)ᵀ) a t
  set Wa := matInt (fun s => Phi s a * Q_true s * (Phi s a)ᵀ) a t
  have hWt_eq : Phi a t * Wa * (Phi a t)ᵀ = Wt := by
    rw [matInt_conj' hQ_int_at (Phi a t)]
    ext i j; simp only [Wt, matInt, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : Phi a t * Phi s a = Phi s t := hcocycle s a t
    have hmat : Phi a t * (Phi s a * Q_true s * (Phi s a)ᵀ) * (Phi a t)ᵀ =
        Phi s t * Q_true s * (Phi s t)ᵀ := by
      calc Phi a t * (Phi s a * Q_true s * (Phi s a)ᵀ) * (Phi a t)ᵀ
          = (Phi a t * Phi s a) * Q_true s * (Phi a t * Phi s a)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Phi s t * Q_true s * (Phi s t)ᵀ := by rw [h1]
    rw [hmat]
  have hPt_eq_Z : P t = Phi a t * Z t * (Phi a t)ᵀ := by
    have hc1 : Phi a t * Phi t a = 1 := by rw [hcocycle t a t, (hPhi t).1]
    have hc2 : (Phi t a)ᵀ * (Phi a t)ᵀ = 1 := by rw [← transpose_mul, hc1, transpose_one]
    calc P t = 1 * P t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Phi a t * Phi t a) * P t * ((Phi t a)ᵀ * (Phi a t)ᵀ) := by rw [hc1, hc2]
      _ = Phi a t * Z t * (Phi a t)ᵀ := by simp only [Z, Matrix.mul_assoc]
  -- Prove Z bounds: P a + (1/2) • Wa ⪯ Z t ⪯ P a + 2 • Wa
  have hZ_bounds : LoewnerLE (P a + (2 : ℝ)⁻¹ • Wa) (Z t) ∧ LoewnerLE (Z t) (P a + (2 : ℝ) • Wa) := by
    have hsymPa := (posDef_iff_real.mp hPa_pd).1
    have hsymWa : Waᵀ = Wa := (posSemidef_iff_real.mp (matInt_posSemidef hat hQ_int_at
      fun s _ => posSemidef_conj' (hQ_true_psd s) (Phi s a))).1
    have hsymZt := hZ_sym t ht
    have hquad_u : ∀ u : Fin d → ℝ,
        u ⬝ᵥ (P a *ᵥ u) + (2 : ℝ)⁻¹ * (u ⬝ᵥ (Wa *ᵥ u)) ≤ u ⬝ᵥ (Z t *ᵥ u) ∧
        u ⬝ᵥ (Z t *ᵥ u) ≤ u ⬝ᵥ (P a *ᵥ u) + (2 : ℝ) * (u ⬝ᵥ (Wa *ᵥ u)) := by
      intro u
      set fv : ℝ → ℝ := fun s => u ⬝ᵥ (Z s *ᵥ u)
      set f' : ℝ → ℝ := fun s => u ⬝ᵥ ((Phi s a * Q_est s * (Phi s a)ᵀ) *ᵥ u)
      set g_true : ℝ → ℝ := fun s => u ⬝ᵥ ((Phi s a * Q_true s * (Phi s a)ᵀ) *ᵥ u)
      have hfv_d : ∀ s ∈ Set.Icc a b, HasDerivWithinAt fv (f' s) (Set.Icc a b) s := fun s hs => by
        show HasDerivWithinAt (fun r => ∑ i, u i * ∑ j, Z r i j * u j)
          (∑ i, u i * ∑ j, (Phi s a * Q_est s * (Phi s a)ᵀ) i j * u j) (Set.Icc a b) s
        exact HasDerivWithinAt.fun_sum fun i _ =>
          (HasDerivWithinAt.fun_sum fun j _ => (hZ_deriv s hs i j).mul_const (u j)).const_mul (u i)
      have hg_int : IntervalIntegrable g_true volume a t := by
        have hfun : g_true = fun s => ∑ i : Fin d, u i * ∑ j : Fin d, (Phi s a * Q_true s * (Phi s a)ᵀ) i j * u j := rfl
        rw [hfun]
        exact intervalIntegrable_finset_sum Finset.univ _ a t fun i _ =>
          (intervalIntegrable_finset_sum Finset.univ _ a t fun j _ => (hQ_int_at i j).mul_const _).const_mul _
      have hf'_int : IntervalIntegrable f' volume a t := by
        have hae_eq : f' =ᵐ[volume.restrict (Set.uIoc a t)] deriv fv := by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          have hae_ne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
          filter_upwards [hae_ne] with s hne hs
          rw [Set.uIoc_of_le hat] at hs
          have hs_oo : s ∈ Set.Ioo a t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
          have hs_oo_b : s ∈ Set.Ioo a b := Set.Ioo_subset_Ioo_right ht.2 hs_oo
          exact ((hfv_d s (Set.Ioo_subset_Icc_self hs_oo_b)).hasDerivAt
            (Icc_mem_nhds hs_oo_b.1 hs_oo_b.2)).deriv.symm
        have haes : AEStronglyMeasurable f' (volume.restrict (Set.uIoc a t)) :=
          (measurable_deriv fv).aestronglyMeasurable.congr hae_eq.symm
        refine (hg_int.const_mul 2).mono_fun' haes ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with s hs
        rw [Set.uIoc_of_le hat] at hs
        have hs_ab : s ∈ Set.Icc a b := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        have hnn : 0 ≤ f' s := (posSemidef_iff_real.mp (posSemidef_conj' (hQ_est s hs_ab).1 (Phi s a))).2 u
        have hup : f' s ≤ 2 * g_true s := by
          have hle := loewnerLE_conj' (hQ_est s hs_ab).2.2 (Phi s a)
          have hq := (loewnerLE_iff.mp hle).2 u
          simpa [f', g_true, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul] using hq
        rw [Real.norm_of_nonneg hnn]; exact hup
      have hftc : (∫ s in a..t, f' s) = fv t - fv a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat
        · exact fun s hs => (hfv_d s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt.mono
            (Set.Icc_subset_Icc_right ht.2)
        · intro s hs
          have hs_b := Set.Ioo_subset_Ioo_right ht.2 hs
          exact (hfv_d s (Set.Ioo_subset_Icc_self hs_b)).hasDerivAt (Icc_mem_nhds hs_b.1 hs_b.2)
        · exact hf'_int
      have hZa : fv a = u ⬝ᵥ (P a *ᵥ u) := by simp [fv, Z, (hPhi a).1]
      have hWa_q : u ⬝ᵥ (Wa *ᵥ u) = ∫ s in a..t, g_true s := matInt_quad hQ_int_at u
      have hlo : (∫ s in a..t, (2 : ℝ)⁻¹ * g_true s) ≤ ∫ s in a..t, f' s := by
        apply intervalIntegral.integral_mono_on hat (hg_int.const_mul _) hf'_int
        intro s hs
        have hs_ab : s ∈ Set.Icc a b := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hle := loewnerLE_conj' (hQ_est s hs_ab).2.1 (Phi s a)
        simpa [f', g_true, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul] using
          (loewnerLE_iff.mp hle).2 u
      have hhi : (∫ s in a..t, f' s) ≤ ∫ s in a..t, (2 : ℝ) * g_true s := by
        apply intervalIntegral.integral_mono_on hat hf'_int (hg_int.const_mul _)
        intro s hs
        have hs_ab : s ∈ Set.Icc a b := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hle := loewnerLE_conj' (hQ_est s hs_ab).2.2 (Phi s a)
        simpa [f', g_true, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul] using
          (loewnerLE_iff.mp hle).2 u
      rw [intervalIntegral.integral_const_mul, ← hWa_q] at hlo hhi
      rw [hftc, hZa] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    constructor
    · rw [loewnerLE_iff]
      exact ⟨by simp [transpose_sub, transpose_add, transpose_smul, hsymPa, hsymWa, hsymZt],
        fun u => by simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; exact (hquad_u u).1⟩
    · rw [loewnerLE_iff]
      exact ⟨by simp [transpose_sub, transpose_add, transpose_smul, hsymPa, hsymWa, hsymZt],
        fun u => by simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; exact (hquad_u u).2⟩
  -- Conjugate Z bounds by Phi a t to get P t bounds!
  have hlo_Pt : LoewnerLE (Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt) (P t) := by
    have h1 := loewnerLE_conj' hZ_bounds.1 (Phi a t)
    rw [← hPt_eq_Z] at h1
    have h2 : Phi a t * (P a + (2 : ℝ)⁻¹ • Wa) * (Phi a t)ᵀ =
        Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt := by
      rw [← hWt_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rwa [h2] at h1
  have hhi_Pt : LoewnerLE (P t) (Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ) • Wt) := by
    have h1 := loewnerLE_conj' hZ_bounds.2 (Phi a t)
    rw [← hPt_eq_Z] at h1
    have h2 : Phi a t * (P a + (2 : ℝ) • Wa) * (Phi a t)ᵀ =
        Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ) • Wt := by
      rw [← hWt_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rwa [h2] at h1
  have hPt_pd : (P t).PosDef := by
    have hWt_psd : Wt.PosSemidef := matInt_posSemidef hat hQt_int fun s _ => posSemidef_conj' (hQ_true_psd s) (Phi s t)
    have hA_pd : (Phi a t * P a * (Phi a t)ᵀ).PosDef := by
      rw [posDef_iff_real]
      refine ⟨by simp [transpose_mul, (posDef_iff_real.mp hPa_pd).1, Matrix.mul_assoc], fun v hv => ?_⟩
      have hTv_ne : (Phi a t)ᵀ *ᵥ v ≠ 0 := by
        intro h0; apply hv
        have hTinv : (Phi t a)ᵀ * (Phi a t)ᵀ = 1 := by
          rw [← transpose_mul, hcocycle t a t, (hPhi t).1, transpose_one]
        calc v = ((Phi t a)ᵀ * (Phi a t)ᵀ) *ᵥ v := by rw [hTinv, one_mulVec]
          _ = (Phi t a)ᵀ *ᵥ ((Phi a t)ᵀ *ᵥ v) := by rw [← mulVec_mulVec]
          _ = 0 := by rw [h0, mulVec_zero]
      have hq := (posDef_iff_real.mp hPa_pd).2 ((Phi a t)ᵀ *ᵥ v) hTv_ne
      simpa [transpose_transpose] using (quad_conj (P a) (Phi a t)ᵀ v).symm ▸ hq
    have hsum_pd : (Phi a t * P a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt).PosDef :=
      posDef_add_posSemidef hA_pd (by
        rw [posSemidef_iff_real] at hWt_psd ⊢
        exact ⟨by rw [transpose_smul, hWt_psd.1], fun x => by
          simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg (by norm_num) (hWt_psd.2 x)⟩)
    rw [posDef_iff_real] at hsum_pd ⊢
    have hsymPt : (P t)ᵀ = P t := by
      rw [hPt_eq_Z]; simp [transpose_mul, hZ_sym t ht, Matrix.mul_assoc]
    exact ⟨hsymPt, fun v hv => lt_of_lt_of_le (hsum_pd.2 v hv) ((loewnerLE_iff.mp hlo_Pt).2 v)⟩
  exact ⟨hPt_pd, hlo_Pt, hhi_Pt⟩

/-! ### Core Context & Modular Lemmas for `d > 0` -/

structure RiccatiCtx {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix ι (Fin d) ℝ) (Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (N_true : ℕ → Matrix ι ι ℝ) (dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ)
    (P0 : Matrix (Fin d) (Fin d) ℝ) (t0 : ℝ) (m : ℕ)
    (Q_est : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) (N_est : ℕ → Matrix ι ι ℝ)
    (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  hd : 0 < d
  hPhi : IsTransitionMatrix A Phi
  hQ_true_psd : ∀ s, (Q_true s).PosSemidef
  hdt : 0 < dt
  hα₁ : 0 < α₁
  hα₂ : 0 < α₂
  hβ₁ : 0 < β₁
  hβ₂ : 0 < β₂
  hδ₃ : 0 < δ₃
  hc : 1 ≤ c
  hM : 1 ≤ M
  hDP : DeystPriceConditions dt Phi Q_true H N_true α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M
  hbdd : BoundedTransition dt Phi c
  hP0 : P0.PosDef
  ht0 : 0 ≤ t0
  hm : ⌊t0 / dt⌋₊ ≤ m
  hRic : IsRiccatiRun A H Q_est (fun n => N_est (n + 1)) dt t0 P0 Ps
  hQ_est : ∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
    (Q_est n t).PosSemidef ∧ LoewnerLE ((2 : ℝ)⁻¹ • Q_true t) (Q_est n t) ∧
    LoewnerLE (Q_est n t) ((2 : ℝ) • Q_true t)
  hN_est : ∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m,
    LoewnerLE ((2 : ℝ)⁻¹ • N_true (n + 1)) (N_est (n + 1)) ∧
    LoewnerLE (N_est (n + 1)) ((2 : ℝ) • N_true (n + 1))

lemma ctx_t0_lt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {n : ℕ} (hn : ⌊t0 / dt⌋₊ ≤ n) : t0 < ((n : ℝ) + 1) * dt := by
  have hlt : t0 / dt < (⌊t0 / dt⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t0 / dt)
  have hle : (⌊t0 / dt⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : t0 / dt < (n : ℝ) + 1 := lt_of_lt_of_le hlt (by linarith)
  exact (div_lt_iff₀ ctx.hdt).mp h1

lemma ctx_seg_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {n : ℕ} (hn : ⌊t0 / dt⌋₊ ≤ n) : max t0 ((n : ℝ) * dt) ≤ ((n : ℝ) + 1) * dt :=
  max_le (le_of_lt (ctx_t0_lt ctx hn)) (by linarith [ctx.hdt])

lemma ctx_max_eq_of_gt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {k : ℕ} (hk : ⌊t0 / dt⌋₊ + 1 ≤ k) : max t0 ((k : ℝ) * dt) = (k : ℝ) * dt := by
  have hlt : t0 < (k : ℝ) * dt := by
    have h1 := ctx_t0_lt ctx (le_refl ⌊t0 / dt⌋₊)
    have h2 : (⌊t0 / dt⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [ctx.hdt]
  exact max_eq_right (le_of_lt hlt)

lemma ctx_N_true_pd {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {k : ℕ} (hk : 1 ≤ k) : (N_true k).PosDef :=
  posDef_of_loewnerLE_smul_one ctx.hδ₃ (ctx.hDP.2.2.1 k hk)

lemma ctx_N_est_pd {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {n : ℕ} (hn : n ∈ Set.Icc ⌊t0 / dt⌋₊ m) : (N_est (n + 1)).PosDef := by
  have h1 := ctx.hDP.2.2.1 (n + 1) (by omega)
  have h2 := loewnerLE_smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) h1
  rw [smul_smul] at h2
  exact posDef_of_loewnerLE_smul_one (by positivity [ctx.hδ₃]) (loewnerLE_trans h2 (ctx.hN_est n hn).1)

/-- Integrability of `Phi s t_ref * Q_true s * (Phi s t_ref)ᵀ` on `[a, b] ⊆ [n*dt, (n+M)*dt]`. -/
lemma ctx_Q_true_int {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    (n : ℕ) (t_ref a b : ℝ) (ha : (n : ℝ) * dt ≤ a) (hab : a ≤ b) (hb : b ≤ ((n + M : ℕ) : ℝ) * dt) :
    ∀ i j, IntervalIntegrable (fun s => (Phi s t_ref * Q_true s * (Phi s t_ref)ᵀ) i j) volume a b := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props ctx.hPhi
  have hdp := (ctx.hDP.2.2.2.1 (n + M) (by omega)).1
  have hsub_eq : (((n + M - M : ℕ) : ℝ) * dt) = (n : ℝ) * dt := by simp
  rw [hsub_eq] at hdp
  have hsub : Set.uIcc a b ⊆ Set.uIcc ((n : ℝ) * dt) (((n + M : ℕ) : ℝ) * dt) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_trans ha (le_trans hab hb))]
    exact Set.Icc_subset_Icc ha hb
  have hbase : ∀ i j, IntervalIntegrable
      (fun s => (Phi s (((n + M : ℕ) : ℝ) * dt) * Q_true s * (Phi s (((n + M : ℕ) : ℝ) * dt))ᵀ) i j) volume a b :=
    fun i j => (hdp i j).mono_set hsub
  intro i j
  have heq : (fun s => (Phi s t_ref * Q_true s * (Phi s t_ref)ᵀ) i j) =
      fun s => (Phi (((n + M : ℕ) : ℝ) * dt) t_ref *
        (Phi s (((n + M : ℕ) : ℝ) * dt) * Q_true s * (Phi s (((n + M : ℕ) : ℝ) * dt))ᵀ) *
        (Phi (((n + M : ℕ) : ℝ) * dt) t_ref)ᵀ) i j := by
    ext s
    have h1 : Phi (((n + M : ℕ) : ℝ) * dt) t_ref * Phi s (((n + M : ℕ) : ℝ) * dt) = Phi s t_ref := hcocycle _ _ _
    have hmat : Phi s t_ref * Q_true s * (Phi s t_ref)ᵀ =
        Phi (((n + M : ℕ) : ℝ) * dt) t_ref *
          (Phi s (((n + M : ℕ) : ℝ) * dt) * Q_true s * (Phi s (((n + M : ℕ) : ℝ) * dt))ᵀ) *
          (Phi (((n + M : ℕ) : ℝ) * dt) t_ref)ᵀ := by
      calc Phi s t_ref * Q_true s * (Phi s t_ref)ᵀ
          = (Phi (((n + M : ℕ) : ℝ) * dt) t_ref * Phi s (((n + M : ℕ) : ℝ) * dt)) * Q_true s *
            (Phi (((n + M : ℕ) : ℝ) * dt) t_ref * Phi s (((n + M : ℕ) : ℝ) * dt))ᵀ := by rw [h1]
        _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]
    rw [hmat]
  rw [heq]
  exact matInt_integrable_conj' hbase _ i j

/-- Upper bound `Wt ⪯ (α₂ * c ^ M) • 1` for any sub-segment `[a, t] ⊆ segIcc t0 dt n`. -/
lemma ctx_seg_W_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {n : ℕ} (hn : ⌊t0 / dt⌋₊ ≤ n) {t : ℝ} (ht : t ∈ segIcc t0 dt n) :
    LoewnerLE (matInt (fun s => Phi s t * Q_true s * (Phi s t)ᵀ) (max t0 ((n : ℝ) * dt)) t)
      ((α₂ * c ^ M) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props ctx.hPhi
  set a := max t0 ((n : ℝ) * dt)
  have ha_ge : (n : ℝ) * dt ≤ a := le_max_right _ _
  have hat : a ≤ t := ht.1
  have ht_le : t ≤ ((n : ℝ) + 1) * dt := ht.2
  have hM1 : ((n : ℝ) + 1) * dt ≤ ((n + M : ℕ) : ℝ) * dt := by
    have : (n : ℝ) + 1 ≤ ((n + M : ℕ) : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast ctx.hM]
    nlinarith [ctx.hdt]
  have hdp := ctx.hDP.2.2.2.1 (n + M) (by omega)
  have hsub_eq : (((n + M - M : ℕ) : ℝ) * dt) = (n : ℝ) * dt := by simp
  have hdp_int := hdp.1; rw [hsub_eq] at hdp_int
  have hWt_int := ctx_Q_true_int ctx n t a t ha_ge hat (le_trans ht_le hM1)
  have hWt_psd := matInt_posSemidef hat hWt_int fun s _ => posSemidef_conj' (ctx.hQ_true_psd s) (Phi s t)
  rw [loewnerLE_iff]
  refine ⟨by simp [transpose_sub, (posSemidef_iff_real.mp hWt_psd).1], fun v => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [matInt_quad hWt_int v]
  set tM := ((n + M : ℕ) : ℝ) * dt
  set w := (Phi tM t)ᵀ *ᵥ v
  have hintegrand_eq : ∀ s, v ⬝ᵥ ((Phi s t * Q_true s * (Phi s t)ᵀ) *ᵥ v) =
      w ⬝ᵥ ((Phi s tM * Q_true s * (Phi s tM)ᵀ) *ᵥ w) := fun s => by
    have h1 : (Phi s t)ᵀ *ᵥ v = (Phi s tM)ᵀ *ᵥ w := by
      rw [mulVec_mulVec, ← transpose_mul, hcocycle s tM t]
    have h2 := quad_conj (Q_true s) (Phi s t)ᵀ v
    have h3 := quad_conj (Q_true s) (Phi s tM)ᵀ w
    simp only [transpose_transpose] at h2 h3
    rw [h2, h3, h1]
  have hfull_int : IntervalIntegrable (fun s => w ⬝ᵥ ((Phi s tM * Q_true s * (Phi s tM)ᵀ) *ᵥ w))
      volume ((n : ℝ) * dt) tM := by
    have hfun : (fun s => w ⬝ᵥ ((Phi s tM * Q_true s * (Phi s tM)ᵀ) *ᵥ w)) =
        fun s => ∑ i : Fin d, w i * ∑ j : Fin d, (Phi s tM * Q_true s * (Phi s tM)ᵀ) i j * w j := rfl
    rw [hfun]
    exact intervalIntegrable_finset_sum Finset.univ _ _ _ fun i _ =>
      (intervalIntegrable_finset_sum Finset.univ _ _ _ fun j _ => (hdp_int i j).mul_const _).const_mul _
  have hle_ctrl : (∫ s in a..t, v ⬝ᵥ ((Phi s t * Q_true s * (Phi s t)ᵀ) *ᵥ v)) ≤
      w ⬝ᵥ (ctrlGramian dt Phi Q_true M (n + M) *ᵥ w) := by
    calc (∫ s in a..t, v ⬝ᵥ ((Phi s t * Q_true s * (Phi s t)ᵀ) *ᵥ v))
        = ∫ s in a..t, w ⬝ᵥ ((Phi s tM * Q_true s * (Phi s tM)ᵀ) *ᵥ w) :=
          intervalIntegral.integral_congr fun s _ => hintegrand_eq s
      _ ≤ ∫ s in ((n : ℝ) * dt)..tM, w ⬝ᵥ ((Phi s tM * Q_true s * (Phi s tM)ᵀ) *ᵥ w) :=
          integral_mono_subinterval ha_ge hat (le_trans ht_le hM1) hfull_int fun s _ =>
            (posSemidef_iff_real.mp (posSemidef_conj' (ctx.hQ_true_psd s) (Phi s tM))).2 w
      _ = w ⬝ᵥ (matInt (fun s => Phi s tM * Q_true s * (Phi s tM)ᵀ) ((n : ℝ) * dt) tM *ᵥ w) :=
          (matInt_quad hdp_int w).symm
      _ = w ⬝ᵥ (ctrlGramian dt Phi Q_true M (n + M) *ᵥ w) := by
          congr 2; ext i j; simp [matInt, ctrlGramian, tM]
  have hctrl_le : w ⬝ᵥ (ctrlGramian dt Phi Q_true M (n + M) *ᵥ w) ≤ α₂ * (w ⬝ᵥ w) := by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hdp.2.2).2 w
  -- Bound w ⬝ᵥ w = v ⬝ᵥ (Phi tM t * (Phi tM t)ᵀ *ᵥ v) ≤ c^M * (v ⬝ᵥ v)
  -- Factor Phi tM t = Phi ((n+1)*dt) t * Phi tM ((n+1)*dt)
  have hw_le : w ⬝ᵥ w ≤ c ^ M * (v ⬝ᵥ v) := by
    have hsplit : Phi tM t = Phi (((n + 1 : ℕ) : ℝ) * dt) t * Phi tM (((n + 1 : ℕ) : ℝ) * dt) := by
      rw [hcocycle]
    have hM_sub : M = (M - 1) + 1 := by have := ctx.hM; omega
    have hsteps := boundedTransition_steps ctx.hdt ctx.hc ctx.hPhi ctx.hbdd (n + 1) (M - 1)
    have hsteps_eq : n + 1 + (M - 1) = n + M := by have := ctx.hM; omega
    rw [hsteps_eq] at hsteps
    have hstepsT := loewnerLE_transpose_bound (pow_nonneg (by linarith [ctx.hc]) (M - 1)) hsteps
    have h1step : LoewnerLE ((Phi (((n + 1 : ℕ) : ℝ) * dt) t)ᵀ * Phi (((n + 1 : ℕ) : ℝ) * dt) t)
        (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hcast : (((n + 1 : ℕ) : ℝ) * dt) = ((n : ℝ) + 1) * dt := by push_cast; ring
      rw [hcast]
      exact ctx.hbdd n _ ⟨by linarith [ctx.hdt], le_rfl⟩ t ⟨le_trans ha_ge hat, ht_le⟩
    have h1stepT := loewnerLE_transpose_bound (by linarith [ctx.hc]) h1step
    set u := (Phi (((n + 1 : ℕ) : ℝ) * dt) t)ᵀ *ᵥ v
    have hw_eq : w = (Phi tM (((n + 1 : ℕ) : ℝ) * dt))ᵀ *ᵥ u := by
      dsimp [w, u]; rw [hsplit, transpose_mul, mulVec_mulVec]
    have h1 : w ⬝ᵥ w ≤ c ^ (M - 1) * (u ⬝ᵥ u) := by
      rw [hw_eq]
      have hq := (loewnerLE_iff.mp hstepsT).2 u
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
      have hlhs : u ⬝ᵥ ((Phi tM (((n + 1 : ℕ) : ℝ) * dt) * (Phi tM (((n + 1 : ℕ) : ℝ) * dt))ᵀ) *ᵥ u) =
          ((Phi tM (((n + 1 : ℕ) : ℝ) * dt))ᵀ *ᵥ u) ⬝ᵥ ((Phi tM (((n + 1 : ℕ) : ℝ) * dt))ᵀ *ᵥ u) := by
        have h := quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) (Phi tM (((n + 1 : ℕ) : ℝ) * dt))ᵀ u
        rw [transpose_transpose, Matrix.mul_one, one_mulVec] at h; exact h
      linarith
    have h2 : u ⬝ᵥ u ≤ c * (v ⬝ᵥ v) := by
      have hq := (loewnerLE_iff.mp h1stepT).2 v
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
      have hlhs : v ⬝ᵥ ((Phi (((n + 1 : ℕ) : ℝ) * dt) t * (Phi (((n + 1 : ℕ) : ℝ) * dt) t)ᵀ) *ᵥ v) =
          u ⬝ᵥ u := by
        have h := quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) (Phi (((n + 1 : ℕ) : ℝ) * dt) t)ᵀ v
        rw [transpose_transpose, Matrix.mul_one, one_mulVec] at h; exact h
      linarith
    calc w ⬝ᵥ w ≤ c ^ (M - 1) * (u ⬝ᵥ u) := h1
      _ ≤ c ^ (M - 1) * (c * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith [ctx.hc]) _)
      _ = c ^ ((M - 1) + 1) * (v ⬝ᵥ v) := by rw [pow_succ]; ring
      _ = c ^ M * (v ⬝ᵥ v) := by rw [← hM_sub]
  calc (∫ s in a..t, v ⬝ᵥ ((Phi s t * Q_true s * (Phi s t)ᵀ) *ᵥ v))
      ≤ α₂ * (w ⬝ᵥ w) := le_trans hle_ctrl hctrl_le
    _ ≤ α₂ * (c ^ M * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hw_le (le_of_lt ctx.hα₂)
    _ = α₂ * c ^ M * (v ⬝ᵥ v) := by ring

/-- Step 1: Every `Ps k (max t0 (k*dt))` and `Ps n t` on the horizon is `PosDef`, and satisfies
the exact segment Loewner bounds. -/
lemma ctx_posDef_and_seg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps) :
    (∀ k ∈ Set.Icc ⌊t0 / dt⌋₊ (m + 1), (Ps k (max t0 ((k : ℝ) * dt))).PosDef) ∧
    (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
      let a := max t0 ((n : ℝ) * dt)
      let Wt := matInt (fun s => Phi s t * Q_true s * (Phi s t)ᵀ) a t
      (Ps n t).PosDef ∧
      LoewnerLE (Phi a t * Ps n a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt) (Ps n t) ∧
      LoewnerLE (Ps n t) (Phi a t * Ps n a * (Phi a t)ᵀ + (2 : ℝ) • Wt)) := by
  set n0 := ⌊t0 / dt⌋₊
  have hP0_eq : Ps n0 (max t0 ((n0 : ℝ) * dt)) = P0 := by
    have hn0_le : (n0 : ℝ) * dt ≤ t0 := by
      have := Nat.floor_le (div_nonneg ctx.ht0 (le_of_lt ctx.hdt))
      exact (le_div_iff₀ ctx.hdt).mp this
    rw [max_eq_left hn0_le]
    exact (ctx.hRic n0 (ctx_t0_lt ctx le_rfl)).1 hn0_le
  have hpost_pd : ∀ k ∈ Set.Icc n0 (m + 1), (Ps k (max t0 ((k : ℝ) * dt))).PosDef := by
    intro k hk
    have hk1 : n0 ≤ k := hk.1
    have hk2 : k ≤ m + 1 := hk.2
    obtain ⟨j, rfl⟩ : ∃ j, k = n0 + j := ⟨k - n0, by omega⟩
    clear hk hk1
    induction j with
    | zero => simpa [hP0_eq] using ctx.hP0
    | succ j ih =>
      have hn_mem : n0 + j ∈ Set.Icc n0 m := ⟨by omega, by omega⟩
      have hpd_a := ih (by omega)
      have hric := ctx.hRic (n0 + j) (ctx_t0_lt ctx (by omega))
      set a := max t0 (((n0 + j : ℕ) : ℝ) * dt)
      set b := (((n0 + j : ℕ) : ℝ) + 1) * dt
      have hab : a ≤ b := ctx_seg_le ctx (by omega)
      have hb_le : b ≤ (((n0 + j + M : ℕ) : ℝ) * dt) := by
        have : ((n0 + j : ℕ) : ℝ) + 1 ≤ ((n0 + j + M : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast ctx.hM]
        nlinarith [ctx.hdt]
      have hseg := riccati_seg_bounds ctx.hPhi hab hric.2.1 ctx.hQ_true_psd
        (ctx.hQ_est (n0 + j) hn_mem)
        (ctx_Q_true_int ctx (n0 + j) a a b (le_max_right _ _) hab hb_le) hpd_a
      have hprior_pd : (Ps (n0 + j) b).PosDef := (hseg b ⟨hab, le_rfl⟩).1
      have hupd := (kalman_update_props (H := H) hprior_pd (ctx_N_est_pd ctx hn_mem)).1
      have hmax_eq : max t0 (((n0 + (j + 1) : ℕ) : ℝ) * dt) = b := by
        rw [ctx_max_eq_of_gt ctx (by omega)]; dsimp [b]; push_cast; ring
      rw [hmax_eq]
      have heq_p : Ps (n0 + (j + 1)) b =
          (1 - kalmanGain (Ps (n0 + j) b) H (N_est (n0 + j + 1)) * H) * Ps (n0 + j) b := by
        simpa [Nat.add_assoc, b] using hric.2.2
      rw [heq_p]; exact hupd
  refine ⟨hpost_pd, fun n hn t ht => ?_⟩
  have hric := ctx.hRic n (ctx_t0_lt ctx hn.1)
  set a := max t0 ((n : ℝ) * dt)
  set b := ((n : ℝ) + 1) * dt
  have hab : a ≤ b := ctx_seg_le ctx hn.1
  have hb_le : b ≤ ((n + M : ℕ) : ℝ) * dt := by
    have : (n : ℝ) + 1 ≤ ((n + M : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast ctx.hM]
    nlinarith [ctx.hdt]
  exact riccati_seg_bounds ctx.hPhi hab hric.2.1 ctx.hQ_true_psd (ctx.hQ_est n hn)
    (ctx_Q_true_int ctx n a a b (le_max_right _ _) hab hb_le)
    (hpost_pd n ⟨hn.1, by have := hn.2; omega⟩) t ht

/-- Single-segment propagation bounds: from `lmin • 1 ⪯ Ps n a ⪯ lmax • 1` to
`(lmin / c) • 1 ⪯ Ps n t ⪯ (lmax * c + 2 * α₂ * c^M) • 1` for all `t ∈ segIcc t0 dt n`. -/
lemma ctx_seg_prop_bounds {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {n : ℕ} (hn : n ∈ Set.Icc ⌊t0 / dt⌋₊ m) {lmin lmax : ℝ} (hlmin : 0 < lmin) (hlmax : 0 < lmax)
    (hlo : LoewnerLE (lmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n (max t0 ((n : ℝ) * dt))))
    (hhi : LoewnerLE (Ps n (max t0 ((n : ℝ) * dt))) (lmax • (1 : Matrix (Fin d) (Fin d) ℝ)))
    {t : ℝ} (ht : t ∈ segIcc t0 dt n) :
    LoewnerLE ((lmin / c) • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n t) ∧
    LoewnerLE (Ps n t) ((lmax * c + 2 * α₂ * c ^ M) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props ctx.hPhi
  have hseg := (ctx_posDef_and_seg ctx).2 n hn t ht
  set a := max t0 ((n : ℝ) * dt)
  set Wt := matInt (fun s => Phi s t * Q_true s * (Phi s t)ᵀ) a t
  have ha_ge : (n : ℝ) * dt ≤ a := le_max_right _ _
  have ha_le : a ≤ ((n : ℝ) + 1) * dt := ctx_seg_le ctx hn.1
  have ht_ge : (n : ℝ) * dt ≤ t := le_trans ha_ge ht.1
  have ht_le : t ≤ ((n : ℝ) + 1) * dt := ht.2
  have hPhi_at_T : LoewnerLE (Phi a t * (Phi a t)ᵀ) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    loewnerLE_transpose_bound (by linarith [ctx.hc]) (ctx.hbdd n a ⟨ha_ge, ha_le⟩ t ⟨ht_ge, ht_le⟩)
  have hPhi_ta : LoewnerLE ((Phi t a)ᵀ * Phi t a) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    ctx.hbdd n t ⟨ht_ge, ht_le⟩ a ⟨ha_ge, ha_le⟩
  have hPhi_at_lo : LoewnerLE (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) (Phi a t * (Phi a t)ᵀ) := by
    have hpd : ((Phi t a)ᵀ * Phi t a).PosDef := by
      rw [posDef_iff_real]
      refine ⟨by simp [transpose_mul], fun v hv => ?_⟩
      have hne : Phi t a *ᵥ v ≠ 0 := by
        intro h0; apply hv
        calc v = (Phi a t * Phi t a) *ᵥ v := by rw [hcocycle t a t, (ctx.hPhi t).1, one_mulVec]
          _ = Phi a t *ᵥ (Phi t a *ᵥ v) := by rw [← mulVec_mulVec]
          _ = 0 := by rw [h0, mulVec_zero]
      have hq : v ⬝ᵥ (((Phi t a)ᵀ * Phi t a) *ᵥ v) = (Phi t a *ᵥ v) ⬝ᵥ (Phi t a *ᵥ v) := by
        simpa [Matrix.mul_one] using quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) (Phi t a) v
      rw [hq]
      obtain ⟨i, hi⟩ : ∃ i, (Phi t a *ᵥ v) i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
    have hinv_eq : ((Phi t a)ᵀ * Phi t a)⁻¹ = Phi a t * (Phi a t)ᵀ := by
      apply Matrix.inv_eq_right_inv
      have h1 : Phi t a * Phi a t = 1 := by rw [hcocycle a t a, (ctx.hPhi a).1]
      have h2 : (Phi t a)ᵀ * (Phi a t)ᵀ = 1 := by rw [← transpose_mul, hcocycle t a t, (ctx.hPhi t).1, transpose_one]
      calc (Phi t a)ᵀ * Phi t a * (Phi a t * (Phi a t)ᵀ)
          = (Phi t a)ᵀ * (Phi t a * Phi a t) * (Phi a t)ᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, h2]
    simpa [hinv_eq] using loewnerLE_inv_smul_one_rev (by linarith [ctx.hc]) hpd hPhi_ta
  constructor
  · have hWt_int := ctx_Q_true_int ctx n t a t ha_ge ht.1 (by
      have : (n : ℝ) + 1 ≤ ((n + M : ℕ) : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast ctx.hM]
      nlinarith [ctx.hdt])
    have hWt_psd := matInt_posSemidef ht.1 hWt_int fun s _ => posSemidef_conj' (ctx.hQ_true_psd s) (Phi s t)
    have h1 : LoewnerLE (lmin • (Phi a t * (Phi a t)ᵀ)) (Phi a t * Ps n a * (Phi a t)ᵀ) := by
      simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using loewnerLE_conj' hlo (Phi a t)
    have h2 : LoewnerLE ((lmin / c) • (1 : Matrix (Fin d) (Fin d) ℝ)) (lmin • (Phi a t * (Phi a t)ᵀ)) := by
      have := loewnerLE_smul (le_of_lt hlmin) hPhi_at_lo
      rwa [smul_smul, ← div_eq_mul_inv] at this
    have h3 : LoewnerLE (Phi a t * Ps n a * (Phi a t)ᵀ) (Phi a t * Ps n a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt) := by
      rw [LoewnerLE]
      have hdiff : Phi a t * Ps n a * (Phi a t)ᵀ + (2 : ℝ)⁻¹ • Wt - Phi a t * Ps n a * (Phi a t)ᵀ =
          (2 : ℝ)⁻¹ • Wt := by abel
      rw [hdiff, posSemidef_iff_real]
      rw [posSemidef_iff_real] at hWt_psd
      exact ⟨by rw [transpose_smul, hWt_psd.1], fun x => by
        simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg (by norm_num) (hWt_psd.2 x)⟩
    exact loewnerLE_trans h2 (loewnerLE_trans h1 (loewnerLE_trans h3 hseg.2.1))
  · have h1 : LoewnerLE (Phi a t * Ps n a * (Phi a t)ᵀ) (lmax • (Phi a t * (Phi a t)ᵀ)) := by
      simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using loewnerLE_conj' hhi (Phi a t)
    have h2 : LoewnerLE (lmax • (Phi a t * (Phi a t)ᵀ)) ((lmax * c) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have := loewnerLE_smul (le_of_lt hlmax) hPhi_at_T
      rwa [smul_smul] at this
    have hW := loewnerLE_smul (by norm_num : (0 : ℝ) ≤ 2) (ctx_seg_W_le ctx hn.1 ht)
    rw [smul_smul] at hW
    have hsum := loewnerLE_add (loewnerLE_trans h1 h2) hW
    have hcomb : (lmax * c) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * (α₂ * c ^ M)) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (lmax * c + 2 * α₂ * c ^ M) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← add_smul]; congr 1; ring
    rw [hcomb] at hsum
    exact loewnerLE_trans hseg.2.2 hsum

/-! ### Transient Horizon Bounds (`n0 ≤ k ≤ n0 + M`) -/

def stepMax (c α₂ : ℝ) (M : ℕ) (x : ℝ) : ℝ := x * c + 2 * α₂ * c ^ M
def stepMin (c hsq δ₃ : ℝ) (x : ℝ) : ℝ := (c / x + 2 * hsq / δ₃)⁻¹

lemma stepMax_mono {c α₂ : ℝ} {M : ℕ} (hc : 1 ≤ c) (hα₂ : 0 < α₂) :
    ∀ {x y : ℝ}, x ≤ y → stepMax c α₂ M x ≤ stepMax c α₂ M y := fun hxy => by
  unfold stepMax; nlinarith

lemma stepMax_le_self {c α₂ : ℝ} {M : ℕ} (hc : 1 ≤ c) (hα₂ : 0 < α₂) {x : ℝ} (hx : 0 < x) :
    x ≤ stepMax c α₂ M x := by
  unfold stepMax
  have h1 : 0 < 2 * α₂ * c ^ M := mul_pos (by linarith) (pow_pos (by linarith) M)
  nlinarith

lemma stepMax_iter_pos {c α₂ : ℝ} {M : ℕ} (hc : 1 ≤ c) (hα₂ : 0 < α₂) {x : ℝ} (hx : 0 < x) :
    ∀ j, 0 < (stepMax c α₂ M)^[j] x := by
  intro j; induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_lt_of_le ih (stepMax_le_self hc hα₂ ih)

lemma stepMax_iter_mono {c α₂ : ℝ} {M : ℕ} (hc : 1 ≤ c) (hα₂ : 0 < α₂) {x : ℝ} (hx : 0 < x) :
    ∀ {i j : ℕ}, i ≤ j → (stepMax c α₂ M)^[i] x ≤ (stepMax c α₂ M)^[j] x := by
  intro i j hij; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact le_trans ih (stepMax_le_self hc hα₂ (stepMax_iter_pos hc hα₂ hx _))

lemma stepMin_pos {c hsq δ₃ : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ hsq) (hδ₃ : 0 < δ₃) {x : ℝ} (hx : 0 < x) :
    0 < stepMin c hsq δ₃ x := by
  unfold stepMin; exact inv_pos.mpr (by positivity)

lemma stepMin_le_self {c hsq δ₃ : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ hsq) (hδ₃ : 0 < δ₃) {x : ℝ} (hx : 0 < x) :
    stepMin c hsq δ₃ x ≤ x := by
  unfold stepMin
  have hden : x⁻¹ ≤ c / x + 2 * hsq / δ₃ := by
    have h1 : x⁻¹ ≤ c / x := by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hx]
    have h2 : 0 ≤ 2 * hsq / δ₃ := by positivity
    linarith
  calc (c / x + 2 * hsq / δ₃)⁻¹ ≤ (x⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hx) hden
    _ = x := inv_inv x

lemma stepMin_iter_pos {c hsq δ₃ : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ hsq) (hδ₃ : 0 < δ₃) {x : ℝ} (hx : 0 < x) :
    ∀ j, 0 < (stepMin c hsq δ₃)^[j] x := by
  intro j; induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact stepMin_pos hc hh hδ₃ ih

lemma stepMin_iter_anti {c hsq δ₃ : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ hsq) (hδ₃ : 0 < δ₃) {x : ℝ} (hx : 0 < x) :
    ∀ {i j : ℕ}, i ≤ j → (stepMin c hsq δ₃)^[j] x ≤ (stepMin c hsq δ₃)^[i] x := by
  intro i j hij; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact le_trans (stepMin_le_self hc hh hδ₃ (stepMin_iter_pos hc hh hδ₃ hx _)) ih

lemma ctx_transient_bounds {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps) :
    let lmax0 := max 1 (frob P0)
    let lmin0 := (max 1 (frob P0⁻¹))⁻¹
    ∀ k ∈ Set.Icc ⌊t0 / dt⌋₊ (min (m + 1) (⌊t0 / dt⌋₊ + M)),
      LoewnerLE ((stepMin c ((frob H) ^ 2) δ₃)^[M] lmin0 • (1 : Matrix (Fin d) (Fin d) ℝ))
        (Ps k (max t0 ((k : ℝ) * dt))) ∧
      LoewnerLE (Ps k (max t0 ((k : ℝ) * dt)))
        ((stepMax c α₂ M)^[M] lmax0 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro lmax0 lmin0
  set n0 := ⌊t0 / dt⌋₊
  have hlmax0 : 0 < lmax0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlmin0 : 0 < lmin0 := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hP0_hi : LoewnerLE P0 (lmax0 • (1 : Matrix (Fin d) (Fin d) ℝ)) := posDef_le_frob_smul_one ctx.hP0
  have hP0_lo : LoewnerLE (lmin0 • (1 : Matrix (Fin d) (Fin d) ℝ)) P0 := by
    have h1 := posDef_le_frob_smul_one (posDef_inv ctx.hP0)
    have h2 := loewnerLE_inv_smul_one_rev (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (posDef_inv ctx.hP0) h1
    rwa [nonsing_inv_nonsing_inv _ (posDef_isUnit_det ctx.hP0)] at h2
  have hP0_eq : Ps n0 (max t0 ((n0 : ℝ) * dt)) = P0 := by
    have hn0_le : (n0 : ℝ) * dt ≤ t0 :=
      (le_div_iff₀ ctx.hdt).mp (Nat.floor_le (div_nonneg ctx.ht0 (le_of_lt ctx.hdt)))
    rw [max_eq_left hn0_le]; exact (ctx.hRic n0 (ctx_t0_lt ctx le_rfl)).1 hn0_le
  have hstep_ind : ∀ j : ℕ, n0 + j ≤ m + 1 →
      LoewnerLE ((stepMin c ((frob H) ^ 2) δ₃)^[j] lmin0 • (1 : Matrix (Fin d) (Fin d) ℝ))
        (Ps (n0 + j) (max t0 (((n0 + j : ℕ) : ℝ) * dt))) ∧
      LoewnerLE (Ps (n0 + j) (max t0 (((n0 + j : ℕ) : ℝ) * dt)))
        ((stepMax c α₂ M)^[j] lmax0 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro j; induction j with
    | zero => intro _; simpa [hP0_eq] using ⟨hP0_lo, hP0_hi⟩
    | succ j ih =>
      intro hj
      obtain ⟨hlo_j, hhi_j⟩ := ih (by omega)
      have hn_mem : n0 + j ∈ Set.Icc n0 m := ⟨by omega, by omega⟩
      have hlmin_pos := stepMin_iter_pos ctx.hc (sq_nonneg (frob H)) ctx.hδ₃ hlmin0 j
      have hlmax_pos := stepMax_iter_pos (M := M) ctx.hc ctx.hα₂ hlmax0 j
      set b := (((n0 + j : ℕ) : ℝ) + 1) * dt
      have hb_mem : b ∈ segIcc t0 dt (n0 + j) := ⟨ctx_seg_le ctx (by omega), le_rfl⟩
      obtain ⟨hlo_pre, hhi_pre⟩ := ctx_seg_prop_bounds ctx hn_mem hlmin_pos hlmax_pos hlo_j hhi_j hb_mem
      have hprior_pd := ((ctx_posDef_and_seg ctx).2 (n0 + j) hn_mem b hb_mem).1
      have hN_pd := ctx_N_est_pd ctx hn_mem
      have hupd := kalman_update_props (H := H) hprior_pd hN_pd
      have hric := ctx.hRic (n0 + j) (ctx_t0_lt ctx (by omega))
      have hmax_eq : max t0 (((n0 + (j + 1) : ℕ) : ℝ) * dt) = b := by
        rw [ctx_max_eq_of_gt ctx (by omega)]; dsimp [b]; push_cast; ring
      have heq_p : Ps (n0 + (j + 1)) b =
          (1 - kalmanGain (Ps (n0 + j) b) H (N_est (n0 + j + 1)) * H) * Ps (n0 + j) b := by
        simpa [Nat.add_assoc, b] using hric.2.2
      rw [hmax_eq, heq_p, Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · -- Lower bound via (P⁺)⁻¹ = (P⁻)⁻¹ + Hᵀ N_est⁻¹ H ⪯ (c / lmin_j + 2 frob(H)² / δ₃) • 1
        have h1 : LoewnerLE (Ps (n0 + j) b)⁻¹ ((c / (stepMin c ((frob H) ^ 2) δ₃)^[j] lmin0) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          have := loewnerLE_inv_smul_one (div_pos hlmin_pos (by linarith [ctx.hc])) hprior_pd hlo_pre
          rwa [inv_div] at this
        have hN_lo : LoewnerLE ((δ₃ / 2) • (1 : Matrix ι ι ℝ)) (N_est (n0 + j + 1)) := by
          have := loewnerLE_smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (ctx.hDP.2.2.1 (n0 + j + 1) (by omega))
          rw [smul_smul, show (2 : ℝ)⁻¹ * δ₃ = δ₃ / 2 by ring] at this
          exact loewnerLE_trans this (ctx.hN_est (n0 + j) hn_mem).1
        have hNinv : LoewnerLE (N_est (n0 + j + 1))⁻¹ ((2 / δ₃) • (1 : Matrix ι ι ℝ)) := by
          have := loewnerLE_inv_smul_one (by positivity [ctx.hδ₃]) hN_pd hN_lo
          rwa [inv_div] at this
        have hH_term : LoewnerLE (Hᵀ * (N_est (n0 + j + 1))⁻¹ * H)
            ((2 * (frob H) ^ 2 / δ₃) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          have hc1 := loewnerLE_conj hNinv H
          have hHTH : LoewnerLE (Hᵀ * H) ((frob H) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
            rw [loewnerLE_iff]; refine ⟨by simp [transpose_mul], fun x => ?_⟩
            simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
            have hq : x ⬝ᵥ ((Hᵀ * H) *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
              simpa [Matrix.mul_one] using quad_conj (1 : Matrix ι ι ℝ) H x
            rw [hq]; exact mulVec_eucNormSq_le_frob_sq H x
          have hc2 := loewnerLE_smul (by positivity [ctx.hδ₃] : 0 ≤ 2 / δ₃) hHTH
          rw [smul_smul, show 2 / δ₃ * (frob H) ^ 2 = 2 * (frob H) ^ 2 / δ₃ by ring] at hc2
          have hsimp : Hᵀ * ((2 / δ₃) • (1 : Matrix ι ι ℝ)) * H = (2 / δ₃) • (Hᵀ * H) := by
            simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          rw [hsimp] at hc1
          exact loewnerLE_trans hc1 hc2
        have hinv_le : LoewnerLE ((1 - kalmanGain (Ps (n0 + j) b) H (N_est (n0 + j + 1)) * H) * Ps (n0 + j) b)⁻¹
            ((c / (stepMin c ((frob H) ^ 2) δ₃)^[j] lmin0 + 2 * (frob H) ^ 2 / δ₃) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          rw [hupd.2.1, add_smul]
          exact loewnerLE_add h1 hH_term
        have hback := loewnerLE_inv_smul_one_rev (by positivity [ctx.hc, ctx.hδ₃]) (posDef_inv hupd.1) hinv_le
        rwa [nonsing_inv_nonsing_inv _ (posDef_isUnit_det hupd.1)] at hback
      · exact loewnerLE_trans hupd.2.2.1 hhi_pre
  intro k hk
  have hk1 : n0 ≤ k := hk.1
  have hk2 : k ≤ m + 1 := le_trans hk.2 (min_le_left _ _)
  have hk3 : k ≤ n0 + M := le_trans hk.2 (min_le_right _ _)
  obtain ⟨j, rfl⟩ : ∃ j, k = n0 + j := ⟨k - n0, by omega⟩
  have hj_M : j ≤ M := by omega
  have hj_m : n0 + j ≤ m + 1 := by omega
  obtain ⟨hlo, hhi⟩ := hstep_ind j hj_m
  exact ⟨loewnerLE_trans (loewnerLE_smul_one_mono (stepMin_iter_anti ctx.hc (sq_nonneg (frob H)) ctx.hδ₃ hlmin0 hj_M)) hlo,
    loewnerLE_trans hhi (loewnerLE_smul_one_mono (stepMax_iter_mono ctx.hc ctx.hα₂ hlmax0 hj_M))⟩

/-! ### Steady-State Upper Bound (`k ≥ n0 + M + 1`) via Dual Vectors -/

lemma ctx_steady_upper {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {k : ℕ} (hk_lo : ⌊t0 / dt⌋₊ + M + 1 ≤ k) (hk_hi : k ≤ m + 1) :
    LoewnerLE (Ps k (max t0 ((k : ℝ) * dt)))
      ((2 / β₁ + 2 * (M : ℝ) * α₂ * β₂ / β₁) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props ctx.hPhi
  have ⟨hpost_pd, hseg_all⟩ := ctx_posDef_and_seg ctx
  have hk_M1 : M + 1 ≤ k := by omega
  have hO_bds := ctx.hDP.2.2.2.2 k hk_M1
  have hC_bds := ctx.hDP.2.2.2.1 k (by omega)
  set Ok := obsGramian dt Phi H N_true M k
  have hOk_pd : Ok.PosDef := posDef_of_loewnerLE_smul_one ctx.hβ₁ hO_bds.1
  have huOk := posDef_isUnit_det hOk_pd
  have hOk_inv_le : LoewnerLE Ok⁻¹ (β₁⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    loewnerLE_inv_smul_one ctx.hβ₁ hOk_pd hO_bds.1
  have hmax_k : max t0 ((k : ℝ) * dt) = (k : ℝ) * dt := ctx_max_eq_of_gt ctx (by omega)
  rw [hmax_k, loewnerLE_iff]
  have hPpost_pd : ∀ r ∈ Set.Icc (k - M) k, (Ps r ((r : ℝ) * dt)).PosDef := fun r hr => by
    have hr1 : k - M ≤ r := hr.1; have hr2 : r ≤ k := hr.2
    have := hpost_pd r ⟨by omega, by omega⟩
    rwa [ctx_max_eq_of_gt ctx (by omega)] at this
  refine ⟨by simp [transpose_sub, (posDef_iff_real.mp (hPpost_pd k ⟨by omega, le_rfl⟩)).1], fun v => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  -- Define dual vectors w_i, M_i, q_i, S_r, μ_r
  set z := Ok⁻¹ *ᵥ v
  let Mterm : ℕ → Matrix (Fin d) (Fin d) ℝ := fun i =>
    (Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ * Hᵀ * (N_true i)⁻¹ * H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt)
  have hMterm_psd : ∀ i ∈ Finset.Icc (k - M) k, (Mterm i).PosSemidef := fun i hi => by
    have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
    have hNi_inv := posDef_posSemidef (posDef_inv (ctx_N_true_pd ctx hi1))
    have h1 : Mterm i = (H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ * (N_true i)⁻¹ *
        (H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt)) := by
      simp only [Mterm, transpose_mul, Matrix.mul_assoc]
    have h0 : LoewnerLE (0 : Matrix ι ι ℝ) (N_true i)⁻¹ := by simpa [LoewnerLE] using hNi_inv
    rw [h1]; simpa [LoewnerLE] using loewnerLE_conj h0 (H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt))
  let w : ℕ → ι → ℝ := fun i => (N_true i)⁻¹ *ᵥ (H *ᵥ (Phi ((k : ℝ) * dt) ((i : ℝ) * dt) *ᵥ z))
  let Svec : ℕ → Fin d → ℝ := fun r => (∑ i ∈ Finset.Icc (k - M) r, Mterm i) *ᵥ z
  let μ : ℕ → Fin d → ℝ := fun r => (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ Svec r
  have hOk_eq : Ok = ∑ i ∈ Finset.Icc (k - M) k, Mterm i := rfl
  have hSk : Svec k = v := by
    dsimp [Svec]; rw [← hOk_eq, mulVec_mulVec, mul_nonsing_inv _ huOk, one_mulVec]
  have hμk : μ k = v := by dsimp [μ]; rw [(ctx.hPhi _).1, transpose_one, one_mulVec, hSk]
  have hMterm_z : ∀ i, Mterm i *ᵥ z = (Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ *ᵥ (Hᵀ *ᵥ w i) := fun i => by
    simp only [Mterm, w, Matrix.mul_assoc, ← mulVec_mulVec]
  -- Key telescoping step for r ∈ [k - M, k]
  have hμ_base : μ (k - M) - Hᵀ *ᵥ w (k - M) = 0 := by
    dsimp [μ, Svec]
    rw [Finset.Icc_self, Finset.sum_singleton, hMterm_z, mulVec_mulVec, ← transpose_mul,
      hcocycle _ _ _, (ctx.hPhi _).1, transpose_one, one_mulVec, sub_self]
  have hμ_step : ∀ r ∈ Set.Icc (k - M + 1) k,
      μ r - Hᵀ *ᵥ w r = (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ Svec (r - 1) ∧
      (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ *ᵥ (μ r - Hᵀ *ᵥ w r) = μ (r - 1) := by
    intro r hr
    have hr1 : k - M + 1 ≤ r := hr.1
    have hsplit : Finset.Icc (k - M) r = insert r (Finset.Icc (k - M) (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hr_not : r ∉ Finset.Icc (k - M) (r - 1) := by simp only [Finset.mem_Icc]; omega
    have hSr : Svec r = Mterm r *ᵥ z + Svec (r - 1) := by
      dsimp [Svec]; rw [hsplit, Finset.sum_insert hr_not, add_mulVec]
    have h1 : μ r - Hᵀ *ᵥ w r = (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ Svec (r - 1) := by
      dsimp [μ]
      rw [hSr, mulVec_add, hMterm_z, mulVec_mulVec, ← transpose_mul, hcocycle _ _ _,
        (ctx.hPhi _).1, transpose_one, one_mulVec]
      abel
    refine ⟨h1, ?_⟩
    rw [h1, mulVec_mulVec, ← transpose_mul, hcocycle _ _ _]
  -- Bound each step's Q_true contribution for r ∈ [k - M + 1, k]
  let Wprev : ℕ → Matrix (Fin d) (Fin d) ℝ := fun r =>
    matInt (fun s => Phi s ((r : ℝ) * dt) * Q_true s * (Phi s ((r : ℝ) * dt))ᵀ)
      (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt)
  have hW_step_le : ∀ r ∈ Set.Icc (k - M + 1) k,
      (μ r - Hᵀ *ᵥ w r) ⬝ᵥ (Wprev r *ᵥ (μ r - Hᵀ *ᵥ w r)) ≤ α₂ * (β₂ / β₁) * (v ⬝ᵥ v) := by
    intro r hr
    have hr1 : k - M + 1 ≤ r := hr.1; have hr2 : r ≤ k := hr.2; have hM1 : 1 ≤ M := ctx.hM
    rw [(hμ_step r hr).1]
    set u := Svec (r - 1)
    have hWr_int : ∀ i j, IntervalIntegrable
        (fun s => (Phi s ((r : ℝ) * dt) * Q_true s * (Phi s ((r : ℝ) * dt))ᵀ) i j) volume
        (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) :=
      ctx_Q_true_int ctx (r - 1) ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) le_rfl
        (by have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - 1 ≤ r)
            nlinarith [ctx.hdt])
        (by have : (r : ℝ) ≤ ((r - 1 + M : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r - 1 + M)
            nlinarith [ctx.hdt])
    have hquad_eq : ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u) ⬝ᵥ
        (Wprev r *ᵥ ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u)) =
        ∫ s in (((r - 1 : ℕ) : ℝ) * dt)..((r : ℝ) * dt),
          u ⬝ᵥ ((Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) *ᵥ u) := by
      rw [matInt_quad hWr_int]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have h1 : (Phi s ((r : ℝ) * dt))ᵀ *ᵥ ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u) =
          (Phi s ((k : ℝ) * dt))ᵀ *ᵥ u := by
        rw [mulVec_mulVec, ← transpose_mul, hcocycle]
      have h2 := quad_conj (Q_true s) (Phi s ((r : ℝ) * dt))ᵀ ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u)
      have h3 := quad_conj (Q_true s) (Phi s ((k : ℝ) * dt))ᵀ u
      simp only [transpose_transpose] at h2 h3
      rw [h2, h3, h1]
    have hfull_int : IntervalIntegrable
        (fun s => u ⬝ᵥ ((Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) *ᵥ u))
        volume (((k - M : ℕ) : ℝ) * dt) ((k : ℝ) * dt) := by
      have hfun : (fun s => u ⬝ᵥ ((Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) *ᵥ u)) =
          fun s => ∑ i : Fin d, u i * ∑ j : Fin d, (Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) i j * u j := rfl
      rw [hfun]
      exact intervalIntegrable_finset_sum Finset.univ _ _ _ fun i _ =>
        (intervalIntegrable_finset_sum Finset.univ _ _ _ fun j _ => (hC_bds.1 i j).mul_const _).const_mul _
    have hle_ctrl : ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u) ⬝ᵥ
        (Wprev r *ᵥ ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ u)) ≤ α₂ * (u ⬝ᵥ u) := by
      rw [hquad_eq]
      have hc1 : (((k - M : ℕ) : ℝ) * dt) ≤ (((r - 1 : ℕ) : ℝ) * dt) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - M ≤ r - 1)) (le_of_lt ctx.hdt)
      have hc2 : (((r - 1 : ℕ) : ℝ) * dt) ≤ ((r : ℝ) * dt) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt)
      have hc3 : ((r : ℝ) * dt) ≤ ((k : ℝ) * dt) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr.2) (le_of_lt ctx.hdt)
      calc _ ≤ ∫ s in (((k - M : ℕ) : ℝ) * dt)..((k : ℝ) * dt),
              u ⬝ᵥ ((Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) *ᵥ u) :=
            integral_mono_subinterval hc1 hc2 hc3 hfull_int fun s _ =>
              (posSemidef_iff_real.mp (posSemidef_conj' (ctx.hQ_true_psd s) _)).2 u
        _ = u ⬝ᵥ (ctrlGramian dt Phi Q_true M k *ᵥ u) := by
            rw [← matInt_quad hC_bds.1 u]; rfl
        _ ≤ α₂ * (u ⬝ᵥ u) := by
            simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hC_bds.2.2).2 u
    -- Bound u ⬝ᵥ u = (O_part *ᵥ z) ⬝ᵥ (O_part *ᵥ z) ≤ β₂ * (z ⬝ᵥ Ok *ᵥ z) ≤ (β₂ / β₁) * (v ⬝ᵥ v)
    set Opart := ∑ i ∈ Finset.Icc (k - M) (r - 1), Mterm i
    have hsub : Finset.Icc (k - M) (r - 1) ⊆ Finset.Icc (k - M) k :=
      Finset.Icc_subset_Icc_right (by omega)
    have hOpart_psd : Opart.PosSemidef := posSemidef_finset_sum _ _ fun i hi => hMterm_psd i (hsub hi)
    have hOpart_le_Ok : LoewnerLE Opart Ok := loewnerLE_finset_sum_subset hsub Mterm hMterm_psd
    have hu_sq : u ⬝ᵥ u ≤ (β₂ / β₁) * (v ⬝ᵥ v) := by
      have h1 := posSemidef_mulVec_sq_le hOpart_psd (le_of_lt ctx.hβ₂)
        (loewnerLE_trans hOpart_le_Ok hO_bds.2) z
      have h2 : z ⬝ᵥ (Opart *ᵥ z) ≤ z ⬝ᵥ (Ok *ᵥ z) := (loewnerLE_iff.mp hOpart_le_Ok).2 z
      have h3 : z ⬝ᵥ (Ok *ᵥ z) = v ⬝ᵥ (Ok⁻¹ *ᵥ v) := by
        dsimp [z]; rw [mulVec_mulVec, mul_nonsing_inv _ huOk, one_mulVec, dotProduct_comm]
      have h4 : v ⬝ᵥ (Ok⁻¹ *ᵥ v) ≤ β₁⁻¹ * (v ⬝ᵥ v) := by
        simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hOk_inv_le).2 v
      calc u ⬝ᵥ u ≤ β₂ * (z ⬝ᵥ (Opart *ᵥ z)) := h1
        _ ≤ β₂ * (z ⬝ᵥ (Ok *ᵥ z)) := mul_le_mul_of_nonneg_left h2 (le_of_lt ctx.hβ₂)
        _ = β₂ * (v ⬝ᵥ (Ok⁻¹ *ᵥ v)) := by rw [h3]
        _ ≤ β₂ * (β₁⁻¹ * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h4 (le_of_lt ctx.hβ₂)
        _ = (β₂ / β₁) * (v ⬝ᵥ v) := by rw [div_eq_mul_inv]; ring
    calc _ ≤ α₂ * (u ⬝ᵥ u) := hle_ctrl
      _ ≤ α₂ * ((β₂ / β₁) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hu_sq (le_of_lt ctx.hα₂)
      _ = α₂ * (β₂ / β₁) * (v ⬝ᵥ v) := by ring
  -- Induct from j = 0 to M to bound μ(k - M + j)ᵀ Ppost(k - M + j) μ(k - M + j)
  have hind : ∀ j : ℕ, j ≤ M →
      μ (k - M + j) ⬝ᵥ (Ps (k - M + j) (((k - M + j : ℕ) : ℝ) * dt) *ᵥ μ (k - M + j)) ≤
      2 * (∑ i ∈ Finset.Icc (k - M) (k - M + j), w i ⬝ᵥ (N_true i *ᵥ w i)) +
      2 * (j : ℝ) * (α₂ * (β₂ / β₁) * (v ⬝ᵥ v)) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero]
      set r := k - M
      have hn_mem : r - 1 ∈ Set.Icc ⌊t0 / dt⌋₊ m := ⟨by omega, by omega⟩
      have hric := ctx.hRic (r - 1) (ctx_t0_lt ctx hn_mem.1)
      have hrcast : (((r - 1 : ℕ) : ℝ) + 1) * dt = (r : ℝ) * dt := by
        have : (r - 1 : ℕ) + 1 = r := by omega
        exact_mod_cast congr_arg (fun x : ℕ => (x : ℝ) * dt) this
      have hb_mem : (r : ℝ) * dt ∈ segIcc t0 dt (r - 1) := by
        rw [← hrcast]; exact ⟨ctx_seg_le ctx hn_mem.1, le_rfl⟩
      have hprior_pd := (hseg_all (r - 1) hn_mem ((r : ℝ) * dt) hb_mem).1
      have hr1 : r - 1 + 1 = r := by omega
      have hN_pd : (N_est r).PosDef := by simpa [hr1] using ctx_N_est_pd ctx hn_mem
      have hdual := (kalman_update_props (H := H) hprior_pd hN_pd).2.2.2 (μ r) (w r)
      have heq_p : Ps r ((r : ℝ) * dt) =
          (1 - kalmanGain (Ps (r - 1) ((r : ℝ) * dt)) H (N_est r) * H) * Ps (r - 1) ((r : ℝ) * dt) := by
        have h2 := hric.2.2
        dsimp only at h2
        rw [hr1, hrcast] at h2; exact h2
      rw [heq_p]
      have hN_hi : w r ⬝ᵥ (N_est r *ᵥ w r) ≤ 2 * (w r ⬝ᵥ (N_true r *ᵥ w r)) := by
        have h2 := (ctx.hN_est (r - 1) hn_mem).2
        rw [hr1] at h2
        simpa [smul_mulVec, dotProduct_smul] using (loewnerLE_iff.mp h2).2 (w r)
      have h0 : μ r - Hᵀ *ᵥ w r = 0 := hμ_base
      rw [h0, mulVec_zero, dotProduct_zero, zero_add] at hdual
      linarith only [hdual, hN_hi]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      set r := k - M + (j + 1)
      have hr_mem : r ∈ Set.Icc (k - M + 1) k := ⟨by omega, by omega⟩
      have hn_mem : r - 1 ∈ Set.Icc ⌊t0 / dt⌋₊ m := ⟨by omega, by omega⟩
      have hric := ctx.hRic (r - 1) (ctx_t0_lt ctx hn_mem.1)
      have hr1 : r - 1 + 1 = r := by omega
      have hrcast : (((r - 1 : ℕ) : ℝ) + 1) * dt = (r : ℝ) * dt := by
        exact_mod_cast congr_arg (fun x : ℕ => (x : ℝ) * dt) hr1
      have hb_mem : (r : ℝ) * dt ∈ segIcc t0 dt (r - 1) := by
        rw [← hrcast]; exact ⟨ctx_seg_le ctx hn_mem.1, le_rfl⟩
      have hseg := hseg_all (r - 1) hn_mem ((r : ℝ) * dt) hb_mem
      have hN_pd : (N_est r).PosDef := by simpa [hr1] using ctx_N_est_pd ctx hn_mem
      have hdual := (kalman_update_props (H := H) hseg.1 hN_pd).2.2.2 (μ r) (w r)
      have heq_p : Ps r ((r : ℝ) * dt) =
          (1 - kalmanGain (Ps (r - 1) ((r : ℝ) * dt)) H (N_est r) * H) * Ps (r - 1) ((r : ℝ) * dt) := by
        have h2 := hric.2.2
        dsimp only at h2
        rw [hr1, hrcast] at h2; exact h2
      have hmax_r1 : max t0 (((r - 1 : ℕ) : ℝ) * dt) = ((r - 1 : ℕ) : ℝ) * dt :=
        ctx_max_eq_of_gt ctx (by omega)
      have hprop_hi := (loewnerLE_iff.mp hseg.2.2).2 (μ r - Hᵀ *ᵥ w r)
      rw [hmax_r1] at hprop_hi
      have hquad_Phi : (μ r - Hᵀ *ᵥ w r) ⬝ᵥ
          ((Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) * Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt) *
            (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ) *ᵥ (μ r - Hᵀ *ᵥ w r)) =
          μ (r - 1) ⬝ᵥ (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt) *ᵥ μ (r - 1)) := by
        have h1 := quad_conj (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))
          (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ (μ r - Hᵀ *ᵥ w r)
        simp only [transpose_transpose] at h1
        rw [h1, (hμ_step r hr_mem).2]
      have hN_hi : w r ⬝ᵥ (N_est r *ᵥ w r) ≤ 2 * (w r ⬝ᵥ (N_true r *ᵥ w r)) := by
        have h2 := (ctx.hN_est (r - 1) hn_mem).2
        rw [hr1] at h2
        simpa [smul_mulVec, dotProduct_smul] using (loewnerLE_iff.mp h2).2 (w r)
      have hW_le := hW_step_le r hr_mem
      have hsum_split : ∑ i ∈ Finset.Icc (k - M) r, w i ⬝ᵥ (N_true i *ᵥ w i) =
          w r ⬝ᵥ (N_true r *ᵥ w r) + ∑ i ∈ Finset.Icc (k - M) (k - M + j), w i ⬝ᵥ (N_true i *ᵥ w i) := by
        have hs : Finset.Icc (k - M) r = insert r (Finset.Icc (k - M) (k - M + j)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hr1_eq : r - 1 = k - M + j := by omega
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_Phi] at hprop_hi
      rw [← hr1_eq] at hprev hsum_split
      change μ r ⬝ᵥ (Ps r ((r : ℝ) * dt) *ᵥ μ r) ≤ _
      rw [heq_p, hsum_split]
      have hcast_j : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast_j]
      have hW_eq : (μ r - Hᵀ *ᵥ w r) ⬝ᵥ
          (matInt (fun s => Phi s ((r : ℝ) * dt) * Q_true s * (Phi s ((r : ℝ) * dt))ᵀ)
            (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) *ᵥ (μ r - Hᵀ *ᵥ w r)) ≤
          α₂ * (β₂ / β₁) * (v ⬝ᵥ v) := hW_le
      linarith only [hdual, hprop_hi, hprev, hN_hi, hW_eq]
  have hfinal := hind M le_rfl
  have hk_eq : k - M + M = k := by omega
  rw [hk_eq, hμk] at hfinal
  -- Sum of w_iᵀ N_true i w_i = zᵀ Ok z = vᵀ Ok⁻¹ v ≤ β₁⁻¹ (v ⬝ᵥ v)
  have hsum_w : (∑ i ∈ Finset.Icc (k - M) k, w i ⬝ᵥ (N_true i *ᵥ w i)) ≤ β₁⁻¹ * (v ⬝ᵥ v) := by
    have hterm : ∀ i ∈ Finset.Icc (k - M) k, w i ⬝ᵥ (N_true i *ᵥ w i) = z ⬝ᵥ (Mterm i *ᵥ z) := by
      intro i hi
      have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
      have huNi := posDef_isUnit_det (ctx_N_true_pd ctx hi1)
      have h1 : N_true i *ᵥ w i = H *ᵥ (Phi ((k : ℝ) * dt) ((i : ℝ) * dt) *ᵥ z) := by
        dsimp [w]; rw [mulVec_mulVec, mul_nonsing_inv _ huNi, one_mulVec]
      rw [h1]
      have h2 : z ⬝ᵥ (Mterm i *ᵥ z) = (H *ᵥ (Phi ((k : ℝ) * dt) ((i : ℝ) * dt) *ᵥ z)) ⬝ᵥ w i := by
        rw [hMterm_z, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
      rw [h2, dotProduct_comm]
    rw [Finset.sum_congr rfl hterm, ← quad_finset_sum, ← hOk_eq]
    have h3 : z ⬝ᵥ (Ok *ᵥ z) = v ⬝ᵥ (Ok⁻¹ *ᵥ v) := by
      dsimp [z]; rw [mulVec_mulVec, mul_nonsing_inv _ huOk, one_mulVec, dotProduct_comm]
    rw [h3]
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hOk_inv_le).2 v
  have hcalc : (2 / β₁ + 2 * (M : ℝ) * α₂ * β₂ / β₁) * (v ⬝ᵥ v) =
      2 * (β₁⁻¹ * (v ⬝ᵥ v)) + 2 * (M : ℝ) * (α₂ * (β₂ / β₁) * (v ⬝ᵥ v)) := by
    field_simp
  linarith

/-! ### Steady-State Lower Bound (`k ≥ n0 + M + 1`) via Dual-Variational Inequality -/

lemma ctx_steady_lower {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps}
    (ctx : RiccatiCtx (d := d) (ι := ι) A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps)
    {k : ℕ} (hk_lo : ⌊t0 / dt⌋₊ + M + 1 ≤ k) (hk_hi : k ≤ m + 1) :
    LoewnerLE (((2 / α₁ + 2 * (M : ℝ) * α₂ * β₂ / α₁)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (Ps k (max t0 ((k : ℝ) * dt))) := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props ctx.hPhi
  have ⟨hpost_pd, hseg_all⟩ := ctx_posDef_and_seg ctx
  have hk_M1 : M + 1 ≤ k := by omega
  have hO_bds := ctx.hDP.2.2.2.2 k hk_M1
  have hC_bds := ctx.hDP.2.2.2.1 k (by omega)
  set Ck := ctrlGramian dt Phi Q_true M k
  have hCk_pd : Ck.PosDef := posDef_of_loewnerLE_smul_one ctx.hα₁ hC_bds.2.1
  have huCk := posDef_isUnit_det hCk_pd
  have hCk_inv_le : LoewnerLE Ck⁻¹ (α₁⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    loewnerLE_inv_smul_one ctx.hα₁ hCk_pd hC_bds.2.1
  have hmax_k : max t0 ((k : ℝ) * dt) = (k : ℝ) * dt := ctx_max_eq_of_gt ctx (by omega)
  have hPpost_pd : ∀ r ∈ Set.Icc (k - M) k, (Ps r ((r : ℝ) * dt)).PosDef := fun r hr => by
    have hr1 : k - M ≤ r := hr.1; have hr2 : r ≤ k := hr.2
    have := hpost_pd r ⟨by omega, by omega⟩
    rwa [ctx_max_eq_of_gt ctx (by omega)] at this
  rw [hmax_k]
  -- Suffices to prove (Ppost k)⁻¹ ⪯ (2 / α₁ + 2 M α₂ β₂ / α₁) • 1
  suffices hinv_bound : LoewnerLE (Ps k ((k : ℝ) * dt))⁻¹
      ((2 / α₁ + 2 * (M : ℝ) * α₂ * β₂ / α₁) • (1 : Matrix (Fin d) (Fin d) ℝ)) by
    have hpos_C : 0 < 2 / α₁ + 2 * (M : ℝ) * α₂ * β₂ / α₁ := by
      have h1 : 0 < 2 / α₁ := div_pos two_pos ctx.hα₁
      have h2 : 0 ≤ 2 * (M : ℝ) * α₂ * β₂ / α₁ := by positivity [ctx.hα₁, ctx.hα₂, ctx.hβ₂]
      linarith
    have hback := loewnerLE_inv_smul_one_rev hpos_C (posDef_inv (hPpost_pd k ⟨by omega, le_rfl⟩)) hinv_bound
    rwa [nonsing_inv_nonsing_inv _ (posDef_isUnit_det (hPpost_pd k ⟨by omega, le_rfl⟩))] at hback
  rw [loewnerLE_iff]
  refine ⟨by simp [transpose_sub, (posDef_iff_real.mp (posDef_inv (hPpost_pd k ⟨by omega, le_rfl⟩))).1], fun v => ?_⟩
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  -- Define sub-Gramians G r = ∫_{(r-1)*dt}^{r*dt} Phi s (k*dt) Q_true s (Phi s (k*dt))ᵀ ds
  let G : ℕ → Matrix (Fin d) (Fin d) ℝ := fun r =>
    matInt (fun s => Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ)
      (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt)
  let Wprev : ℕ → Matrix (Fin d) (Fin d) ℝ := fun r =>
    matInt (fun s => Phi s ((r : ℝ) * dt) * Q_true s * (Phi s ((r : ℝ) * dt))ᵀ)
      (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt)
  have hG_int : ∀ r ∈ Finset.Icc (k - M + 1) k, ∀ i j,
      IntervalIntegrable (fun s => (Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ) i j) volume
        (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) := fun r hr i j => by
    rw [Finset.mem_Icc] at hr
    have hc1 : (((k - M : ℕ) : ℝ) * dt) ≤ (((r - 1 : ℕ) : ℝ) * dt) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - M ≤ r - 1)) (le_of_lt ctx.hdt)
    have hc2 : (((r - 1 : ℕ) : ℝ) * dt) ≤ ((r : ℝ) * dt) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt)
    have hc3 : ((r : ℝ) * dt) ≤ ((k : ℝ) * dt) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr.2) (le_of_lt ctx.hdt)
    refine (hC_bds.1 i j).mono_set ?_
    rw [Set.uIcc_of_le hc2, Set.uIcc_of_le (le_trans hc1 (le_trans hc2 hc3))]
    exact Set.Icc_subset_Icc hc1 hc3
  have hG_psd : ∀ r ∈ Finset.Icc (k - M + 1) k, (G r).PosSemidef := fun r hr => by
    have hc2 : (((r - 1 : ℕ) : ℝ) * dt) ≤ ((r : ℝ) * dt) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt)
    exact matInt_posSemidef hc2 (hG_int r hr) fun s _ => posSemidef_conj' (ctx.hQ_true_psd s) _
  have hsum_G : ∀ j : ℕ, j ≤ M →
      ∑ r ∈ Finset.Icc (k - M + 1) (k - M + j), G r =
      matInt (fun s => Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ)
        (((k - M : ℕ) : ℝ) * dt) (((k - M + j : ℕ) : ℝ) * dt) := by
    intro j; induction j with
    | zero =>
      intro _
      have hemp : Finset.Icc (k - M + 1) (k - M + 0) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      ext i l; simp [matInt]
    | succ j ih =>
      intro hj
      have hsplit : Finset.Icc (k - M + 1) (k - M + (j + 1)) =
          insert (k - M + (j + 1)) (Finset.Icc (k - M + 1) (k - M + j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
      ext i l
      simp only [Matrix.add_apply, G, matInt, Matrix.of_apply]
      have hsub1 : Set.uIcc (((k - M : ℕ) : ℝ) * dt) (((k - M + j : ℕ) : ℝ) * dt) ⊆
          Set.uIcc (((k - M : ℕ) : ℝ) * dt) ((k : ℝ) * dt) := by
        rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - M ≤ k - M + j)) (le_of_lt ctx.hdt)),
          Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - M ≤ k)) (le_of_lt ctx.hdt))]
        exact Set.Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - M + j ≤ k)) (le_of_lt ctx.hdt))
      have hint1 := (hC_bds.1 i l).mono_set hsub1
      have hint2 := hG_int (k - M + (j + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i l
      have hpred : k - M + (j + 1) - 1 = k - M + j := by omega
      rw [hpred] at hint2 ⊢
      rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hCk_eq : ∑ r ∈ Finset.Icc (k - M + 1) k, G r = Ck := by
    have h1 := hsum_G M le_rfl
    have hk_eq : k - M + M = k := by omega
    rw [hk_eq] at h1; rw [h1]; rfl
  -- Define z, Cpart, x_r, y_r
  set z := Ck⁻¹ *ᵥ v
  let Cpart : ℕ → Matrix (Fin d) (Fin d) ℝ := fun r => ∑ j ∈ Finset.Icc (k - M + 1) r, G j
  let x : ℕ → Fin d → ℝ := fun r => Phi ((k : ℝ) * dt) ((r : ℝ) * dt) *ᵥ (Cpart r *ᵥ z)
  let y : ℕ → Fin d → ℝ := fun r => (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ z
  have hxk : x k = v := by
    dsimp [x, Cpart]; rw [hCk_eq, (ctx.hPhi _).1, one_mulVec, mulVec_mulVec, mul_nonsing_inv _ huCk, one_mulVec]
  have hx0 : x (k - M) = 0 := by
    have hemp : Finset.Icc (k - M + 1) (k - M) = ∅ := by
      ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [x, Cpart, hemp]
  -- Relate G r = Phi (r*dt) (k*dt) * Wprev r * (Phi (r*dt) (k*dt))ᵀ
  have hG_eq_W : ∀ r ∈ Finset.Icc (k - M + 1) k,
      G r = Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * Wprev r * (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hM1 : 1 ≤ M := ctx.hM
    have hWr_int := ctx_Q_true_int ctx (r - 1) ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r - 1 + M)) (le_of_lt ctx.hdt))
    rw [matInt_conj' hWr_int]
    ext i j; simp only [G, matInt, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * Phi s ((r : ℝ) * dt) = Phi s ((k : ℝ) * dt) := hcocycle _ _ _
    have hmat : Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ =
        Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * (Phi s ((r : ℝ) * dt) * Q_true s * (Phi s ((r : ℝ) * dt))ᵀ) *
        (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ := by
      calc Phi s ((k : ℝ) * dt) * Q_true s * (Phi s ((k : ℝ) * dt))ᵀ
          = (Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * Phi s ((r : ℝ) * dt)) * Q_true s *
            (Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * Phi s ((r : ℝ) * dt))ᵀ := by rw [h1]
        _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]
    rw [hmat]
  -- Bound (H x_r)ᵀ N_true(r)⁻¹ (H x_r) ≤ β₂ * (α₂ / α₁) * (v ⬝ᵥ v)
  have hObs_step : ∀ r ∈ Finset.Icc (k - M + 1) k,
      (H *ᵥ x r) ⬝ᵥ ((N_true r)⁻¹ *ᵥ (H *ᵥ x r)) ≤ β₂ * (α₂ / α₁) * (v ⬝ᵥ v) := by
    intro r hr
    set u := Cpart r *ᵥ z
    have hsub : Finset.Icc (k - M + 1) r ⊆ Finset.Icc (k - M + 1) k :=
      Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hr).2
    have hCpart_psd : (Cpart r).PosSemidef := posSemidef_finset_sum _ _ fun j hj => hG_psd j (hsub hj)
    have hCpart_le_Ck : LoewnerLE (Cpart r) Ck := by
      rw [← hCk_eq]; exact loewnerLE_finset_sum_subset hsub G hG_psd
    have hr_in_O : r ∈ Finset.Icc (k - M) k := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    have hterm_le_Ok : (H *ᵥ x r) ⬝ᵥ ((N_true r)⁻¹ *ᵥ (H *ᵥ x r)) ≤ u ⬝ᵥ (obsGramian dt Phi H N_true M k *ᵥ u) := by
      have hterm_eq : (H *ᵥ x r) ⬝ᵥ ((N_true r)⁻¹ *ᵥ (H *ᵥ x r)) =
          u ⬝ᵥ (((Phi ((k : ℝ) * dt) ((r : ℝ) * dt))ᵀ * Hᵀ * (N_true r)⁻¹ * H *
            Phi ((k : ℝ) * dt) ((r : ℝ) * dt)) *ᵥ u) := by
        have h1 : (Phi ((k : ℝ) * dt) ((r : ℝ) * dt))ᵀ * Hᵀ * (N_true r)⁻¹ * H *
            Phi ((k : ℝ) * dt) ((r : ℝ) * dt) =
            (H * Phi ((k : ℝ) * dt) ((r : ℝ) * dt))ᵀ * (N_true r)⁻¹ *
            (H * Phi ((k : ℝ) * dt) ((r : ℝ) * dt)) := by
          simp only [transpose_mul, Matrix.mul_assoc]
        rw [h1, quad_conj, mulVec_mulVec]
      rw [hterm_eq]
      dsimp [obsGramian]
      rw [quad_finset_sum]
      refine Finset.single_le_sum (f := fun i : ℕ => u ⬝ᵥ (((Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ * Hᵀ *
        (N_true i)⁻¹ * H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt)) *ᵥ u)) (fun i hi => ?_) hr_in_O
      have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
      have h1 : (Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ * Hᵀ * (N_true i)⁻¹ * H *
          Phi ((k : ℝ) * dt) ((i : ℝ) * dt) =
          (H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt))ᵀ * (N_true i)⁻¹ *
          (H * Phi ((k : ℝ) * dt) ((i : ℝ) * dt)) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h1, quad_conj]
      exact (posSemidef_iff_real.mp (posDef_posSemidef (posDef_inv (ctx_N_true_pd ctx hi1)))).2 _
    have hOk_le : u ⬝ᵥ (obsGramian dt Phi H N_true M k *ᵥ u) ≤ β₂ * (u ⬝ᵥ u) := by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hO_bds.2).2 u
    have hu_sq : u ⬝ᵥ u ≤ (α₂ / α₁) * (v ⬝ᵥ v) := by
      have h1 := posSemidef_mulVec_sq_le hCpart_psd (le_of_lt ctx.hα₂)
        (loewnerLE_trans hCpart_le_Ck hC_bds.2.2) z
      have h2 : z ⬝ᵥ (Cpart r *ᵥ z) ≤ z ⬝ᵥ (Ck *ᵥ z) := (loewnerLE_iff.mp hCpart_le_Ck).2 z
      have h3 : z ⬝ᵥ (Ck *ᵥ z) = v ⬝ᵥ (Ck⁻¹ *ᵥ v) := by
        dsimp [z]; rw [mulVec_mulVec, mul_nonsing_inv _ huCk, one_mulVec, dotProduct_comm]
      have h4 : v ⬝ᵥ (Ck⁻¹ *ᵥ v) ≤ α₁⁻¹ * (v ⬝ᵥ v) := by
        simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hCk_inv_le).2 v
      calc u ⬝ᵥ u ≤ α₂ * (z ⬝ᵥ (Cpart r *ᵥ z)) := h1
        _ ≤ α₂ * (z ⬝ᵥ (Ck *ᵥ z)) := mul_le_mul_of_nonneg_left h2 (le_of_lt ctx.hα₂)
        _ = α₂ * (v ⬝ᵥ (Ck⁻¹ *ᵥ v)) := by rw [h3]
        _ ≤ α₂ * (α₁⁻¹ * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h4 (le_of_lt ctx.hα₂)
        _ = (α₂ / α₁) * (v ⬝ᵥ v) := by rw [div_eq_mul_inv]; ring
    calc (H *ᵥ x r) ⬝ᵥ ((N_true r)⁻¹ *ᵥ (H *ᵥ x r))
        ≤ β₂ * (u ⬝ᵥ u) := le_trans hterm_le_Ok hOk_le
      _ ≤ β₂ * ((α₂ / α₁) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hu_sq (le_of_lt ctx.hβ₂)
      _ = β₂ * (α₂ / α₁) * (v ⬝ᵥ v) := by ring
  -- Induct from j = 0 to M to bound x(k - M + j)ᵀ Ppost(k - M + j)⁻¹ x(k - M + j)
  have hind : ∀ j : ℕ, j ≤ M →
      x (k - M + j) ⬝ᵥ ((Ps (k - M + j) (((k - M + j : ℕ) : ℝ) * dt))⁻¹ *ᵥ x (k - M + j)) ≤
      2 * (∑ r ∈ Finset.Icc (k - M + 1) (k - M + j), z ⬝ᵥ (G r *ᵥ z)) +
      2 * (j : ℝ) * (β₂ * (α₂ / α₁) * (v ⬝ᵥ v)) := by
    intro j; induction j with
    | zero =>
      intro _
      have hemp : Finset.Icc (k - M + 1) (k - M + 0) = ∅ := by
        ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [hx0, hemp]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      set r := k - M + (j + 1)
      have hr_mem : r ∈ Finset.Icc (k - M + 1) k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hn_mem : r - 1 ∈ Set.Icc ⌊t0 / dt⌋₊ m := ⟨by omega, by omega⟩
      have hric := ctx.hRic (r - 1) (ctx_t0_lt ctx hn_mem.1)
      have hrcast : (((r - 1 : ℕ) : ℝ) + 1) * dt = (r : ℝ) * dt := by
        have : (r - 1 : ℕ) + 1 = r := by omega
        exact_mod_cast congr_arg (fun t : ℕ => (t : ℝ) * dt) this
      have hb_mem : (r : ℝ) * dt ∈ segIcc t0 dt (r - 1) := by
        rw [← hrcast]; exact ⟨ctx_seg_le ctx hn_mem.1, le_rfl⟩
      have hseg := hseg_all (r - 1) hn_mem ((r : ℝ) * dt) hb_mem
      have hr1 : r - 1 + 1 = r := by omega
      have hN_pd : (N_est r).PosDef := by simpa [hr1] using ctx_N_est_pd ctx hn_mem
      have hupd := kalman_update_props (H := H) hseg.1 hN_pd
      have heq_p : Ps r ((r : ℝ) * dt) =
          (1 - kalmanGain (Ps (r - 1) ((r : ℝ) * dt)) H (N_est r) * H) * Ps (r - 1) ((r : ℝ) * dt) := by
        have h2 := hric.2.2; dsimp only at h2; rw [hr1, hrcast] at h2; exact h2
      have hmax_r1 : max t0 (((r - 1 : ℕ) : ℝ) * dt) = ((r - 1 : ℕ) : ℝ) * dt :=
        ctx_max_eq_of_gt ctx (by omega)
      -- Split (Ppost r)⁻¹ = (Pprior r)⁻¹ + Hᵀ (N_est r)⁻¹ H
      have hpost_inv : x r ⬝ᵥ ((Ps r ((r : ℝ) * dt))⁻¹ *ᵥ x r) =
          x r ⬝ᵥ ((Ps (r - 1) ((r : ℝ) * dt))⁻¹ *ᵥ x r) +
          (H *ᵥ x r) ⬝ᵥ ((N_est r)⁻¹ *ᵥ (H *ᵥ x r)) := by
        rw [heq_p, hupd.2.1, add_mulVec, dotProduct_add, quad_conj]
      -- Bound measurement term via N_est r ⪰ (1/2) N_true r ⇒ (N_est r)⁻¹ ⪯ 2 (N_true r)⁻¹
      have hNinv_le : (H *ᵥ x r) ⬝ᵥ ((N_est r)⁻¹ *ᵥ (H *ᵥ x r)) ≤
          2 * ((H *ᵥ x r) ⬝ᵥ ((N_true r)⁻¹ *ᵥ (H *ᵥ x r))) := by
        have hN_lo := (ctx.hN_est (r - 1) hn_mem).1
        have hr1 : r - 1 + 1 = r := by omega
        rw [hr1] at hN_lo
        have hNt_pd := ctx_N_true_pd ctx (by omega : 1 ≤ r)
        have hhalf_pd : ((2 : ℝ)⁻¹ • N_true r).PosDef := by
          rw [posDef_iff_real] at hNt_pd ⊢
          exact ⟨by rw [transpose_smul, hNt_pd.1], fun u hu => by
            simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos (by norm_num) (hNt_pd.2 u hu)⟩
        have hinv_a := loewnerLE_inv_anti hhalf_pd hN_pd hN_lo
        have hhalf_inv : ((2 : ℝ)⁻¹ • N_true r)⁻¹ = (2 : ℝ) • (N_true r)⁻¹ := by
          apply Matrix.inv_eq_right_inv
          rw [smul_mul_smul_comm, inv_mul_cancel₀ two_ne_zero, one_smul,
            mul_nonsing_inv _ (posDef_isUnit_det hNt_pd)]
        rw [hhalf_inv] at hinv_a
        simpa [smul_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hinv_a).2 (H *ᵥ x r)
      -- Bound prior term via inv_add_variational with A = Φ P_{r-1} Φᵀ, B = (1/2) Wprev r, ỹ = 2 y_r
      set A_mat := Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) * Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt) *
        (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ
      set B_mat := (2 : ℝ)⁻¹ • Wprev r
      have hPprev_pd := hPpost_pd (r - 1) ⟨by omega, by omega⟩
      have hA_pd : A_mat.PosDef := by
        rw [posDef_iff_real]
        refine ⟨by simp [A_mat, transpose_mul, (posDef_iff_real.mp hPprev_pd).1, Matrix.mul_assoc], fun u hu => ?_⟩
        have hne : (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ *ᵥ u ≠ 0 := by
          intro h0; apply hu
          have hT : (Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ *
              (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ = 1 := by
            rw [← transpose_mul, hcocycle, (ctx.hPhi _).1, transpose_one]
          calc u = ((Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ *
                (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ) *ᵥ u := by rw [hT, one_mulVec]
            _ = _ := by rw [← mulVec_mulVec, h0, mulVec_zero]
        have hq := (posDef_iff_real.mp hPprev_pd).2 _ hne
        have hqc := quad_conj (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))
          (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ u
        rw [transpose_transpose] at hqc
        simpa [A_mat, hqc] using hq
      have hWr_int := ctx_Q_true_int ctx (r - 1) ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) le_rfl
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r - 1 + M)) (le_of_lt ctx.hdt))
      have hW_psd : (Wprev r).PosSemidef := matInt_posSemidef
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - 1 ≤ r)) (le_of_lt ctx.hdt))
        hWr_int fun s _ => posSemidef_conj' (ctx.hQ_true_psd s) _
      have hB_psd : B_mat.PosSemidef := by
        rw [posSemidef_iff_real] at hW_psd ⊢
        exact ⟨by dsimp [B_mat]; rw [hW_psd.1], fun u => by
          dsimp [B_mat]; simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (by norm_num) (hW_psd.2 u)⟩
      have hAB_le : LoewnerLE (A_mat + B_mat) (Ps (r - 1) ((r : ℝ) * dt)) := by
        have h := hseg.2.1; rw [hmax_r1] at h; exact h
      have hprior_inv_le : x r ⬝ᵥ ((Ps (r - 1) ((r : ℝ) * dt))⁻¹ *ᵥ x r) ≤
          (x r - B_mat *ᵥ ((2 : ℝ) • y r)) ⬝ᵥ (A_mat⁻¹ *ᵥ (x r - B_mat *ᵥ ((2 : ℝ) • y r))) +
          ((2 : ℝ) • y r) ⬝ᵥ (B_mat *ᵥ ((2 : ℝ) • y r)) := by
        have h1 := (loewnerLE_iff.mp (loewnerLE_inv_anti (posDef_add_posSemidef hA_pd hB_psd) hseg.1 hAB_le)).2 (x r)
        exact le_trans h1 (inv_add_variational hA_pd hB_psd (x r) ((2 : ℝ) • y r))
      -- Compute x r - B_mat *ᵥ (2 • y r) = Phi ((r-1)*dt) (r*dt) *ᵥ x (r-1)
      have hBy : B_mat *ᵥ ((2 : ℝ) • y r) = Phi ((k : ℝ) * dt) ((r : ℝ) * dt) *ᵥ (G r *ᵥ z) := by
        have h1 : B_mat *ᵥ ((2 : ℝ) • y r) = Wprev r *ᵥ y r := by
          dsimp [B_mat]; rw [smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [h1, hG_eq_W r hr_mem]
        dsimp [y]
        have h2 : Phi ((k : ℝ) * dt) ((r : ℝ) * dt) * Phi ((r : ℝ) * dt) ((k : ℝ) * dt) = 1 := by
          rw [hcocycle, (ctx.hPhi _).1]
        calc Wprev r *ᵥ ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ *ᵥ z)
            = (1 * Wprev r * (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ) *ᵥ z := by
              rw [Matrix.one_mul, mulVec_mulVec]
          _ = ((Phi ((k : ℝ) * dt) ((r : ℝ) * dt) * Phi ((r : ℝ) * dt) ((k : ℝ) * dt)) * Wprev r *
              (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ) *ᵥ z := by rw [h2]
          _ = Phi ((k : ℝ) * dt) ((r : ℝ) * dt) *ᵥ
              ((Phi ((r : ℝ) * dt) ((k : ℝ) * dt) * Wprev r * (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ) *ᵥ z) := by
              simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      have hdiff_x : x r - B_mat *ᵥ ((2 : ℝ) • y r) =
          Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) *ᵥ x (r - 1) := by
        rw [hBy]
        have hsplit : Finset.Icc (k - M + 1) r = insert r (Finset.Icc (k - M + 1) (r - 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hCr : Cpart r *ᵥ z = G r *ᵥ z + Cpart (r - 1) *ᵥ z := by
          dsimp [Cpart]; rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_mulVec]
        dsimp [x]
        rw [hCr, mulVec_add, add_sub_cancel_left]
        rw [← hcocycle ((k : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt)]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      have hA_inv : A_mat⁻¹ = (Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ *
          (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))⁻¹ * Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) := by
        apply Matrix.inv_eq_right_inv
        have h1 : Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) * Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) = 1 := by
          rw [hcocycle, (ctx.hPhi _).1]
        have h2 : (Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ * (Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ = 1 := by
          rw [← transpose_mul, hcocycle, (ctx.hPhi _).1, transpose_one]
        calc A_mat * ((Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ *
              (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))⁻¹ * Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))
            = Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) * Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt) *
              ((Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt))ᵀ * (Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt))ᵀ) *
              (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))⁻¹ * Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) := by
                simp only [A_mat, Matrix.mul_assoc]
          _ = Phi (((r - 1 : ℕ) : ℝ) * dt) ((r : ℝ) * dt) *
              (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt) * (Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))⁻¹) *
              Phi ((r : ℝ) * dt) (((r - 1 : ℕ) : ℝ) * dt) := by
                rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [mul_nonsing_inv _ (posDef_isUnit_det hPprev_pd), Matrix.mul_one, h1]
      have htermA : (x r - B_mat *ᵥ ((2 : ℝ) • y r)) ⬝ᵥ (A_mat⁻¹ *ᵥ (x r - B_mat *ᵥ ((2 : ℝ) • y r))) =
          x (r - 1) ⬝ᵥ ((Ps (r - 1) (((r - 1 : ℕ) : ℝ) * dt))⁻¹ *ᵥ x (r - 1)) := by
        rw [hdiff_x, hA_inv, quad_conj, mulVec_mulVec, hcocycle, (ctx.hPhi _).1, one_mulVec]
      have htermB : ((2 : ℝ) • y r) ⬝ᵥ (B_mat *ᵥ ((2 : ℝ) • y r)) = 2 * (z ⬝ᵥ (G r *ᵥ z)) := by
        rw [hG_eq_W r hr_mem]
        have h1 : B_mat *ᵥ ((2 : ℝ) • y r) = Wprev r *ᵥ y r := by
          dsimp [B_mat]; rw [smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [h1, smul_dotProduct, smul_eq_mul]
        congr 1
        simpa [y, transpose_transpose] using (quad_conj (Wprev r) (Phi ((r : ℝ) * dt) ((k : ℝ) * dt))ᵀ z).symm
      rw [htermA, htermB] at hprior_inv_le
      have hr1_eq : r - 1 = k - M + j := by omega
      have hsum_split : ∑ i ∈ Finset.Icc (k - M + 1) r, z ⬝ᵥ (G i *ᵥ z) =
          z ⬝ᵥ (G r *ᵥ z) + ∑ i ∈ Finset.Icc (k - M + 1) (k - M + j), z ⬝ᵥ (G i *ᵥ z) := by
        have hs : Finset.Icc (k - M + 1) r = insert r (Finset.Icc (k - M + 1) (k - M + j)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [← hr1_eq] at hprev hsum_split
      have hobs := hObs_step r hr_mem
      change x r ⬝ᵥ ((Ps r ((r : ℝ) * dt))⁻¹ *ᵥ x r) ≤ _
      rw [hpost_inv, hsum_split]
      have hcast_j : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast_j]
      linarith only [hprior_inv_le, hprev, hNinv_le, hobs]
  have hfinal := hind M le_rfl
  have hk_eq : k - M + M = k := by omega
  rw [hk_eq, hxk] at hfinal
  have hsum_G_quad : (∑ r ∈ Finset.Icc (k - M + 1) k, z ⬝ᵥ (G r *ᵥ z)) ≤ α₁⁻¹ * (v ⬝ᵥ v) := by
    rw [← quad_finset_sum, hCk_eq]
    have h3 : z ⬝ᵥ (Ck *ᵥ z) = v ⬝ᵥ (Ck⁻¹ *ᵥ v) := by
      dsimp [z]; rw [mulVec_mulVec, mul_nonsing_inv _ huCk, one_mulVec, dotProduct_comm]
    rw [h3]
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hCk_inv_le).2 v
  have hcalc : (2 / α₁ + 2 * (M : ℝ) * α₂ * β₂ / α₁) * (v ⬝ᵥ v) =
      2 * (α₁⁻¹ * (v ⬝ᵥ v)) + 2 * (M : ℝ) * (β₂ * (α₂ / α₁) * (v ⬝ᵥ v)) := by
    field_simp
  linarith

end RiccatiBoundsProof

open InvariantEKF RiccatiBoundsProof

theorem solution {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hPhi : IsTransitionMatrix A Phi) (H : Matrix ι (Fin d) ℝ)
    (Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ) (N_true : ℕ → Matrix ι ι ℝ)
    (hQ_true_psd : ∀ s, (Q_true s).PosSemidef)
    (dt : ℝ) (hdt : 0 < dt)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi Q_true H N_true α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (P0 : Matrix (Fin d) (Fin d) ℝ) (hP0 : P0.PosDef) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ 0 < γmax ∧
      ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (m : ℕ), ⌊t0 / dt⌋₊ ≤ m →
        ∀ (Q_est : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) (N_est : ℕ → Matrix ι ι ℝ)
          (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ),
          IsRiccatiRun A H Q_est (fun n => N_est (n + 1)) dt t0 P0 Ps →
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
            (Q_est n t).PosSemidef ∧
            LoewnerLE ((2 : ℝ)⁻¹ • Q_true t) (Q_est n t) ∧
            LoewnerLE (Q_est n t) ((2 : ℝ) • Q_true t)) →
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m,
            LoewnerLE ((2 : ℝ)⁻¹ • N_true (n + 1)) (N_est (n + 1)) ∧
            LoewnerLE (N_est (n + 1)) ((2 : ℝ) • N_true (n + 1))) →
          (∀ k ∈ Set.Icc ⌊t0 / dt⌋₊ (m + 1),
            (Ps k (max t0 ((k : ℝ) * dt))).PosDef ∧
            LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps k (max t0 ((k : ℝ) * dt))) ∧
            LoewnerLE (Ps k (max t0 ((k : ℝ) * dt))) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
          (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ m, ∀ t ∈ segIcc t0 dt n,
            (Ps n t).PosDef ∧
            LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n t) ∧
            LoewnerLE (Ps n t) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t0 _ m _ Q_est N_est Ps _ _ _ => ⟨?_, ?_⟩⟩
    · intro k _
      refine ⟨by rw [posDef_iff_real]; exact ⟨by ext i; exact Fin.elim0 i, fun x hx => False.elim (hx (funext fun i => Fin.elim0 i))⟩,
        by rw [loewnerLE_iff]; exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp⟩,
        by rw [loewnerLE_iff]; exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp⟩⟩
    · intro n _ t _
      refine ⟨by rw [posDef_iff_real]; exact ⟨by ext i; exact Fin.elim0 i, fun x hx => False.elim (hx (funext fun i => Fin.elim0 i))⟩,
        by rw [loewnerLE_iff]; exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp⟩,
        by rw [loewnerLE_iff]; exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp⟩⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hc : 1 ≤ c := boundedTransition_one_le_c hd_pos hdt hPhi hbdd
    set lmax0 := max 1 (frob P0)
    set lmin0 := (max 1 (frob P0⁻¹))⁻¹
    have hlmax0 : 0 < lmax0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlmin0 : 0 < lmin0 := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    set γ_hi_ss := 2 / β₁ + 2 * (M : ℝ) * α₂ * β₂ / β₁
    set γ_lo_ss := (2 / α₁ + 2 * (M : ℝ) * α₂ * β₂ / α₁)⁻¹
    set γmin_post := min ((stepMin c ((frob H) ^ 2) δ₃)^[M] lmin0) γ_lo_ss
    set γmax_post := max ((stepMax c α₂ M)^[M] lmax0) γ_hi_ss
    have hγmin_post : 0 < γmin_post := lt_min
      (stepMin_iter_pos hc (sq_nonneg (frob H)) hδ₃ hlmin0 M)
      (inv_pos.mpr (by
        have h1 : 0 < 2 / α₁ := div_pos two_pos hα₁
        have h2 : 0 ≤ 2 * (M : ℝ) * α₂ * β₂ / α₁ := by positivity
        linarith))
    have hγmax_post : 0 < γmax_post := lt_of_lt_of_le (stepMax_iter_pos hc hα₂ hlmax0 M) (le_max_left _ _)
    set γmin := γmin_post / c
    set γmax := γmax_post * c + 2 * α₂ * c ^ M
    have hγmin_pos : 0 < γmin := div_pos hγmin_post (by linarith)
    have hγmax_pos : 0 < γmax := by
      have : 0 < 2 * α₂ * c ^ M := mul_pos (by linarith) (pow_pos (by linarith) M)
      nlinarith
    have hγmin_le : γmin ≤ γmin_post := div_le_self (le_of_lt hγmin_post) hc
    have hγmax_ge : γmax_post ≤ γmax := by
      have : 0 < 2 * α₂ * c ^ M := mul_pos (by linarith) (pow_pos (by linarith) M)
      nlinarith
    refine ⟨γmin, γmax, hγmin_pos, hγmax_pos, fun t0 ht0 m hm Q_est N_est Ps hRic hQ_est hN_est => ?_⟩
    have ctx : RiccatiCtx A Phi H Q_true N_true dt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M P0 t0 m Q_est N_est Ps :=
      { hd := hd_pos, hPhi, hQ_true_psd, hdt, hα₁, hα₂, hβ₁, hβ₂, hδ₃, hc, hM, hDP, hbdd,
        hP0, ht0, hm, hRic, hQ_est, hN_est }
    have ⟨hpost_pd, hseg_all⟩ := ctx_posDef_and_seg ctx
    have hpost_bds : ∀ k ∈ Set.Icc ⌊t0 / dt⌋₊ (m + 1),
        LoewnerLE (γmin_post • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps k (max t0 ((k : ℝ) * dt))) ∧
        LoewnerLE (Ps k (max t0 ((k : ℝ) * dt))) (γmax_post • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      intro k hk
      by_cases htr : k ≤ ⌊t0 / dt⌋₊ + M
      · obtain ⟨hlo, hhi⟩ := ctx_transient_bounds ctx k ⟨hk.1, le_min hk.2 htr⟩
        exact ⟨loewnerLE_trans (loewnerLE_smul_one_mono (min_le_left _ _)) hlo,
          loewnerLE_trans hhi (loewnerLE_smul_one_mono (le_max_left _ _))⟩
      · have hk_lo : ⌊t0 / dt⌋₊ + M + 1 ≤ k := by omega
        exact ⟨loewnerLE_trans (loewnerLE_smul_one_mono (min_le_right _ _)) (ctx_steady_lower ctx hk_lo hk.2),
          loewnerLE_trans (ctx_steady_upper ctx hk_lo hk.2) (loewnerLE_smul_one_mono (le_max_right _ _))⟩
    refine ⟨fun k hk => ⟨hpost_pd k hk,
        loewnerLE_trans (loewnerLE_smul_one_mono hγmin_le) (hpost_bds k hk).1,
        loewnerLE_trans (hpost_bds k hk).2 (loewnerLE_smul_one_mono hγmax_ge)⟩,
      fun n hn t ht => ?_⟩
    have hpk := hpost_bds n ⟨hn.1, by have := hn.2; omega⟩
    obtain ⟨hlo_t, hhi_t⟩ := ctx_seg_prop_bounds ctx hn hγmin_post hγmax_post hpk.1 hpk.2 ht
    exact ⟨(hseg_all n hn t ht).1, hlo_t, hhi_t⟩
