-- Prove2me | solution 1 for SymBreakQGT.lemma_J_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:57:31.75654+00:00
-- url     : https://prove2.me/submissions/d10c7754-9571-4e4e-9634-6daed43b1453

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT OneHalfDeFinetti

namespace J17Aux

variable {D : ℕ}

/-- `⊗_c M_c` on `H^{⊗n}` (slots = cells). -/
def tprod {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∏ c, M c (x c) (y c)

lemma tprod_mul {lam : Fin D → ℕ} (M N : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    tprod M * tprod N = tprod (fun c => M c * N c) := by
  classical
  ext x z
  simp only [tprod, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]

lemma dpi_eq {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam X = ∑ c0, tprod (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) c0 X) := by
  classical
  ext x y
  simp only [dpi, tprod, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  simp [Matrix.one_apply]

lemma cellPow_mul_dpi {lam : Fin D → ℕ} (h X : Matrix (Fin D) (Fin D) ℂ) (hh : hᴴ * h = 1) :
    cellPow lam h * dpi lam X = dpi lam (h * X * hᴴ) * cellPow lam h := by
  classical
  rw [dpi_eq, dpi_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [show cellPow lam h = tprod (fun _ => h) from rfl, tprod_mul, tprod_mul]
  congr 1
  funext c
  by_cases hc : c = c0
  · subst hc
    simp [Matrix.mul_assoc, hh]
  · simp [Function.update_of_ne hc]

lemma cellPow_mul {lam : Fin D → ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    cellPow lam A * cellPow lam B = cellPow lam (A * B) := by
  rw [show cellPow lam A = tprod (fun _ => A) from rfl,
    show cellPow lam B = tprod (fun _ => B) from rfl, tprod_mul]
  rfl

lemma cellPow_one {lam : Fin D → ℕ} : cellPow lam (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  classical
  ext x y
  simp only [cellPow, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
      by_contra hne
      exact hxy (funext fun c => by_contra fun h => hne ⟨c, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma cellPow_conjTranspose {lam : Fin D → ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (cellPow lam A)ᴴ = cellPow lam Aᴴ := by
  ext x y
  simp [cellPow, Matrix.conjTranspose_apply, star_prod]

lemma dpi_add {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (X + Y) = dpi lam X + dpi lam Y := by
  ext x y
  simp [dpi, add_mul, Finset.sum_add_distrib]

lemma dpi_smul {lam : Fin D → ℕ} (a : ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (a • X) = a • dpi lam X := by
  ext x y
  simp [dpi, Finset.mul_sum, mul_assoc]

lemma dpi_zero {lam : Fin D → ℕ} : dpi lam (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
  ext x y
  simp [dpi]

lemma dpi_sum {lam : Fin D → ℕ} {ι : Type*} (s : Finset ι) (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (∑ i ∈ s, X i) = ∑ i ∈ s, dpi lam (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dpi_add, ih]


lemma conj_single_support {μ : Fin D → ℝ} (h : Matrix (Fin D) (Fin D) ℂ) (hh : h ∈ lAlg μ)
    (p q u v : Fin D) (hY : (h * Matrix.single u v (1:ℂ) * hᴴ) p q ≠ 0) : μ p = μ u ∧ μ q = μ v := by
  have hh' : ∀ i j, μ i ≠ μ j → h i j = 0 := hh
  rw [Matrix.mul_apply] at hY
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
  rw [Matrix.mul_apply, Finset.sum_mul] at ht
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [Matrix.single_apply] at hs
  by_cases hst : u = s ∧ v = t
  · obtain ⟨rfl, rfl⟩ := hst
    constructor
    · by_contra hne
      apply hs
      rw [hh' _ _ hne]
      simp
    · by_contra hne
      apply hs
      rw [Matrix.conjTranspose_apply, hh' q v hne]
      simp
  · exact absurd (by simp [hst]) hs

lemma blockAvg_congr {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k k' : Fin D} (h : μ k = μ k') :
    blockAvg μ lam k = blockAvg μ lam k' := by
  unfold blockAvg
  rw [h]

lemma Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (b : JMode μ) :
    Lmat μ lam (Pi.single b 1) =
      ((Real.sqrt (blockGap μ lam b.1.1 b.1.2))⁻¹ : ℂ) • Matrix.single b.1.2 b.1.1 (1:ℂ) := by
  classical
  unfold Lmat
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma hAct_single (μ : Fin D → ℝ) (h : Matrix (Fin D) (Fin D) ℂ) (b a : JMode μ) :
    hAct μ h (Pi.single b 1) a = (h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ) a.1.2 a.1.1 := by
  classical
  unfold hAct
  have hs : (∑ i : JMode μ, (Pi.single b (1:ℂ) : JMode μ → ℂ) i • Matrix.single i.1.2 i.1.1 (1 : ℂ))
      = Matrix.single b.1.2 b.1.1 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hs]


lemma conj_Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (b : JMode μ) :
    h * Lmat μ lam (Pi.single b 1) * hᴴ =
      ∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Lmat μ lam (Pi.single a 1) := by
  classical
  ext p q
  simp only [Lmat_single, hAct_single, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  set Y := h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ with hYdef
  by_cases hpq : μ p < μ q
  · let a0 : JMode μ := ⟨(q, p), hpq⟩
    rw [Finset.sum_eq_single a0]
    · have e1 : a0.1.1 = q := rfl
      have e2 : a0.1.2 = p := rfl
      rw [e1, e2, Matrix.single_apply_same, mul_one]
      by_cases hY : Y p q = 0
      · rw [hY]
        ring
      · obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
        have : blockGap μ lam q p = blockGap μ lam b.1.1 b.1.2 := by
          unfold blockGap
          rw [blockAvg_congr h1, blockAvg_congr h2]
        rw [this]
        ring
    · intro a _ ha
      rw [Matrix.single_apply, if_neg]
      · ring
      · rintro ⟨h1, h2⟩
        exact ha (Subtype.ext (Prod.ext h2 h1))
    · intro h0
      exact absurd (Finset.mem_univ a0) h0
  · have hY : Y p q = 0 := by
      by_contra hY
      obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
      apply hpq
      rw [h1, h2]
      exact b.2
    rw [hY, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.single_apply, if_neg]
    · ring
    · rintro ⟨h1, h2⟩
      apply hpq
      rw [← h1, ← h2]
      exact a.2

lemma cellPow_mul_Cj {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) (b : JMode μ) :
    cellPow lam h * Cj μ lam b =
      (∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Cj μ lam a) * cellPow lam h := by
  unfold Cj Clam
  rw [cellPow_mul_dpi h _ hu, conj_Lmat_single h hh b, dpi_sum]
  simp_rw [dpi_smul]

lemma cellPow_mul_chain {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) : ∀ {k : ℕ} (β : Fin k → JMode μ),
    cellPow lam h * chainC μ lam β =
      (List.ofFn fun i => ∑ a : JMode μ, hAct μ h (Pi.single (β i) 1) a • Cj μ lam a).prod *
        cellPow lam h
  | 0, β => by simp [chainC]
  | k + 1, β => by
    have ih := cellPow_mul_chain (lam := lam) h hh hu (fun i : Fin k => β i.succ)
    unfold chainC at ih ⊢
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc,
      cellPow_mul_Cj h hh hu, Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma prod_ofFn_sum {R : Type*} [Ring R] [Algebra ℂ R] {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (c : Fin k → J → ℂ) (f : J → R),
    (List.ofFn fun i => ∑ a, c i a • f a).prod =
      ∑ α : Fin k → J, (∏ i, c i (α i)) • (List.ofFn fun i => f (α i)).prod
  | 0, c, f => by simp
  | k + 1, c, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum k (fun i => c i.succ) f]
    rw [← (Fin.consEquiv (fun _ => J)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α' _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]




lemma dpi_conjTranspose {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    (dpi lam X)ᴴ = dpi lam Xᴴ := by
  ext x y
  simp only [dpi, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_prod]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro c' _
  by_cases h : x c' = y c'
  · simp [h]
  · have h' : ¬ y c' = x c' := fun e => h e.symm
    simp [h, h']

lemma Lmat_conjTranspose {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    (Lmat μ lam x)ᴴ = Umat μ lam (fun j => star (x j)) := by
  unfold Lmat Umat
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul]
  congr 1
  · simp [star_mul']
  · ext p q
    simp [Matrix.single_apply, Matrix.conjTranspose_apply, and_comm]

lemma Clam_conjTranspose {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    (Clam μ lam x)ᴴ = Alam μ lam x := by
  unfold Clam Alam Alin
  rw [dpi_conjTranspose, Lmat_conjTranspose]

lemma tprod_update_add {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) (c0 : Cell lam)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    tprod (Function.update M c0 (A + B)) =
      tprod (Function.update M c0 A) + tprod (Function.update M c0 B) := by
  classical
  have hrest : ∀ (N : Matrix (Fin D) (Fin D) ℂ) (x y : SlotIdx lam),
      ∏ c ∈ Finset.univ.erase c0, Function.update M c0 N c (x c) (y c) =
        ∏ c ∈ Finset.univ.erase c0, M c (x c) (y c) := by
    intro N x y
    apply Finset.prod_congr rfl
    intro c hc
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  ext x y
  simp only [tprod, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
    ← Finset.mul_prod_erase Finset.univ (fun c => Function.update M c0 A c (x c) (y c))
      (Finset.mem_univ c0),
    ← Finset.mul_prod_erase Finset.univ (fun c => Function.update M c0 B c (x c) (y c))
      (Finset.mem_univ c0)]
  simp only [Function.update_self, Matrix.add_apply]
  rw [hrest, hrest, hrest]
  ring

lemma tprod_update_sub {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) (c0 : Cell lam)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    tprod (Function.update M c0 A) - tprod (Function.update M c0 B) =
      tprod (Function.update M c0 (A - B)) := by
  have := tprod_update_add M c0 (A - B) B
  rw [sub_add_cancel] at this
  rw [this]
  abel

lemma dpi_comm {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam X * dpi lam Y - dpi lam Y * dpi lam X = dpi lam (X * Y - Y * X) := by
  classical
  set U : Cell lam → Matrix (Fin D) (Fin D) ℂ → Cell lam → Matrix (Fin D) (Fin D) ℂ :=
    fun c0 Z => Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) c0 Z with hU
  have hd : ∀ Z, dpi lam Z = ∑ c0, tprod (U c0 Z) := fun Z => dpi_eq Z
  rw [hd, hd, hd, Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun i j => tprod (U i Y) * tprod (U j X))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c0]
  · rw [tprod_mul, tprod_mul]
    have e1 : (fun c => U c0 X c * U c0 Y c) = U c0 (X * Y) := by
      funext c
      by_cases hc : c = c0
      · subst hc
        simp [hU]
      · simp [hU, Function.update_of_ne hc]
    have e2 : (fun c => U c0 Y c * U c0 X c) = U c0 (Y * X) := by
      funext c
      by_cases hc : c = c0
      · subst hc
        simp [hU]
      · simp [hU, Function.update_of_ne hc]
    rw [e1, e2, hU]
    exact tprod_update_sub _ c0 _ _
  · intro c1 _ hc1
    rw [tprod_mul, tprod_mul, sub_eq_zero]
    congr 1
    funext c
    by_cases hc : c = c0
    · subst hc
      simp [hU, Function.update_of_ne (Ne.symm hc1)]
    · by_cases hc' : c = c1
      · subst hc'
        simp [hU, Function.update_of_ne hc]
      · simp [hU, Function.update_of_ne hc, Function.update_of_ne hc']
  · intro h0
    exact absurd (Finset.mem_univ c0) h0


lemma dpi_comm_mulVec {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) (v : SlotIdx lam → ℂ) :
    dpi lam X *ᵥ (dpi lam Y *ᵥ v) = dpi lam Y *ᵥ (dpi lam X *ᵥ v) + dpi lam (X * Y - Y * X) *ᵥ v := by
  rw [← dpi_comm, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

lemma bracket_nPlus_lAlg {μ : Fin D → ℝ} {U L : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ nPlus μ)
    (hL : L ∈ lAlg μ) : U * L - L * U ∈ nPlus μ := by
  have hU' : ∀ i j, ¬ μ j < μ i → U i j = 0 := hU
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  intro i j hij
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ k, U i k * L k j = 0 := by
    intro k
    by_cases hk : μ k < μ i
    · by_cases hkj : μ k = μ j
      · exact absurd (by rw [← hkj]; exact hk) hij
      · rw [hL' k j hkj, mul_zero]
    · rw [hU' i k hk, zero_mul]
  have h2 : ∀ k, L i k * U k j = 0 := by
    intro k
    by_cases hik : μ i = μ k
    · by_cases hkj : μ j < μ k
      · exact absurd (by rw [hik]; exact hkj) hij
      · rw [hU' k j hkj, mul_zero]
    · rw [hL' i k hik, zero_mul]
  simp [h1, h2]

lemma bracket_lAlg_nMinus {μ : Fin D → ℝ} {L X : Matrix (Fin D) (Fin D) ℂ} (hL : L ∈ lAlg μ)
    (hX : X ∈ nMinus μ) : L * X - X * L ∈ nMinus μ := by
  have hX' : ∀ i j, ¬ μ i < μ j → X i j = 0 := hX
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  intro i j hij
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ k, L i k * X k j = 0 := by
    intro k
    by_cases hik : μ i = μ k
    · by_cases hkj : μ k < μ j
      · exact absurd (by rw [hik]; exact hkj) hij
      · rw [hX' k j hkj, mul_zero]
    · rw [hL' i k hik, zero_mul]
  have h2 : ∀ k, X i k * L k j = 0 := by
    intro k
    by_cases hk : μ i < μ k
    · by_cases hkj : μ k = μ j
      · exact absurd (by rw [← hkj]; exact hk) hij
      · rw [hL' k j hkj, mul_zero]
    · rw [hX' i k hk, zero_mul]
  simp [h1, h2]

lemma projMinus_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projMinus μ X ∈ nMinus μ := by
  intro i j h
  simp [projMinus, h]

lemma projZero_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projZero μ X ∈ lAlg μ := by
  intro i j h
  simp [projZero, h]

lemma projPlus_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projPlus μ X ∈ nPlus μ := by
  intro i j h
  simp [projPlus, h]

lemma proj_decomp {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) :
    X = projMinus μ X + projZero μ X + projPlus μ X := by
  ext i j
  simp only [projMinus, projZero, projPlus, Matrix.add_apply, Matrix.of_apply]
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · rw [if_pos h, if_neg (ne_of_lt h), if_neg (not_lt_of_gt h)]
    ring
  · rw [if_neg (lt_irrefl _ |> fun hh => by rw [h]; exact hh), if_pos h,
      if_neg (by rw [h]; exact lt_irrefl _)]
    ring
  · rw [if_neg (not_lt_of_gt h), if_neg (ne_of_gt h), if_pos h]
    ring

lemma Lmat_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) : Lmat μ lam x ∈ nMinus μ := by
  intro a b hab
  by_contra h
  apply hab
  unfold Lmat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.single_apply] at hj
  by_cases hh : j.1.2 = a ∧ j.1.1 = b
  · obtain ⟨h1, h2⟩ := hh
    rw [← h1, ← h2]
    exact j.2
  · simp [hh] at hj

lemma Umat_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} (w : JMode μ → ℂ) : Umat μ lam w ∈ nPlus μ := by
  intro a b hab
  by_contra h
  apply hab
  unfold Umat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.single_apply] at hj
  by_cases hh : j.1.1 = a ∧ j.1.2 = b
  · obtain ⟨h1, h2⟩ := hh
    rw [← h1, ← h2]
    exact j.2
  · simp [hh] at hj


lemma dpi_single_mulVec {lam : Fin D → ℕ} (a b : Fin D) (v : SlotIdx lam → ℂ) (x : SlotIdx lam) :
    (dpi lam (Matrix.single a b (1:ℂ)) *ᵥ v) x =
      ∑ c, if x c = a then v (Function.update x c b) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, dpi, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (Function.update x c b)]
  · by_cases hxa : x c = a
    · have hp : ∏ c' ∈ Finset.univ.erase c,
          (if x c' = Function.update x c b c' then (1:ℂ) else 0) = 1 := by
        apply Finset.prod_eq_one
        intro c' hc'
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'), if_pos rfl]
      rw [hp, Function.update_self, Matrix.single_apply, if_pos ⟨hxa.symm, rfl⟩, if_pos hxa]
      ring
    · rw [Function.update_self, Matrix.single_apply, if_neg (fun h => hxa h.1.symm), if_neg hxa]
      ring
  · intro y _ hy
    rw [Matrix.single_apply]
    by_cases hyc : a = x c ∧ b = y c
    · have : ∃ c', c' ≠ c ∧ x c' ≠ y c' := by
        by_contra hne
        apply hy
        funext c'
        by_cases hc' : c' = c
        · subst hc'
          rw [Function.update_self]
          exact hyc.2.symm
        · rw [Function.update_of_ne hc']
          by_contra h'
          exact hne ⟨c', hc', fun e => h' e.symm⟩
      obtain ⟨c', hc', hxy⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ _⟩) (by simp [hxy])]
      ring
    · rw [if_neg hyc]
      ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma colMat_update_ne {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) (j : ℕ)
    (hj : j ≠ c.1.2) : colMat lam (Function.update x c b) j = colMat lam x j := by
  ext r s
  unfold colMat
  simp only [Matrix.of_apply]
  by_cases h : (r, j) ∈ cells lam
  · rw [dif_pos h, dif_pos h, Function.update_of_ne]
    intro e
    apply hj
    rw [← e]
  · rw [dif_neg h, dif_neg h]

lemma colMat_update_eq {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) :
    colMat lam (Function.update x c b) c.1.2 =
      (colMat lam x c.1.2).updateRow c.1.1 (Pi.single b 1) := by
  ext r s
  unfold colMat
  simp only [Matrix.of_apply, Matrix.updateRow_apply]
  by_cases hr : r = c.1.1
  · subst hr
    have hc : (c.1.1, c.1.2) ∈ cells lam := c.2
    have e : (⟨(c.1.1, c.1.2), hc⟩ : Cell lam) = c := rfl
    rw [if_pos rfl, dif_pos hc, e, Function.update_self]
    by_cases hbs : b = s
    · subst hbs
      simp
    · rw [if_neg hbs, Pi.single_apply, if_neg (fun h => hbs h.symm)]
  · rw [if_neg hr]
    by_cases h : (r, c.1.2) ∈ cells lam
    · rw [dif_pos h, dif_pos h, Function.update_of_ne]
      intro e
      apply hr
      rw [← e]
    · rw [dif_neg h, dif_neg h]

lemma hwVec_update {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) :
    hwVec lam (Function.update x c b) =
      ((colMat lam x c.1.2).updateRow c.1.1 (Pi.single b 1)).det *
        ∏ j ∈ (Finset.range (∑ i, lam i)).erase c.1.2, (colMat lam x j).det := by
  unfold hwVec
  have hc : c.1.2 ∈ Finset.range (∑ i, lam i) := by
    have := c.2
    unfold cells at this
    exact (Finset.mem_product.mp (Finset.mem_filter.mp this).1).2
  rw [← Finset.mul_prod_erase _ _ hc, colMat_update_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [colMat_update_ne x c b j (Finset.ne_of_mem_erase hj)]

lemma col_sum_zero {lam : Fin D → ℕ} (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i)
    (x : SlotIdx lam) (j : ℕ) (hj : j < ∑ i, lam i) (a b : Fin D) (hab : a < b) :
    ∑ r : Fin D, (if h : (r, j) ∈ cells lam then (if x ⟨(r, j), h⟩ = a then
      ((colMat lam x j).updateRow r (Pi.single b 1)).det else 0) else 0) = 0 := by
  classical
  set M := colMat lam x j with hM
  have hadj : ∑ r, M r a * (M.updateRow r (Pi.single b 1)).det = 0 := by
    have h1 : ∀ r, (M.updateRow r (Pi.single b 1)).det = M.adjugate b r :=
      fun r => (Matrix.adjugate_apply M b r).symm
    simp_rw [h1]
    have h2 := congrFun (congrFun (Matrix.adjugate_mul M) b) a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_gt hab), smul_zero] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro r _
    ring
  refine Eq.trans ?_ hadj
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : (r, j) ∈ cells lam
  · rw [dif_pos h]
    have hMr : M r a = if x ⟨(r, j), h⟩ = a then 1 else 0 := by
      simp only [hM, colMat, Matrix.of_apply, dif_pos h]
    rw [hMr]
    split_ifs <;> simp
  · rw [dif_neg h]
    have hMr : M r a = if r = a then 1 else 0 := by
      simp only [hM, colMat, Matrix.of_apply, dif_neg h]
    rw [hMr]
    by_cases hra : r = a
    · subst hra
      have hb : (b, j) ∉ cells lam := by
        intro hb
        apply h
        unfold cells at hb ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
          true_and] at hb ⊢
        exact ⟨hb.1, lt_of_lt_of_le hb.2 (hlam _ _ (le_of_lt hab))⟩
      rw [if_pos rfl, one_mul]
      symm
      apply Matrix.det_zero_of_row_eq (ne_of_lt hab)
      ext s
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (ne_of_gt hab)]
      simp only [hM, colMat, Matrix.of_apply, dif_neg hb, Pi.single_apply]
      by_cases hs : s = b
      · subst hs
        simp
      · rw [if_neg hs, if_neg (fun e => hs e.symm)]
    · rw [if_neg hra, zero_mul]


lemma dpi_single_hwVec {lam : Fin D → ℕ} (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (a b : Fin D)
    (hab : a < b) : dpi lam (Matrix.single a b (1:ℂ)) *ᵥ hwVec lam = 0 := by
  classical
  funext x
  rw [dpi_single_mulVec, Pi.zero_apply]
  let F : Fin D × ℕ → ℂ := fun p => if h : p ∈ cells lam then
    (if x ⟨p, h⟩ = a then hwVec lam (Function.update x ⟨p, h⟩ b) else 0) else 0
  have h1 : (∑ c : Cell lam, if x c = a then hwVec lam (Function.update x c b) else 0) =
      ∑ p ∈ cells lam, F p := by
    rw [← Finset.sum_coe_sort (cells lam) F]
    apply Finset.sum_congr rfl
    intro c _
    simp [F, c.2]
  have h2 : ∑ p ∈ cells lam, F p = ∑ p ∈ (Finset.univ ×ˢ Finset.range (∑ i, lam i)), F p := by
    apply Finset.sum_subset
    · intro p hp
      unfold cells at hp
      exact (Finset.mem_filter.mp hp).1
    · intro p _ hp
      simp [F, hp]
  rw [h1, h2, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hcol := col_sum_zero hlam x j (Finset.mem_range.mp hj) a b hab
  calc ∑ r : Fin D, F (r, j) = (∏ j' ∈ (Finset.range (∑ i, lam i)).erase j, (colMat lam x j').det) *
        ∑ r : Fin D, (if h : (r, j) ∈ cells lam then (if x ⟨(r, j), h⟩ = a then
          ((colMat lam x j).updateRow r (Pi.single b 1)).det else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : (r, j) ∈ cells lam
        · simp only [F, dif_pos h]
          by_cases hxa : x ⟨(r, j), h⟩ = a
          · rw [if_pos hxa, if_pos hxa, hwVec_update]
            exact mul_comm _ _
          · rw [if_neg hxa, if_neg hxa, mul_zero]
        · simp only [F, dif_neg h, mul_zero]
    _ = 0 := by rw [hcol, mul_zero]

lemma dpi_nPlus_hwVec {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) : dpi lam U *ᵥ hwVec lam = 0 := by
  classical
  have hU' : ∀ i j, ¬ μ j < μ i → U i j = 0 := hU
  have hdec : U = ∑ a, ∑ b, U a b • Matrix.single a b (1:ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single U]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hdec, dpi_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro a _
  rw [dpi_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro b _
  rw [dpi_smul, Matrix.smul_mulVec]
  by_cases hab : μ b < μ a
  · have hlt : a < b := by
      rcases lt_or_ge a b with h | h
      · exact h
      · exact absurd (hμ h) (not_le.mpr hab)
    rw [dpi_single_hwVec hlam a b hlt, smul_zero]
  · rw [hU' a b hab, zero_smul]

lemma nPlus_kills_word {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) :
    ∀ (Ls : List (Matrix (Fin D) (Fin D) ℂ)), (∀ L ∈ Ls, L ∈ lAlg μ) →
      ∀ U ∈ nPlus μ, dpi lam U *ᵥ (opWord lam Ls *ᵥ vlam lam) = 0
  | [], _, U, hU => by
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    unfold vlam
    rw [Matrix.mulVec_smul, dpi_nPlus_hwVec hμ hlam U hU, smul_zero]
  | L :: Ls, hLs, U, hU => by
    simp only [opWord, List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    have hL : L ∈ lAlg μ := hLs L (List.mem_cons_self ..)
    have hLs' : ∀ L' ∈ Ls, L' ∈ lAlg μ := fun L' h => hLs L' (List.mem_cons_of_mem _ h)
    have e1 := nPlus_kills_word hμ hlam Ls hLs' U hU
    have e2 := nPlus_kills_word hμ hlam Ls hLs' _ (bracket_nPlus_lAlg hU hL)
    simp only [opWord] at e1 e2
    rw [e1, e2, Matrix.mulVec_zero, add_zero]

lemma nPlus_kills_Elam {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) (ξ : SlotIdx lam → ℂ) (hξ : ξ ∈ Elam μ lam) : dpi lam U *ᵥ ξ = 0 := by
  have key : {u | ∃ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) ∧
      u = opWord lam Ls *ᵥ vlam lam} ⊆ (LinearMap.ker (Matrix.mulVecLin (dpi lam U)) : Set _) := by
    rintro _ ⟨Ls, hLs, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact nPlus_kills_word hμ hlam Ls hLs U hU
  have := (Submodule.span_le.mpr key) hξ
  rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this

lemma Elam_lInv {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ) (hL : L ∈ lAlg μ)
    (ξ : SlotIdx lam → ℂ) (hξ : ξ ∈ Elam μ lam) : dpi lam L *ᵥ ξ ∈ Elam μ lam := by
  have key : {u | ∃ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) ∧
      u = opWord lam Ls *ᵥ vlam lam} ⊆
        ((Elam μ lam).comap (Matrix.mulVecLin (dpi lam L)) : Set _) := by
    rintro _ ⟨Ls, hLs, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    apply Submodule.subset_span
    refine ⟨L :: Ls, ?_, ?_⟩
    · intro L' hL'
      rcases List.mem_cons.mp hL' with h | h
      · rw [h]
        exact hL
      · exact hLs L' h
    · simp only [opWord, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]
  exact (Submodule.span_le.mpr key) hξ


lemma Fk_gen {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (Xs : List (Matrix (Fin D) (Fin D) ℂ))
    (hlen : Xs.length ≤ k) (hXs : ∀ X ∈ Xs, X ∈ nMinus μ) (ξ : SlotIdx lam → ℂ)
    (hξ : ξ ∈ Elam μ lam) : opWord lam Xs *ᵥ ξ ∈ Fk μ lam k :=
  Submodule.subset_span ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩

lemma Fk_mono {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k k' : ℕ} (h : k ≤ k') :
    Fk μ lam k ≤ Fk μ lam k' := by
  apply Submodule.span_mono
  rintro _ ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩
  exact ⟨Xs, ξ, le_trans hlen h, hXs, hξ, rfl⟩

lemma Fk_induct {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ}
    (M : Matrix (SlotIdx lam) (SlotIdx lam) ℂ) (P : Submodule ℂ (SlotIdx lam → ℂ))
    (hgen : ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)) (ξ : SlotIdx lam → ℂ), Xs.length ≤ k →
      (∀ X ∈ Xs, X ∈ nMinus μ) → ξ ∈ Elam μ lam → M *ᵥ (opWord lam Xs *ᵥ ξ) ∈ P)
    (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) : M *ᵥ v ∈ P := by
  have key : {u | ∃ (Xs : List (Matrix (Fin D) (Fin D) ℂ)) (ξ : SlotIdx lam → ℂ),
      Xs.length ≤ k ∧ (∀ X ∈ Xs, X ∈ nMinus μ) ∧ ξ ∈ Elam μ lam ∧ u = opWord lam Xs *ᵥ ξ} ⊆
        (P.comap (Matrix.mulVecLin M) : Set _) := by
    rintro _ ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact hgen Xs ξ hlen hXs hξ
  exact (Submodule.span_le.mpr key) hv

lemma nMinus_raise {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ∈ nMinus μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) :
    dpi lam X *ᵥ v ∈ Fk μ lam (k + 1) := by
  apply Fk_induct _ _ _ v hv
  intro Xs ξ hlen hXs hξ
  rw [Matrix.mulVec_mulVec]
  have e : dpi lam X * opWord lam Xs = opWord lam (X :: Xs) := by simp [opWord]
  rw [e]
  apply Fk_gen _ (by simp; omega) _ ξ hξ
  intro Y hY
  rcases List.mem_cons.mp hY with h | h
  · rw [h]
    exact hX
  · exact hXs Y h

lemma lAlg_word {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ)
    (hL : L ∈ lAlg μ) : ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ Xs, X ∈ nMinus μ) →
      ∀ ξ ∈ Elam μ lam, dpi lam L *ᵥ (opWord lam Xs *ᵥ ξ) ∈ Fk μ lam Xs.length
  | [], _, ξ, hξ => by
    have := Fk_gen (μ := μ) (k := 0) [] le_rfl (by simp) _ (Elam_lInv L hL ξ hξ)
    simpa [opWord] using this
  | X :: Xs, hXs, ξ, hξ => by
    have hX : X ∈ nMinus μ := hXs X (List.mem_cons_self ..)
    have hXs' : ∀ Y ∈ Xs, Y ∈ nMinus μ := fun Y h => hXs Y (List.mem_cons_of_mem _ h)
    have ih := lAlg_word L hL Xs hXs' ξ hξ
    simp only [opWord] at ih
    simp only [opWord, List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    apply Submodule.add_mem
    · exact nMinus_raise X hX _ ih
    · rw [Matrix.mulVec_mulVec]
      have e : dpi lam (L * X - X * L) * (List.map (dpi lam) Xs).prod =
          opWord lam ((L * X - X * L) :: Xs) := by simp [opWord]
      rw [e]
      apply Fk_gen _ (by simp) _ ξ hξ
      intro Y hY
      rcases List.mem_cons.mp hY with h | h
      · rw [h]
        exact bracket_lAlg_nMinus hL hX
      · exact hXs' Y h

lemma nPlus_word {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) :
    ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ Xs, X ∈ nMinus μ) →
      ∀ ξ ∈ Elam μ lam, ∀ U ∈ nPlus μ, dpi lam U *ᵥ (opWord lam Xs *ᵥ ξ) ∈ Fk μ lam Xs.length
  | [], _, ξ, hξ, U, hU => by
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    rw [nPlus_kills_Elam hμ hlam U hU ξ hξ]
    exact Submodule.zero_mem _
  | X :: Xs, hXs, ξ, hξ, U, hU => by
    have hX : X ∈ nMinus μ := hXs X (List.mem_cons_self ..)
    have hXs' : ∀ Y ∈ Xs, Y ∈ nMinus μ := fun Y h => hXs Y (List.mem_cons_of_mem _ h)
    have ih := nPlus_word hμ hlam Xs hXs' ξ hξ U hU
    have ih0 := lAlg_word _ (projZero_mem (μ := μ) (U * X - X * U)) Xs hXs' ξ hξ
    have ihp := nPlus_word hμ hlam Xs hXs' ξ hξ _ (projPlus_mem (μ := μ) (U * X - X * U))
    simp only [opWord] at ih ih0 ihp
    simp only [opWord, List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    apply Submodule.add_mem
    · exact nMinus_raise X hX _ ih
    · rw [proj_decomp (μ := μ) (U * X - X * U), dpi_add, dpi_add, Matrix.add_mulVec,
        Matrix.add_mulVec]
      apply Submodule.add_mem
      apply Submodule.add_mem
      · rw [Matrix.mulVec_mulVec]
        have e : dpi lam (projMinus μ (U * X - X * U)) * (List.map (dpi lam) Xs).prod =
            opWord lam (projMinus μ (U * X - X * U) :: Xs) := by simp [opWord]
        rw [e]
        apply Fk_gen _ (by simp) _ ξ hξ
        intro Y hY
        rcases List.mem_cons.mp hY with h | h
        · rw [h]
          exact projMinus_mem _
        · exact hXs' Y h
      · exact Fk_mono (Nat.le_succ _) ih0
      · exact Fk_mono (Nat.le_succ _) ihp

lemma nPlus_Fk {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) {k : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) :
    dpi lam U *ᵥ v ∈ Fk μ lam k := by
  apply Fk_induct _ _ _ v hv
  intro Xs ξ hlen hXs hξ
  exact Fk_mono hlen (nPlus_word hμ hlam Xs hXs ξ hξ U hU)


lemma Lmat_linear {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    Lmat μ lam x = ∑ b : JMode μ, x b • Lmat μ lam (Pi.single b 1) := by
  simp_rw [Lmat_single]
  unfold Lmat
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_smul]

lemma hAct_linear {μ : Fin D → ℝ} (h : Matrix (Fin D) (Fin D) ℂ) (x : JMode μ → ℂ) (a : JMode μ) :
    hAct μ h x a = ∑ b : JMode μ, x b * hAct μ h (Pi.single b 1) a := by
  simp_rw [hAct_single]
  unfold hAct
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

lemma conj_Lmat {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (x : JMode μ → ℂ) :
    h * Lmat μ lam x * hᴴ = Lmat μ lam (hAct μ h x) := by
  rw [Lmat_linear x, Lmat_linear (hAct μ h x), Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, conj_Lmat_single h hh, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [hAct_linear h x a, Finset.sum_smul]

lemma cov_C {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hU : h ∈ Matrix.unitaryGroup (Fin D) ℂ) (hh : h ∈ lAlg μ) (x : JMode μ → ℂ) :
    cellPow lam h * Clam μ lam x * (cellPow lam h)ᴴ = Clam μ lam (hAct μ h x) := by
  have hu : hᴴ * h = 1 := by
    have := Unitary.star_mul_self_of_mem hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hu' : h * hᴴ = 1 := by
    have := Unitary.mul_star_self_of_mem hU
    simpa [Matrix.star_eq_conjTranspose] using this
  unfold Clam
  rw [cellPow_mul_dpi h _ hu, Matrix.mul_assoc, cellPow_conjTranspose, cellPow_mul, hu',
    cellPow_one, Matrix.mul_one, conj_Lmat h hh]

lemma cov_A {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hU : h ∈ Matrix.unitaryGroup (Fin D) ℂ) (hh : h ∈ lAlg μ) (x : JMode μ → ℂ) :
    cellPow lam h * Alam μ lam x * (cellPow lam h)ᴴ = Alam μ lam (hAct μ h x) := by
  rw [← Clam_conjTranspose, ← Clam_conjTranspose, ← cov_C h hU hh x]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end J17Aux

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ x : JMode μ → ℂ,
      (Clam μ lam x)ᴴ = Alam μ lam x ∧
      (∀ ξ ∈ Elam μ lam, Alam μ lam x *ᵥ ξ = 0) ∧
      (∀ k : ℕ, ∀ v ∈ Fk μ lam k, Clam μ lam x *ᵥ v ∈ Fk μ lam (k + 1) ∧
        Alam μ lam x *ᵥ v ∈ Fk μ lam k) ∧
      (∀ h : Matrix (Fin D) (Fin D) ℂ, h ∈ Matrix.unitaryGroup (Fin D) ℂ → h ∈ lAlg μ →
        let hx : JMode μ → ℂ := fun j =>
          (h * (∑ i : JMode μ, x i • Matrix.single i.1.2 i.1.1 (1 : ℂ)) * hᴴ) j.1.2 j.1.1
        cellPow lam h * Clam μ lam x * (cellPow lam h)ᴴ = Clam μ lam hx ∧
        cellPow lam h * Alam μ lam x * (cellPow lam h)ᴴ = Alam μ lam hx) := by
  refine Filter.Eventually.of_forall ?_
  intro n lam hlam x
  have hpar : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i := by
    have := hlam.1
    simp only [OneHalfDeFinetti.Par, Finset.mem_filter] at this
    exact this.2.1
  refine ⟨J17Aux.Clam_conjTranspose x, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact J17Aux.nPlus_kills_Elam hμ hpar _ (J17Aux.Umat_mem _) ξ hξ
  · intro k v hv
    exact ⟨J17Aux.nMinus_raise _ (J17Aux.Lmat_mem x) v hv,
      J17Aux.nPlus_Fk hμ hpar _ (J17Aux.Umat_mem _) v hv⟩
  · intro h hU hh
    exact ⟨J17Aux.cov_C h hU hh x, J17Aux.cov_A h hU hh x⟩
