-- Prove2me | solution 1 for SymBreakQGT.lemma_J_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T13:13:42.619393+00:00
-- url     : https://prove2.me/submissions/18d7c8c8-6643-41da-9b54-3836c0dfd0a9

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT OneHalfDeFinetti

namespace J1Aux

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



def Wsp (lam : Fin D → ℕ) (B : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) (k : ℕ) :
    Submodule ℂ (Matrix (SlotIdx lam) (SlotIdx lam) ℂ) :=
  Submodule.span ℂ {M | ∃ L : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ L, X ∈ B) ∧
    L.length ≤ k ∧ M = opWord lam L}

lemma opWord_cons {lam : Fin D → ℕ} (x : Matrix (Fin D) (Fin D) ℂ)
    (L : List (Matrix (Fin D) (Fin D) ℂ)) : opWord lam (x :: L) = dpi lam x * opWord lam L := by
  simp [opWord]

lemma Wsp_mul {lam : Fin D → ℕ} {B : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)} {k : ℕ}
    (x : Matrix (Fin D) (Fin D) ℂ) (hx : x ∈ B) (M : Matrix (SlotIdx lam) (SlotIdx lam) ℂ)
    (hM : M ∈ Wsp lam B k) : dpi lam x * M ∈ Wsp lam B (k + 1) := by
  have key : {M | ∃ L : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ L, X ∈ B) ∧ L.length ≤ k ∧
      M = opWord lam L} ⊆ ((Wsp lam B (k + 1)).comap (LinearMap.mulLeft ℂ (dpi lam x)) : Set _) := by
    rintro _ ⟨L, hL, hlen, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [← opWord_cons]
    apply Submodule.subset_span
    refine ⟨x :: L, ?_, by simp; omega, rfl⟩
    intro X hX
    rcases List.mem_cons.mp hX with h | h
    · rw [h]
      exact hx
    · exact hL X h
  exact (Submodule.span_le.mpr key) hM

lemma perm_diff {lam : Fin D → ℕ} {B : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hB : ∀ X ∈ B, ∀ Y ∈ B, X * Y - Y * X ∈ B) {L L' : List (Matrix (Fin D) (Fin D) ℂ)}
    (hp : L.Perm L') :
    (∀ X ∈ L, X ∈ B) → ∀ k, L.length ≤ k + 1 → opWord lam L - opWord lam L' ∈ Wsp lam B k := by
  induction hp with
  | nil =>
    intro _ k _
    simp
  | @cons x l₁ l₂ h ih =>
    intro hmem k hk
    rw [opWord_cons, opWord_cons, ← mul_sub]
    have hx : x ∈ B := hmem x (List.mem_cons_self ..)
    have hmem' : ∀ X ∈ l₁, X ∈ B := fun X hX => hmem X (List.mem_cons_of_mem _ hX)
    rcases k with _ | k
    · have hl : l₁ = [] := by
        have hk' : l₁.length = 0 := by simp only [List.length_cons] at hk; omega
        exact List.length_eq_zero_iff.mp hk'
      subst hl
      have hl' := List.perm_nil.mp h.symm
      subst hl'
      simp
    · exact Wsp_mul x hx _ (ih hmem' k (by simp at hk; omega))
  | swap x y l =>
    intro hmem k hk
    have hx : x ∈ B := hmem x (by simp)
    have hy : y ∈ B := hmem y (by simp)
    have hl : ∀ X ∈ l, X ∈ B := fun X hX => hmem X (by simp [hX])
    have e : opWord lam (y :: x :: l) - opWord lam (x :: y :: l) =
        opWord lam ((y * x - x * y) :: l) := by
      rw [opWord_cons, opWord_cons, opWord_cons, opWord_cons, opWord_cons, ← dpi_comm,
        sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e]
    apply Submodule.subset_span
    refine ⟨(y * x - x * y) :: l, ?_, by simp at hk ⊢; omega, rfl⟩
    intro X hX
    rcases List.mem_cons.mp hX with h | h
    · rw [h]
      exact hB y hy x hx
    · exact hl X h
  | @trans l₁ l₂ l₃ h1 h2 ih1 ih2 =>
    intro hmem k hk
    have hmem2 : ∀ X ∈ l₂, X ∈ B := fun X hX => hmem X (h1.mem_iff.mpr hX)
    have e := Submodule.add_mem _ (ih1 hmem k hk) (ih2 hmem2 k (h1.length_eq ▸ hk))
    rwa [sub_add_sub_cancel] at e

def Osp (lam : Fin D → ℕ) (B1 B2 B3 : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) (k : ℕ) :
    Submodule ℂ (Matrix (SlotIdx lam) (SlotIdx lam) ℂ) :=
  Submodule.span ℂ {M | ∃ Xs Ys Zs : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ Xs, X ∈ B1) ∧
    (∀ Y ∈ Ys, Y ∈ B2) ∧ (∀ Z ∈ Zs, Z ∈ B3) ∧ Xs.length + Ys.length + Zs.length ≤ k ∧
      M = opWord lam (Xs ++ Ys ++ Zs)}

lemma Osp_mono {lam : Fin D → ℕ} {B1 B2 B3 : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)} {k k' : ℕ}
    (h : k ≤ k') : Osp lam B1 B2 B3 k ≤ Osp lam B1 B2 B3 k' := by
  apply Submodule.span_mono
  rintro _ ⟨Xs, Ys, Zs, h1, h2, h3, hlen, rfl⟩
  exact ⟨Xs, Ys, Zs, h1, h2, h3, le_trans hlen h, rfl⟩

lemma part2_main {lam : Fin D → ℕ} {B B1 B2 B3 : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hB : ∀ X ∈ B, ∀ Y ∈ B, X * Y - Y * X ∈ B) (hsup : B = B1 ⊔ B2 ⊔ B3) :
    ∀ m, ∀ L : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ L, X ∈ B) → L.length ≤ m →
      opWord lam L ∈ Osp lam B1 B2 B3 m := by
  have h1B : ∀ X ∈ B1, X ∈ B := fun X h => by rw [hsup]; exact Submodule.mem_sup_left (Submodule.mem_sup_left h)
  have h2B : ∀ X ∈ B2, X ∈ B := fun X h => by rw [hsup]; exact Submodule.mem_sup_left (Submodule.mem_sup_right h)
  have h3B : ∀ X ∈ B3, X ∈ B := fun X h => by rw [hsup]; exact Submodule.mem_sup_right h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro L hL hlen
  have hW : ∀ k < m, Wsp lam B k ≤ Osp lam B1 B2 B3 k := by
    intro k hk
    apply Submodule.span_le.mpr
    rintro _ ⟨L', hL', hlen', rfl⟩
    exact IH k hk L' hL' hlen'
  cases L with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[], [], [], by simp, by simp, by simp, by simp, by simp⟩
  | cons b L' =>
    have hb : b ∈ B := hL b (List.mem_cons_self ..)
    have hL' : ∀ X ∈ L', X ∈ B := fun X h => hL X (List.mem_cons_of_mem _ h)
    have hm : 1 ≤ m := by simp at hlen; omega
    have h1 := IH (m - 1) (by omega) L' hL' (by simp at hlen; omega)
    rw [opWord_cons]
    rw [hsup] at hb
    obtain ⟨b12, hb12, b3, hb3, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp hb12
    have key : {M | ∃ Xs Ys Zs : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ Xs, X ∈ B1) ∧
        (∀ Y ∈ Ys, Y ∈ B2) ∧ (∀ Z ∈ Zs, Z ∈ B3) ∧ Xs.length + Ys.length + Zs.length ≤ m - 1 ∧
          M = opWord lam (Xs ++ Ys ++ Zs)} ⊆
        ((Osp lam B1 B2 B3 m).comap (LinearMap.mulLeft ℂ (dpi lam (b1 + b2 + b3))) : Set _) := by
      rintro _ ⟨Xs, Ys, Zs, hXs, hYs, hZs, hlen2, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [dpi_add, dpi_add, add_mul, add_mul]
      have hu : ∀ X ∈ Xs ++ Ys ++ Zs, X ∈ B := by
        intro X hX
        simp only [List.mem_append] at hX
        rcases hX with (h | h) | h
        · exact h1B X (hXs X h)
        · exact h2B X (hYs X h)
        · exact h3B X (hZs X h)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · apply Submodule.subset_span
        refine ⟨b1 :: Xs, Ys, Zs, ?_, hYs, hZs, by simp; omega, ?_⟩
        · intro X hX
          rcases List.mem_cons.mp hX with h | h
          · rw [h]
            exact hb1
          · exact hXs X h
        · rw [List.cons_append, List.cons_append, opWord_cons]
      · have hperm : (b2 :: (Xs ++ Ys ++ Zs)).Perm (Xs ++ (b2 :: Ys) ++ Zs) := by
          simp only [List.append_assoc, List.cons_append]
          exact List.perm_middle.symm
        have hmem : ∀ X ∈ b2 :: (Xs ++ Ys ++ Zs), X ∈ B := by
          intro X hX
          rcases List.mem_cons.mp hX with h | h
          · rw [h]
            exact h2B _ hb2
          · exact hu X h
        have hd := perm_diff (lam := lam) hB hperm hmem (Xs.length + Ys.length + Zs.length)
          (by simp; omega)
        have e : dpi lam b2 * opWord lam (Xs ++ Ys ++ Zs) = opWord lam (Xs ++ (b2 :: Ys) ++ Zs) +
            (opWord lam (b2 :: (Xs ++ Ys ++ Zs)) - opWord lam (Xs ++ (b2 :: Ys) ++ Zs)) := by
          rw [opWord_cons]
          abel
        rw [e]
        apply Submodule.add_mem
        · apply Submodule.subset_span
          refine ⟨Xs, b2 :: Ys, Zs, hXs, ?_, hZs, by simp; omega, rfl⟩
          intro X hX
          rcases List.mem_cons.mp hX with h | h
          · rw [h]
            exact hb2
          · exact hYs X h
        · exact Osp_mono (by omega) (hW _ (by omega) hd)
      · have hperm : (b3 :: (Xs ++ Ys ++ Zs)).Perm (Xs ++ Ys ++ (b3 :: Zs)) :=
          List.perm_middle.symm
        have hmem : ∀ X ∈ b3 :: (Xs ++ Ys ++ Zs), X ∈ B := by
          intro X hX
          rcases List.mem_cons.mp hX with h | h
          · rw [h]
            exact h3B _ hb3
          · exact hu X h
        have hd := perm_diff (lam := lam) hB hperm hmem (Xs.length + Ys.length + Zs.length)
          (by simp; omega)
        have e : dpi lam b3 * opWord lam (Xs ++ Ys ++ Zs) = opWord lam (Xs ++ Ys ++ (b3 :: Zs)) +
            (opWord lam (b3 :: (Xs ++ Ys ++ Zs)) - opWord lam (Xs ++ Ys ++ (b3 :: Zs))) := by
          rw [opWord_cons]
          abel
        rw [e]
        apply Submodule.add_mem
        · apply Submodule.subset_span
          refine ⟨Xs, Ys, b3 :: Zs, hXs, hYs, ?_, by simp; omega, rfl⟩
          intro X hX
          rcases List.mem_cons.mp hX with h | h
          · rw [h]
            exact hb3
          · exact hZs X h
        · exact Osp_mono (by omega) (hW _ (by omega) hd)
    exact (Submodule.span_le.mpr key) h1


lemma opWord_append {lam : Fin D → ℕ} (L1 L2 : List (Matrix (Fin D) (Fin D) ℂ)) :
    opWord lam (L1 ++ L2) = opWord lam L1 * opWord lam L2 := by
  simp [opWord, List.prod_append]

lemma opWord_flatten {lam : Fin D → ℕ} :
    ∀ Ls : List (List (Matrix (Fin D) (Fin D) ℂ)), opWord lam Ls.flatten = (Ls.map (opWord lam)).prod
  | [] => by simp [opWord]
  | l :: Ls => by
    rw [List.flatten_cons, opWord_append, opWord_flatten Ls, List.map_cons, List.prod_cons]

lemma opWord_replicate {lam : Fin D → ℕ} (n : ℕ) (a : Matrix (Fin D) (Fin D) ℂ) :
    opWord lam (List.replicate n a) = dpi lam a ^ n := by
  simp [opWord, List.map_replicate, List.prod_replicate]

/-- the sorted word `y_0^{k_0} ⋯ y_{A-1}^{k_{A-1}}` -/
def sortedW {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (k : Fin A → ℕ) :
    List (Matrix (Fin D) (Fin D) ℂ) :=
  (List.ofFn fun t => List.replicate (k t) (y t)).flatten

lemma opWord_sortedW {lam : Fin D → ℕ} {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ)
    (k : Fin A → ℕ) :
    opWord lam (sortedW y k) = (List.ofFn fun t => dpi lam (y t) ^ (k t)).prod := by
  unfold sortedW
  rw [opWord_flatten, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext t
  simp [opWord_replicate]

lemma length_sortedW {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (k : Fin A → ℕ) :
    (sortedW y k).length = ∑ t, k t := by
  unfold sortedW
  rw [List.length_flatten, List.map_ofFn]
  simp [List.sum_ofFn]

lemma mem_sortedW {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (k : Fin A → ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) (hX : X ∈ sortedW y k) : ∃ t, X = y t := by
  unfold sortedW at hX
  rw [List.mem_flatten] at hX
  obtain ⟨l, hl, hXl⟩ := hX
  rw [List.mem_ofFn] at hl
  obtain ⟨t, rfl⟩ := hl
  exact ⟨t, (List.eq_of_mem_replicate hXl)⟩

lemma count_sortedW {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (k : Fin A → ℕ)
    (a : Matrix (Fin D) (Fin D) ℂ) :
    (sortedW y k).count a = ∑ t, (if y t = a then k t else 0) := by
  classical
  unfold sortedW
  rw [List.count_flatten, List.map_ofFn]
  rw [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro t _
  simp [List.count_replicate]

lemma perm_sortedW {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (k : Fin A → ℕ) (s : Fin A) :
    (y s :: sortedW y k).Perm (sortedW y (k + Pi.single s 1)) := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_cons, count_sortedW, count_sortedW]
  simp only [Pi.add_apply, Pi.single_apply]
  have e : ∀ t, (if y t = a then k t + (if t = s then 1 else 0) else 0) =
      (if y t = a then k t else 0) + (if t = s then (if y t = a then 1 else 0) else 0) := by
    intro t
    by_cases h2 : t = s
    · subst h2
      by_cases h1 : y t = a <;> simp [h1]
    · simp [h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : y s = a <;> simp [h]

def NMsp (lam : Fin D → ℕ) {A : ℕ} (y : Fin A → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) :
    Submodule ℂ (Matrix (SlotIdx lam) (SlotIdx lam) ℂ) :=
  Submodule.span ℂ {M | ∃ k : Fin A → ℕ, ∑ t, k t ≤ m ∧ M = opWord lam (sortedW y k)}

lemma NMsp_mono {lam : Fin D → ℕ} {A : ℕ} {y : Fin A → Matrix (Fin D) (Fin D) ℂ} {m m' : ℕ}
    (h : m ≤ m') : NMsp lam y m ≤ NMsp lam y m' := by
  apply Submodule.span_mono
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, le_trans hk h, rfl⟩

lemma part1_main {lam : Fin D → ℕ} {B : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hB : ∀ X ∈ B, ∀ Y ∈ B, X * Y - Y * X ∈ B) {A : ℕ} (Y : Module.Basis (Fin A) ℂ B) :
    ∀ m, ∀ L : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ L, X ∈ B) → L.length ≤ m →
      opWord lam L ∈ NMsp lam (fun t => (Y t : Matrix (Fin D) (Fin D) ℂ)) m := by
  set y : Fin A → Matrix (Fin D) (Fin D) ℂ := fun t => (Y t : Matrix (Fin D) (Fin D) ℂ) with hy
  have hyB : ∀ t, y t ∈ B := fun t => (Y t).2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro L hL hlen
  have hW : ∀ k < m, Wsp lam B k ≤ NMsp lam y k := by
    intro k hk
    apply Submodule.span_le.mpr
    rintro _ ⟨L', hL', hlen', rfl⟩
    exact IH k hk L' hL' hlen'
  cases L with
  | nil =>
    apply Submodule.subset_span
    refine ⟨0, by simp, ?_⟩
    simp [sortedW, opWord]
  | cons b L' =>
    have hb : b ∈ B := hL b (List.mem_cons_self ..)
    have hL' : ∀ X ∈ L', X ∈ B := fun X h => hL X (List.mem_cons_of_mem _ h)
    have hm : 1 ≤ m := by simp at hlen; omega
    have h1 := IH (m - 1) (by omega) L' hL' (by simp at hlen; omega)
    rw [opWord_cons]
    have hbexp : b = ∑ s, (Y.repr ⟨b, hb⟩ s) • y s := by
      have := Y.sum_repr ⟨b, hb⟩
      have h2 := congrArg (fun z : B => (z : Matrix (Fin D) (Fin D) ℂ)) this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      exact h2.symm
    have key : {M | ∃ k : Fin A → ℕ, ∑ t, k t ≤ m - 1 ∧ M = opWord lam (sortedW y k)} ⊆
        ((NMsp lam y m).comap (LinearMap.mulLeft ℂ (dpi lam b)) : Set _) := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [hbexp, dpi_sum, Finset.sum_mul]
      apply Submodule.sum_mem
      intro s _
      rw [dpi_smul, Matrix.smul_mul]
      apply Submodule.smul_mem
      have hperm := perm_sortedW y k s
      have hmem : ∀ X ∈ y s :: sortedW y k, X ∈ B := by
        intro X hX
        rcases List.mem_cons.mp hX with h | h
        · rw [h]
          exact hyB s
        · obtain ⟨t, rfl⟩ := mem_sortedW y k X h
          exact hyB t
      have hd := perm_diff (lam := lam) hB hperm hmem (∑ t, k t) (by simp [length_sortedW])
      have e : dpi lam (y s) * opWord lam (sortedW y k) = opWord lam (sortedW y (k + Pi.single s 1)) +
          (opWord lam (y s :: sortedW y k) - opWord lam (sortedW y (k + Pi.single s 1))) := by
        rw [opWord_cons]
        abel
      rw [e]
      apply Submodule.add_mem
      · apply Submodule.subset_span
        refine ⟨k + Pi.single s 1, ?_, rfl⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        omega
      · exact NMsp_mono (by omega) (hW _ (by omega) hd)
    exact (Submodule.span_le.mpr key) h1

abbrev SlotIdx' (lam : Fin D → ℕ) : Type := SlotIdx lam

end J1Aux

theorem solution {D n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    (∀ (𝔞 : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, X * Y - Y * X ∈ 𝔞) →
      ∀ (A : ℕ) (Y : Module.Basis (Fin A) ℂ 𝔞) (m : ℕ) (X : Fin m → 𝔞),
      ∃ c : (Fin A → Fin (m + 1)) → ℂ, ∀ v ∈ Hlam lam,
        opWord lam (List.ofFn fun i => (X i : Matrix (Fin D) (Fin D) ℂ)) *ᵥ v =
          ∑ k : Fin A → Fin (m + 1), if ∑ t, (k t : ℕ) ≤ m then
            c k • ((List.ofFn fun t => dpi lam (Y t : Matrix (Fin D) (Fin D) ℂ) ^ (k t : ℕ)).prod *ᵥ v) else 0) ∧
    (∀ (𝔟 𝔟₁ 𝔟₂ 𝔟₃ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ 𝔟, ∀ Y ∈ 𝔟, X * Y - Y * X ∈ 𝔟) →
      𝔟 = 𝔟₁ ⊔ 𝔟₂ ⊔ 𝔟₃ → Disjoint 𝔟₁ (𝔟₂ ⊔ 𝔟₃) → Disjoint 𝔟₂ 𝔟₃ →
      ∀ (Ls : List (Matrix (Fin D) (Fin D) ℂ)), (∀ L ∈ Ls, L ∈ 𝔟) → ∀ v ∈ Hlam lam,
        opWord lam Ls *ᵥ v ∈ Submodule.span ℂ {w | ∃ Xs Ys Zs : List (Matrix (Fin D) (Fin D) ℂ),
          (∀ X ∈ Xs, X ∈ 𝔟₁) ∧ (∀ Y ∈ Ys, Y ∈ 𝔟₂) ∧ (∀ Z ∈ Zs, Z ∈ 𝔟₃) ∧
          Xs.length + Ys.length + Zs.length ≤ Ls.length ∧ w = opWord lam (Xs ++ Ys ++ Zs) *ᵥ v}) := by 
  refine ⟨?_, ?_⟩
  · intro B hB A Y m X
    have hmain := J1Aux.part1_main (lam := lam) hB Y m
      (List.ofFn fun i => (X i : Matrix (Fin D) (Fin D) ℂ))
      (by
        intro Z hZ
        rw [List.mem_ofFn] at hZ
        obtain ⟨i, rfl⟩ := hZ
        exact (X i).2)
      (by simp)
    let f : (Fin A → Fin (m + 1)) → Matrix (J1Aux.SlotIdx' lam) (J1Aux.SlotIdx' lam) ℂ := fun k =>
      if ∑ t, (k t : ℕ) ≤ m then
        (List.ofFn fun t => dpi lam (Y t : Matrix (Fin D) (Fin D) ℂ) ^ (k t : ℕ)).prod else 0
    have hle : J1Aux.NMsp lam (fun t => (Y t : Matrix (Fin D) (Fin D) ℂ)) m ≤
        Submodule.span ℂ (Set.range f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      have hkt : ∀ t, k t < m + 1 := fun t => by
        have := Finset.single_le_sum (fun t _ => Nat.zero_le (k t)) (Finset.mem_univ t)
        omega
      apply Submodule.subset_span
      refine ⟨fun t => ⟨k t, hkt t⟩, ?_⟩
      simp only [f]
      rw [if_pos (by simpa using hk), J1Aux.opWord_sortedW]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hle hmain)
    refine ⟨c, fun v _ => ?_⟩
    rw [← hc, Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_mulVec]
    simp only [f]
    split_ifs <;> simp
  · intro B B1 B2 B3 hB hsup _ _ Ls hLs v _
    have hmain := J1Aux.part2_main (lam := lam) hB hsup Ls.length Ls hLs le_rfl
    let ev : Matrix (J1Aux.SlotIdx' lam) (J1Aux.SlotIdx' lam) ℂ →ₗ[ℂ] (J1Aux.SlotIdx' lam → ℂ) :=
      { toFun := fun M => M *ᵥ v
        map_add' := fun M N => Matrix.add_mulVec M N v
        map_smul' := fun c M => by simp [Matrix.smul_mulVec] }
    have key : {M | ∃ Xs Ys Zs : List (Matrix (Fin D) (Fin D) ℂ), (∀ X ∈ Xs, X ∈ B1) ∧
        (∀ Y ∈ Ys, Y ∈ B2) ∧ (∀ Z ∈ Zs, Z ∈ B3) ∧ Xs.length + Ys.length + Zs.length ≤ Ls.length ∧
          M = opWord lam (Xs ++ Ys ++ Zs)} ⊆
        ((Submodule.span ℂ {w | ∃ Xs Ys Zs : List (Matrix (Fin D) (Fin D) ℂ),
          (∀ X ∈ Xs, X ∈ B1) ∧ (∀ Y ∈ Ys, Y ∈ B2) ∧ (∀ Z ∈ Zs, Z ∈ B3) ∧
          Xs.length + Ys.length + Zs.length ≤ Ls.length ∧
            w = opWord lam (Xs ++ Ys ++ Zs) *ᵥ v}).comap ev : Set _) := by
      rintro _ ⟨Xs, Ys, Zs, h1, h2, h3, hlen, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      apply Submodule.subset_span
      exact ⟨Xs, Ys, Zs, h1, h2, h3, hlen, rfl⟩
    exact (Submodule.span_le.mpr key) hmain
