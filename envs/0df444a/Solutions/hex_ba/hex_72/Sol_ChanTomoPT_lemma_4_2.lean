-- Prove2me | solution 1 for ChanTomoPT.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:05.89131+00:00
-- url     : https://prove2.me/submissions/6e3ef0c1-2abb-4423-8525-6a18519928d9

import Mathlib
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Matrix MeasureTheory
open scoped ComplexOrder
open ChanTomoPT

namespace CT42

open scoped MatrixOrder in
lemma psd_gram {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, by rw [hB, star_eq_conjTranspose]⟩

/-- The `n`-fold tensor product of matrices, indexed by tuples. -/
def tprod {ι : Type} {n : ℕ} (A : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma tprod_psd {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Fin n → Matrix ι ι ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (tprod A).PosSemidef := by
  choose B hB using fun i => psd_gram (A i) (hA i)
  set C : Matrix (Fin n → ι) (Fin n → ι) ℂ := Matrix.of fun z x => ∏ i, B i (z i) (x i) with hC
  have : tprod A = Cᴴ * C := by
    ext x y
    have e1 : ∏ i, A i (x i) (y i) = ∏ i, ∑ z, star (B i z (x i)) * B i z (y i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hB i, mul_apply]
      simp only [conjTranspose_apply]
    have e2 : ∏ i, ∑ z, star (B i z (x i)) * B i z (y i) =
        ∑ j : Fin n → ι, ∏ i, star (B i (j i) (x i)) * B i (j i) (y i) :=
      Fintype.prod_sum (fun i z => star (B i z (x i)) * B i z (y i))
    simp only [tprod, of_apply, mul_apply, conjTranspose_apply, hC, star_prod]
    rw [e1, e2]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib]
  rw [this]
  exact posSemidef_conjTranspose_mul_self C

lemma psd_sum {ι : Type} [Fintype ι] {α : Type} (s : Finset α) (A : α → Matrix ι ι ℂ)
    (h : ∀ a ∈ s, (A a).PosSemidef) : (∑ a ∈ s, A a).PosSemidef :=
  posSemidef_sum s h

/-- `tprod (A + B) = Σ_T tprod (A on T, B off T)`. -/
lemma tprod_add {ι : Type} {n : ℕ} (A B : Fin n → Matrix ι ι ℂ) :
    tprod (fun i => A i + B i) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, tprod (fun i => if i ∈ T then A i else B i) := by
  ext x y
  simp only [tprod, of_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos hi]
  · rw [Finset.compl_eq_univ_sdiff]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_sdiff] at hi
    rw [if_neg hi.2]

lemma tprod_sub_psd {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (P K : Fin n → Matrix ι ι ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hK : ∀ i, (K i).PosSemidef) :
    (tprod (fun i => P i + K i) - tprod P).PosSemidef := by
  rw [show (fun i => P i + K i) = (fun i => K i + P i) from by funext i; rw [add_comm], tprod_add]
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
  have h0 : tprod (fun i => if i ∈ (∅ : Finset (Fin n)) then K i else P i) = tprod P := by
    simp only [Finset.notMem_empty, if_false]
  rw [h0, add_sub_cancel_right]
  apply psd_sum
  intro T _
  apply tprod_psd
  intro i
  split_ifs
  · exact hK i
  · exact hP i

end CT42

namespace CT42

open scoped Kronecker

variable {d D : ℕ}

def E0 (hD : 0 < D) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun j => if j = ⟨0, hD⟩ then 1 else 0

lemma E0_psd (hD : 0 < D) : (E0 hD).PosSemidef := by
  unfold E0
  apply PosSemidef.diagonal
  intro j
  simp only [Pi.zero_apply]
  split_ifs <;> norm_num

def vecM (M : Matrix (Fin D) (Fin d) ℂ) : Fin d × Fin D → ℂ := fun z => M z.2 z.1

def Pm (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  outerVec (vecM M)

def Km (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  (1 - Mᴴ * M)ᵀ ⊗ₖ E0 hD

def Cm (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ :=
  Pm M + Km hD M

lemma Pm_psd (M : Matrix (Fin D) (Fin d) ℂ) : (Pm M).PosSemidef := by
  have : Pm M = vecMulVec (vecM M) (star (vecM M)) := by
    ext z z'
    simp [Pm, outerVec, vecMulVec_apply]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

lemma Km_psd (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (hM : (1 - Mᴴ * M).PosSemidef) :
    (Km hD M).PosSemidef :=
  hM.transpose.kronecker (E0_psd hD)

lemma Cm_psd (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (hM : (1 - Mᴴ * M).PosSemidef) :
    (Cm hD M).PosSemidef :=
  (Pm_psd M).add (Km_psd hD M hM)

lemma Cm_trace (hD : 0 < D) (M : Matrix (Fin D) (Fin d) ℂ) (u u' : Fin d) :
    ∑ v : Fin D, Cm hD M (u, v) (u', v) = if u = u' then 1 else 0 := by
  have hP : ∀ v : Fin D, Pm M (u, v) (u', v) = M v u * star (M v u') := fun v => rfl
  have hK : ∀ v : Fin D, Km hD M (u, v) (u', v) =
      (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u * (if v = ⟨0, hD⟩ then 1 else 0) := by
    intro v
    simp only [Km, kronecker_apply, transpose_apply, E0, diagonal_apply_eq]
  have h1 : ∑ v : Fin D, M v u * star (M v u') = (Mᴴ * M) u' u := by
    rw [mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [conjTranspose_apply, mul_comm]
  have h2 : ∑ v : Fin D, (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u *
      (if v = ⟨0, hD⟩ then (1 : ℂ) else 0) = (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u := by
    rw [Finset.sum_eq_single ⟨0, hD⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : ∑ v : Fin D, Cm hD M (u, v) (u', v) =
      ∑ v : Fin D, M v u * star (M v u') + ∑ v : Fin D, (1 - Mᴴ * M : Matrix (Fin d) (Fin d) ℂ) u' u *
        (if v = ⟨0, hD⟩ then (1 : ℂ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Cm, Matrix.add_apply, hP, hK]
  rw [this, h1, h2, Matrix.sub_apply, Matrix.one_apply]
  by_cases h : u = u'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; ring

/-- A product of slot matrices with partial trace `I` is a deterministic comb. -/
lemma tprod_detComb (hD : 0 < D) (n : ℕ) (C : ℕ → Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (htr : ∀ j u u', ∑ v : Fin D, C j (u, v) (u', v) = if u = u' then 1 else 0) :
    IsDetComb (fun _ => d) (fun _ => D) n (tprod (fun j : Fin n => C j.val)) := by
  refine ⟨tprod_psd _ (fun j => hC j.val), fun k => tprod (fun j : Fin k => C j.val), rfl, ?_, ?_⟩
  · ext x y
    simp only [tprod, of_apply, Finset.univ_eq_empty, Finset.prod_empty, one_apply]
    rw [if_pos (Subsingleton.elim x y)]
  · intro k hk p p' u u'
    simp only [tprod, of_apply]
    have e : ∀ v : Fin D, (∏ j : Fin (k + 1), C j.val
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v) j)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v) j)) =
        (∏ j : Fin k, C j.val (p j) (p' j)) * C k (u, v) (u', v) := by
      intro v
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp only [e]
    rw [← Finset.mul_sum, htr k u u', mul_comm]

lemma outer_prod {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin d) ℂ) :
    outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M i (x i).2 (x i).1) = tprod (fun i => Pm (M i)) := by
  ext x y
  simp only [outerVec, tprod, Pm, vecM, of_apply, star_prod, ← Finset.prod_mul_distrib]

/-- Part 1: a product of contractions is a probabilistic comb. -/
lemma probComb_prod (hD : 0 < D) {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ i, (1 - (M i)ᴴ * M i).PosSemidef) :
    IsProbComb (fun _ => d) (fun _ => D) n
      (outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M i (x i).2 (x i).1)) := by
  rw [outer_prod]
  set Mf : ℕ → Matrix (Fin D) (Fin d) ℂ := fun j => if h : j < n then M ⟨j, h⟩ else 0 with hMf
  have hMf_c : ∀ j, (1 - (Mf j)ᴴ * Mf j).PosSemidef := by
    intro j
    simp only [hMf]
    split_ifs with h
    · exact hM _
    · simp only [conjTranspose_zero, Matrix.mul_zero, sub_zero]; exact PosSemidef.one
  have hY : tprod (fun j : Fin n => Cm hD (Mf j.val)) = tprod (fun i => Pm (M i) + Km hD (M i)) := by
    congr 1
    funext j
    simp only [hMf, dif_pos j.isLt, Fin.eta, Cm]
  refine ⟨tprod_psd _ (fun i => Pm_psd _), tprod (fun j : Fin n => Cm hD (Mf j.val)),
    tprod_detComb hD n (fun j => Cm hD (Mf j)) (fun j => Cm_psd hD _ (hMf_c j))
      (fun j u u' => Cm_trace hD _ u u'), ?_⟩
  rw [hY]
  exact tprod_sub_psd _ _ (fun i => Pm_psd _) (fun i => Km_psd hD _ (hM i))

end CT42

namespace CT42

variable {d D : ℕ}

lemma diag_contr (hdD : d ≤ D) (M : Matrix (Fin D) (Fin d) ℂ) (c : Fin d → ℂ)
    (hM : ∀ b a, M b a = if (b : ℕ) = a then c a else 0) (hc : ∀ a, Complex.normSq (c a) ≤ 1) :
    (1 - Mᴴ * M).PosSemidef := by
  have hMM : Mᴴ * M = Matrix.diagonal (fun a => (Complex.normSq (c a) : ℂ)) := by
    ext a a'
    rw [mul_apply, diagonal_apply]
    rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin D)]
    · simp only [conjTranspose_apply, hM, if_true]
      by_cases h : a = a'
      · subst h
        rw [if_pos rfl, if_pos rfl, Complex.normSq_eq_conj_mul_self]
        rfl
      · have h' : (a : ℕ) ≠ a' := fun hh => h (Fin.ext hh)
        rw [if_neg h', if_neg h, mul_zero]
    · intro b _ hb
      simp only [conjTranspose_apply, hM]
      have : (b : ℕ) ≠ a := fun hh => hb (Fin.ext hh)
      rw [if_neg this, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hMM, ← diagonal_one, diagonal_sub]
  apply PosSemidef.diagonal
  intro a
  simp only [Pi.zero_apply]
  rw [show (1 : ℂ) - (Complex.normSq (c a) : ℂ) = ((1 - Complex.normSq (c a) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (by linarith [hc a])

lemma V0I_contr (hdD : d ≤ D) (ε : ℝ) (hε : ε ^ 2 ≤ 1) : (1 - (V0I d D ε)ᴴ * V0I d D ε).PosSemidef := by
  apply diag_contr hdD _ (fun a => if (a : ℕ) < dPrime d then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1)
  · intro b a; simp only [V0I, of_apply]
  · intro a
    split_ifs
    · rw [Complex.normSq_ofReal]
      have h1 := Real.sqrt_nonneg (1 - ε ^ 2)
      have h2 : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      nlinarith
    · simp

lemma DeltaI_contr (hdD : d ≤ D) : (1 - (DeltaI d D)ᴴ * DeltaI d D).PosSemidef := by
  apply diag_contr hdD _ (fun a => if (a : ℕ) < d / 2 then Complex.I else
    if (a : ℕ) < dPrime d then -Complex.I else 0)
  · intro b a; simp only [DeltaI, of_apply]
  · intro a
    split_ifs <;> simp

lemma sum_fin_lt (k m : ℕ) (hk : k ≤ m) (f : Fin m → ℂ) (hf : ∀ c : Fin m, k ≤ c.val → f c = 0) :
    ∑ c : Fin m, f c = ∑ c : Fin k, f ⟨c.val, by omega⟩ := by
  set F : ℕ → ℂ := fun c => if h : c < m then f ⟨c, h⟩ else 0 with hF
  have e1 : ∑ c : Fin m, f c = ∑ c : Fin m, F c.val := by
    apply Finset.sum_congr rfl; intro c _; simp only [hF, dif_pos c.isLt]
  have e2 : ∑ c : Fin k, f ⟨c.val, by omega⟩ = ∑ c : Fin k, F c.val := by
    apply Finset.sum_congr rfl; intro c _; simp only [hF, dif_pos (show c.val < m by omega)]
  rw [e1, e2, Fin.sum_univ_eq_sum_range F m, Fin.sum_univ_eq_sum_range F k]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
  intro c hc hck
  rw [Finset.mem_range] at hc hck
  simp only [hF, dif_pos hc]
  exact hf ⟨c, hc⟩ (by simp only; omega)

lemma embFirst_iso (k m : ℕ) (hk : k ≤ m) (U : Matrix (Fin k) (Fin k) ℂ) (hU : Uᴴ * U = 1) :
    (embFirst m U)ᴴ * embFirst m U = 1 := by
  ext b b'
  rw [mul_apply, one_apply]
  simp only [conjTranspose_apply, embFirst, of_apply]
  by_cases hb : (b : ℕ) < k <;> by_cases hb' : (b' : ℕ) < k
  · rw [sum_fin_lt k m hk]
    · have : ∀ c : Fin k, (star (if h : ((⟨c.val, by omega⟩ : Fin m) : ℕ) < k ∧ (b : ℕ) < k then
          U ⟨_, h.1⟩ ⟨_, h.2⟩ else if (⟨c.val, by omega⟩ : Fin m) = b then 1 else 0) *
          if h : ((⟨c.val, by omega⟩ : Fin m) : ℕ) < k ∧ (b' : ℕ) < k then U ⟨_, h.1⟩ ⟨_, h.2⟩
            else if (⟨c.val, by omega⟩ : Fin m) = b' then 1 else 0) =
          star (U c ⟨b, hb⟩) * U c ⟨b', hb'⟩ := by
        intro c
        rw [dif_pos ⟨c.isLt, hb⟩, dif_pos ⟨c.isLt, hb'⟩]
      simp only [this]
      have h1 := congrFun (congrFun hU ⟨b, hb⟩) ⟨b', hb'⟩
      rw [mul_apply, one_apply] at h1
      simp only [conjTranspose_apply] at h1
      rw [h1]
      by_cases hbb : b = b'
      · subst hbb; simp
      · have : (⟨b, hb⟩ : Fin k) ≠ ⟨b', hb'⟩ := fun h => hbb (Fin.ext (by simpa using congrArg Fin.val h))
        rw [if_neg this, if_neg hbb]
    · intro c hc
      have h1 : ¬ ((c : ℕ) < k ∧ (b : ℕ) < k) := fun h => by omega
      rw [dif_neg h1]
      have h2 : c ≠ b := fun h => by subst h; omega
      rw [if_neg h2, star_zero, zero_mul]
  · have hbb : b ≠ b' := fun h => by subst h; exact hb' hb
    rw [if_neg hbb]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : (c : ℕ) < k
    · have h1 : ¬ ((c : ℕ) < k ∧ (b' : ℕ) < k) := fun h => hb' h.2
      rw [dif_neg h1]
      have h2 : c ≠ b' := fun h => by subst h; exact hb' hc
      rw [if_neg h2, mul_zero]
    · have h1 : ¬ ((c : ℕ) < k ∧ (b : ℕ) < k) := fun h => hc h.1
      rw [dif_neg h1]
      have h2 : c ≠ b := fun h => by subst h; exact hc hb
      rw [if_neg h2, star_zero, zero_mul]
  · have hbb : b ≠ b' := fun h => by subst h; exact hb hb'
    rw [if_neg hbb]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : (c : ℕ) < k
    · have h1 : ¬ ((c : ℕ) < k ∧ (b : ℕ) < k) := fun h => hb h.2
      rw [dif_neg h1]
      have h2 : c ≠ b := fun h => by subst h; exact hb hc
      rw [if_neg h2, star_zero, zero_mul]
    · have h1 : ¬ ((c : ℕ) < k ∧ (b' : ℕ) < k) := fun h => hc h.1
      rw [dif_neg h1]
      have h2 : c ≠ b' := fun h => by subst h; exact hc hb'
      rw [if_neg h2, mul_zero]
  · have : ∀ c : Fin m, (star (if h : (c : ℕ) < k ∧ (b : ℕ) < k then U ⟨_, h.1⟩ ⟨_, h.2⟩
        else if c = b then 1 else 0) *
        if h : (c : ℕ) < k ∧ (b' : ℕ) < k then U ⟨_, h.1⟩ ⟨_, h.2⟩ else if c = b' then 1 else 0) =
        if c = b ∧ c = b' then 1 else 0 := by
      intro c
      rw [dif_neg (fun h => hb h.2), dif_neg (fun h => hb' h.2)]
      by_cases h1 : c = b <;> by_cases h2 : c = b' <;> simp [h1, h2]
    simp only [this]
    by_cases hbb : b = b'
    · subst hbb
      rw [if_pos rfl, Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hbb]
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hbb (h1 ▸ h2)

lemma conj_contr (hdD : d ≤ D) (k : ℕ) (hkd : k ≤ d) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) (M : Matrix (Fin D) (Fin d) ℂ)
    (hM : (1 - Mᴴ * M).PosSemidef) :
    (1 - (embFirst D U * M * (embFirst d U)ᴴ)ᴴ * (embFirst D U * M * (embFirst d U)ᴴ)).PosSemidef := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hD := embFirst_iso k D (le_trans hkd hdD) U hUU
  have hd := embFirst_iso k d hkd U hUU
  have hd' : embFirst d U * (embFirst d U)ᴴ = 1 := mul_eq_one_comm.mp hd
  have : (1 : Matrix (Fin d) (Fin d) ℂ) -
      (embFirst D U * M * (embFirst d U)ᴴ)ᴴ * (embFirst D U * M * (embFirst d U)ᴴ) =
      embFirst d U * (1 - Mᴴ * M) * (embFirst d U)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [hd']
    congr 1
    rw [← Matrix.mul_assoc (embFirst D U)ᴴ, hD, Matrix.one_mul]
  rw [this]
  exact hM.mul_mul_conjTranspose_same _

end CT42

namespace CT42

open scoped Kronecker

variable {d D : ℕ}

lemma integrable_of_cont {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℂ) (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => hC x (Set.mem_univ x)))

lemma integral_psd {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type} [Fintype ι]
    [DecidableEq ι] (Q : Ω → Matrix ι ι ℂ) (hQ : ∀ ω, (Q ω).PosSemidef)
    (hint : ∀ i j, Integrable (fun ω => Q ω i j) μ) :
    (Matrix.of fun i j => ∫ ω, Q ω i j ∂μ).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, of_apply]
    rw [show star (∫ ω, Q ω j i ∂μ) = (starRingEnd ℂ) (∫ ω, Q ω j i ∂μ) from rfl, ← integral_conj]
    congr 1
    ext ω
    have := congrFun (congrFun (hQ ω).isHermitian i) j
    rw [conjTranspose_apply] at this
    exact this
  · intro v
    have hint2 : ∀ i j, Integrable (fun ω => star (v i) * (Q ω i j * v j)) μ :=
      fun i j => ((hint i j).mul_const _).const_mul _
    have e : star v ⬝ᵥ ((Matrix.of fun i j => ∫ ω, Q ω i j ∂μ) *ᵥ v) =
        ∫ ω, star v ⬝ᵥ (Q ω *ᵥ v) ∂μ := by
      simp only [dotProduct, mulVec, of_apply, Pi.star_apply]
      have h1 : (fun ω => ∑ i, star (v i) * ∑ j, Q ω i j * v j) =
          fun ω => ∑ i, ∑ j, star (v i) * (Q ω i j * v j) := by
        funext ω; simp only [Finset.mul_sum]
      rw [h1, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint2 i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hint2 i j), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_mul_const]
    rw [e]
    have hnn : ∀ ω, 0 ≤ star v ⬝ᵥ (Q ω *ᵥ v) := fun ω => (hQ ω).dotProduct_mulVec_nonneg v
    have hre : ∀ ω, star v ⬝ᵥ (Q ω *ᵥ v) = ((star v ⬝ᵥ (Q ω *ᵥ v)).re : ℂ) := by
      intro ω
      have := hnn ω
      rw [Complex.nonneg_iff] at this
      apply Complex.ext
      · simp
      · simp [← this.2]
    have hfun : (fun ω => star v ⬝ᵥ (Q ω *ᵥ v)) = fun ω => ((star v ⬝ᵥ (Q ω *ᵥ v)).re : ℂ) :=
      funext hre
    rw [hfun, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg (fun ω => (Complex.nonneg_iff.mp (hnn ω)).1))

lemma tprod_zero {ι : Type} (C : ℕ → Matrix ι ι ℂ) :
    tprod (fun j : Fin 0 => C j.val) = 1 := by
  ext x y
  simp only [tprod, of_apply, Finset.univ_eq_empty, Finset.prod_empty, one_apply]
  rw [if_pos (Subsingleton.elim x y)]

lemma tprod_step (k : ℕ) (C : ℕ → Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ)
    (htr : ∀ u u', ∑ v : Fin D, C k (u, v) (u', v) = if u = u' then 1 else 0)
    (p p' : CombIdx (fun _ => d) (fun _ => D) k) (u u' : Fin d) :
    ∑ v : Fin D, tprod (fun j : Fin (k + 1) => C j.val)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v))
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v)) =
      (if u = u' then 1 else 0) * tprod (fun j : Fin k => C j.val) p p' := by
  simp only [tprod, of_apply]
  have e : ∀ v : Fin D, (∏ j : Fin (k + 1), C j.val
      (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v) j)
      (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v) j)) =
      (∏ j : Fin k, C j.val (p j) (p' j)) * C k (u, v) (u', v) := by
    intro v
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  simp only [e]
  rw [← Finset.mul_sum, htr u u', mul_comm]

lemma Pm_cont {Ω : Type} [TopologicalSpace Ω] (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Pm (M ω) z z' := by
  simp only [Pm, outerVec, vecM, of_apply]
  exact (hM _ _).mul ((hM _ _).star)

lemma Km_cont {Ω : Type} [TopologicalSpace Ω] (hD : 0 < D) (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Km hD (M ω) z z' := by
  have e : ∀ ω, Km hD (M ω) z z' = ((1 : Matrix (Fin d) (Fin d) ℂ) z'.1 z.1 -
      ∑ b, star (M ω b z'.1) * M ω b z.1) * E0 hD z.2 z'.2 := by
    intro ω
    simp only [Km, kroneckerMap_apply, transpose_apply, Matrix.sub_apply, mul_apply,
      conjTranspose_apply]
  simp only [e]
  exact (continuous_const.sub (continuous_finset_sum _
    (fun b _ => ((hM _ _).star).mul (hM _ _)))).mul continuous_const

lemma Cm_cont {Ω : Type} [TopologicalSpace Ω] (hD : 0 < D) (M : Ω → Matrix (Fin D) (Fin d) ℂ)
    (hM : ∀ b a, Continuous fun ω => M ω b a) (z z' : Fin d × Fin D) :
    Continuous fun ω => Cm hD (M ω) z z' := by
  simp only [Cm, Matrix.add_apply]
  exact (Pm_cont M hM z z').add (Km_cont hD M hM z z')

lemma tprod_cont {Ω : Type} [TopologicalSpace Ω] {ι : Type} {k : ℕ} (A : Ω → Fin k → Matrix ι ι ℂ)
    (hA : ∀ j z z', Continuous fun ω => A ω j z z') (x y : Fin k → ι) :
    Continuous fun ω => tprod (A ω) x y := by
  simp only [tprod, of_apply]
  exact continuous_finset_prod _ (fun j _ => hA j _ _)

theorem probComb_avg {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hD : 0 < D) {n : ℕ}
    (M : Ω → Fin n → Matrix (Fin D) (Fin d) ℂ) (hMc : ∀ i b a, Continuous fun ω => M ω i b a)
    (hM : ∀ ω i, (1 - (M ω i)ᴴ * M ω i).PosSemidef) :
    IsProbComb (fun _ => d) (fun _ => D) n (Matrix.of fun x y => ∫ ω,
      outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M ω i (x i).2 (x i).1) x y ∂μ) := by
  set Mf : Ω → ℕ → Matrix (Fin D) (Fin d) ℂ := fun ω j => if h : j < n then M ω ⟨j, h⟩ else 0
    with hMf
  have hMfc : ∀ j b a, Continuous fun ω => Mf ω j b a := by
    intro j b a
    simp only [hMf]
    split_ifs with h
    · exact hMc _ b a
    · exact continuous_const
  have hMfp : ∀ ω j, (1 - (Mf ω j)ᴴ * Mf ω j).PosSemidef := by
    intro ω j
    simp only [hMf]
    split_ifs with h
    · exact hM ω _
    · simp only [conjTranspose_zero, Matrix.mul_zero, sub_zero]; exact PosSemidef.one
  set Ξ : Ω → (k : ℕ) → Matrix (Fin k → Fin d × Fin D) (Fin k → Fin d × Fin D) ℂ :=
    fun ω k => tprod (fun j : Fin k => Cm hD (Mf ω j.val)) with hΞ
  have hΞc : ∀ k x y, Continuous fun ω => Ξ ω k x y := by
    intro k x y
    exact tprod_cont (fun ω (j : Fin k) => Cm hD (Mf ω j.val))
      (fun j z z' => Cm_cont hD (fun ω => Mf ω j.val) (hMfc j.val) z z') x y
  have hΞi : ∀ k x y, Integrable (fun ω => Ξ ω k x y) μ :=
    fun k x y => integrable_of_cont μ _ (hΞc k x y)
  set X : Ω → Matrix (Fin n → Fin d × Fin D) (Fin n → Fin d × Fin D) ℂ :=
    fun ω => tprod (fun i => Pm (M ω i)) with hX
  have hXc : ∀ x y, Continuous fun ω => X ω x y := by
    intro x y
    exact tprod_cont (fun ω i => Pm (M ω i)) (fun i z z' => Pm_cont (fun ω => M ω i) (hMc i) z z') x y
  have hXi : ∀ x y, Integrable (fun ω => X ω x y) μ := fun x y => integrable_of_cont μ _ (hXc x y)
  have htarget : (Matrix.of fun x y => ∫ ω,
      outerVec (fun x : Fin n → Fin d × Fin D => ∏ i, M ω i (x i).2 (x i).1) x y ∂μ) =
      Matrix.of fun x y => ∫ ω, X ω x y ∂μ := by
    ext x y
    simp only [of_apply, hX, outer_prod]
  have hYX : ∀ ω, Ξ ω n = tprod (fun i => Pm (M ω i) + Km hD (M ω i)) := by
    intro ω
    simp only [hΞ]
    congr 1
    funext j
    simp only [hMf, dif_pos j.isLt, Fin.eta, Cm]
  rw [htarget]
  refine ⟨integral_psd μ X (fun ω => tprod_psd _ (fun i => Pm_psd _)) hXi,
    Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ,
    ⟨integral_psd μ (fun ω => Ξ ω n)
      (fun ω => tprod_psd _ (fun j => Cm_psd hD _ (hMfp ω j.val))) (hΞi n),
     fun k => Matrix.of fun x y => ∫ ω, Ξ ω k x y ∂μ, rfl, ?_, ?_⟩, ?_⟩
  · ext x y
    have h0 : ∀ ω, Ξ ω 0 = 1 := fun ω => tprod_zero (fun j => Cm hD (Mf ω j))
    have hr : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [of_apply, h0, integral_const, hr, one_smul]
  · intro k hk p p' u u'
    simp only [of_apply]
    rw [← integral_finset_sum _ (fun v _ => hΞi (k + 1) _ _)]
    have e : (fun ω => ∑ v : Fin D, Ξ ω (k + 1)
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p (u, v))
        (Fin.snoc (α := fun j : Fin (k + 1) => Fin ((fun _ => d) j) × Fin ((fun _ => D) j)) p' (u', v))) =
        fun ω => (if u = u' then 1 else 0) * Ξ ω k p p' := by
      funext ω
      exact tprod_step k (fun j => Cm hD (Mf ω j)) (fun u u' => Cm_trace hD _ u u') p p' u u'
    rw [e, integral_const_mul]
  · have : (Matrix.of fun x y => ∫ ω, Ξ ω n x y ∂μ) - (Matrix.of fun x y => ∫ ω, X ω x y ∂μ) =
        Matrix.of fun x y => ∫ ω, (Ξ ω n - X ω) x y ∂μ := by
      ext x y
      simp only [Matrix.sub_apply, of_apply]
      rw [integral_sub (hΞi n x y) (hXi x y)]
    rw [this]
    apply integral_psd μ (fun ω => Ξ ω n - X ω)
    · intro ω
      rw [hYX ω]
      exact tprod_sub_psd _ _ (fun i => Pm_psd _) (fun i => Km_psd hD _ (hM ω i))
    · intro x y
      simp only [Matrix.sub_apply]
      exact (hΞi n x y).sub (hXi x y)

end CT42

namespace CT42

lemma embFirst_cont (k m : ℕ) :
    Continuous fun U : Matrix.unitaryGroup (Fin k) ℂ =>
      embFirst m (U : Matrix (Fin k) (Fin k) ℂ) := by
  apply continuous_pi
  intro b
  apply continuous_pi
  intro c
  simp only [embFirst, of_apply]
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const
  · exact continuous_const

end CT42

open CT42 in
theorem solution (d D n : ℕ) (hd : 2 ≤ d) (hdD : d ≤ D) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (S : Finset (Fin n)) :
    IsProbComb (fun _ => d) (fun _ => D) n (outerVec (gammaS d D n ε S)) ∧
      IsProbComb (fun _ => d) (fun _ => D) n (GammaS d D n ε S) := by
  have hD : 0 < D := by omega
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hkd : dPrime d ≤ d := by unfold dPrime; omega
  have hcontr : ∀ i : Fin n, (1 - (if i ∈ S then DeltaI d D else V0I d D ε)ᴴ *
      (if i ∈ S then DeltaI d D else V0I d D ε)).PosSemidef := by
    intro i
    by_cases h : i ∈ S
    · simp only [h, if_true]; exact DeltaI_contr hdD
    · simp only [h, if_false]; exact V0I_contr hdD ε hε2
  constructor
  · exact probComb_prod hD (fun i => if i ∈ S then DeltaI d D else V0I d D ε) hcontr
  · have hc := embFirst_cont (dPrime d) D
    have hc' := embFirst_cont (dPrime d) d
    exact probComb_avg (QAdvFew.PoQOracle.Supplement.haarU (Fin (dPrime d))) hD
      (fun U i => if i ∈ S then
          embFirst D (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ) * DeltaI d D *
            (embFirst d (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ))ᴴ
        else embFirst D (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ) * V0I d D ε *
            (embFirst d (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ))ᴴ)
      (fun i b a => by
        by_cases h : i ∈ S
        · simp only [h, if_true]
          exact (continuous_apply a).comp ((continuous_apply b).comp
            ((hc.matrix_mul continuous_const).matrix_mul hc'.matrix_conjTranspose))
        · simp only [h, if_false]
          exact (continuous_apply a).comp ((continuous_apply b).comp
            ((hc.matrix_mul continuous_const).matrix_mul hc'.matrix_conjTranspose)))
      (fun U i => by
        by_cases h : i ∈ S
        · simp only [h, if_true]
          exact conj_contr hdD (dPrime d) hkd _ U.2 _ (DeltaI_contr hdD)
        · simp only [h, if_false]
          exact conj_contr hdD (dPrime d) hkd _ U.2 _ (V0I_contr hdD ε hε2))
