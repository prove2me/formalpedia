-- Prove2me | solution 1 for MittenQLDPC.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:58:31.945132+00:00
-- url     : https://prove2.me/submissions/56db89ef-c5a9-4e14-9aab-85ee4de6ee16

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_4f92e034

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma antipode_coeff (p : GA G) (g : G) : (antipode p).coeff g = p.coeff g⁻¹ := by
  have := Finsupp.mapDomain_apply (inv_injective (G := G)) p.coeff g⁻¹
  simp only [inv_inv] at this
  rw [← this]
  rfl

lemma one_coeff (x : G) : (1 : GA G).coeff x = if x = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : x = 1
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma mem_rowSpace_iff {r c : Type*} [Fintype r] [Fintype c] (H : Matrix r c (ZMod 2))
    (v : c → ZMod 2) : v ∈ rowSpace H ↔ ∃ w, w ᵥ* H = v := by
  unfold rowSpace
  have : Submodule.span (ZMod 2) (Set.range H) = LinearMap.range H.vecMulLinear := by
    rw [_root_.range_vecMulLinear]; rfl
  rw [this, LinearMap.mem_range]
  rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- The `Z`-logical `z = (I₄, I₂)`. -/
def zvec : LPQubit (Fin 2) (Fin 4) (Fin 2) (Fin 4) G → ZMod 2 :=
  qvec (1 : Matrix (Fin 4) (Fin 4) (GA G)) (1 : Matrix (Fin 2) (Fin 2) (GA G))

lemma halfL (A : Matrix (Fin 2) (Fin 4) (GA G)) (i1 : Fin 2) (j2 : Fin 4) (y0 : G) :
    (matL (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) (GA G))) *ᵥ
      bvec (vecM (1 : Matrix (Fin 4) (Fin 4) (GA G)))) ((i1, j2), y0) = (A i1 j2).coeff y0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (((j2, j2), (1 : G)))]
  · simp [matL, bvec, vecM, kronecker_apply, one_coeff]
  · rintro ⟨⟨j1', j2'⟩, x⟩ _ hne
    simp only [matL, bvec, vecM, kronecker_apply, one_apply]
    by_cases h1 : j1' = j2'
    · by_cases hx : x = 1
      · subst h1; subst hx
        have : j2 ≠ j1' := by
          intro h; apply hne; subst h; rfl
        simp [this]
      · simp [h1, one_coeff, hx]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma halfR (A : Matrix (Fin 2) (Fin 4) (GA G)) (i1 : Fin 2) (j2 : Fin 4) (y0 : G) :
    (matR ((1 : Matrix (Fin 2) (Fin 2) (GA G)) ⊗ₖ conjT A) *ᵥ
      bvec (vecM (1 : Matrix (Fin 2) (Fin 2) (GA G)))) ((i1, j2), y0) = (A i1 j2).coeff y0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (((i1, i1), (1 : G)))]
  · simp [matR, bvec, vecM, kronecker_apply, one_coeff, conjT, MittenQLDPC.star, antipode_coeff]
  · rintro ⟨⟨i1', i2'⟩, x⟩ _ hne
    simp only [matR, bvec, vecM, kronecker_apply, one_apply]
    by_cases h1 : i1' = i2'
    · by_cases hx : x = 1
      · subst h1; subst hx
        have : i1 ≠ i1' := by
          intro h; apply hne; subst h; rfl
        simp [this]
      · simp [h1, one_coeff, hx]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma HX_zvec (A : Matrix (Fin 2) (Fin 4) (GA G)) : lpHX A A *ᵥ zvec = 0 := by
  funext ⟨⟨i1, j2⟩, y0⟩
  simp only [lpHX, zvec, qvec, fromCols_mulVec_sumElim, Pi.add_apply, Pi.zero_apply]
  rw [halfL, halfR, zmod2_add_self]


lemma matR_one_kron4 (A : Matrix (Fin 2) (Fin 4) (GA G)) (j1 : Fin 4) (i2 : Fin 2) (y0 : G)
    (j1' j2' : Fin 4) (x : G) :
    matR ((1 : Matrix (Fin 4) (Fin 4) (GA G)) ⊗ₖ A) ((j1, i2), y0) ((j1', j2'), x) =
      if j1 = j1' then (A i2 j2').coeff (y0⁻¹ * x) else 0 := by
  simp only [matR, kronecker_apply, one_apply, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

/-- The augmentation matrix `ε(A)`. -/
def Abar (A : Matrix (Fin 2) (Fin 4) (GA G)) : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  fun i j => ∑ g : G, (A i j).coeff g

lemma exists_ker (M : Matrix (Fin 2) (Fin 4) (ZMod 2)) :
    ∃ v : Fin 4 → ZMod 2, M *ᵥ v = 0 ∧ v ≠ 0 := by
  have h : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨v, hv, hne⟩

/-- The test vector `y = (s · e_k vᵀ, 0)` with `s = Σ_g g`. -/
def yvec (k : Fin 4) (v : Fin 4 → ZMod 2) : LPQubit (Fin 2) (Fin 4) (Fin 2) (Fin 4) G → ZMod 2 :=
  Sum.elim (fun q => if q.1.1 = k then v q.1.2 else 0) 0

lemma HZ_yvec (A : Matrix (Fin 2) (Fin 4) (GA G)) (k : Fin 4) (v : Fin 4 → ZMod 2)
    (hv : Abar A *ᵥ v = 0) : lpHZ A A *ᵥ yvec k v = 0 := by
  funext ⟨⟨j1, i2⟩, y0⟩
  simp only [lpHZ, yvec, fromCols_mulVec_sumElim, mulVec_zero, add_zero, Pi.zero_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, matR_one_kron4]
  rw [Finset.sum_eq_single j1]
  · simp only [if_true]
    by_cases hj : j1 = k
    · simp only [hj, if_true]
      have : ∀ j2' : Fin 4, ∑ x : G, (A i2 j2').coeff (y0⁻¹ * x) * v j2' = Abar A i2 j2' * v j2' := by
        intro j2'
        rw [← Finset.sum_mul]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulLeft y0⁻¹) _ _ (fun x => rfl)
      simp only [this]
      have := congrFun hv i2
      simpa [mulVec, dotProduct] using this
    · simp [hj]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dot_zy (k : Fin 4) (v : Fin 4 → ZMod 2) : zvec (G := G) ⬝ᵥ yvec k v = v k := by
  simp only [zvec, qvec, yvec, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
  simp only [dotProduct]
  rw [Finset.sum_eq_single (((k, k), (1 : G)))]
  · simp [bvec, vecM, one_coeff]
  · rintro ⟨⟨j1, j2⟩, x⟩ _ hne
    simp only [bvec, vecM, one_apply]
    by_cases h1 : j1 = j2
    · by_cases hx : x = 1
      · subst h1; subst hx
        have : j1 ≠ k := by
          intro h; apply hne; subst h; rfl
        simp [this]
      · simp [h1, one_coeff, hx]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hnorm : hammingNorm (zvec (G := G)) ≤ 14 := by
  unfold hammingNorm
  let S : Finset (LPQubit (Fin 2) (Fin 4) (Fin 2) (Fin 4) G) :=
    (Finset.univ.image fun j : Fin 4 => Sum.inl ((j, j), (1 : G))) ∪
      (Finset.univ.image fun i : Fin 2 => Sum.inr ((i, i), (1 : G)))
  have hsub : Finset.univ.filter (fun q => zvec (G := G) q ≠ 0) ⊆ S := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases q with ⟨⟨j1, j2⟩, x⟩ | ⟨⟨i1, i2⟩, x⟩
    · simp only [zvec, qvec, Sum.elim_inl, bvec, vecM, one_apply] at hq
      by_cases h : j1 = j2
      · subst h
        by_cases hx : x = 1
        · subst hx; simp [S]
        · simp [one_coeff, hx] at hq
      · simp [h] at hq
    · simp only [zvec, qvec, Sum.elim_inr, bvec, vecM, one_apply] at hq
      by_cases h : i1 = i2
      · subst h
        by_cases hx : x = 1
        · subst hx; simp [S]
        · simp [one_coeff, hx] at hq
      · simp [h] at hq
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 4 + 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      gcongr
      · exact (Finset.card_image_le).trans (by simp)
      · exact (Finset.card_image_le).trans (by simp)
    _ ≤ 14 := by norm_num

end P2M_4f92e034

open P2M_4f92e034 in
theorem solution {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (A : Matrix (Fin 2) (Fin 4) (GA G))
    (hw : (Finset.univ.sup fun i => rowSum A i) + (Finset.univ.sup fun j => colSum A j) ≤ 9) :
    lpD A A ≤ 14 := by
  obtain ⟨v, hv, hne⟩ := exists_ker (Abar A)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hk1 : v k = 1 := zmod2_eq_one_of_ne_zero _ hk
  have hlog : IsZLogical (lpHX A A) (lpHZ A A) (zvec (G := G)) := by
    refine ⟨HX_zvec A, ?_⟩
    intro hmem
    obtain ⟨w, hw⟩ := (mem_rowSpace_iff _ _).1 hmem
    have h1 : zvec (G := G) ⬝ᵥ yvec k v = 1 := by rw [dot_zy, hk1]
    have h2 : zvec (G := G) ⬝ᵥ yvec k v = 0 := by
      rw [← hw, ← Matrix.dotProduct_mulVec, HZ_yvec A k v hv, dotProduct_zero]
    rw [h1] at h2
    exact one_ne_zero h2
  have hle : zDistance (lpHX A A) (lpHZ A A) ≤ (hammingNorm (zvec (G := G)) : ℕ∞) :=
    iInf₂_le _ hlog
  have hn := hnorm (G := G)
  calc lpD A A ≤ zDistance (lpHX A A) (lpHZ A A) := min_le_right _ _
    _ ≤ (hammingNorm (zvec (G := G)) : ℕ∞) := hle
    _ ≤ 14 := by exact_mod_cast hn
