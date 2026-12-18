-- Prove2me | solution 2 for MixedTomoReduction.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:37:48.526306+00:00
-- url     : https://prove2.me/submissions/5543df1f-ec3e-4cfb-aacb-1010f15f26b9

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_75.hex_22.Thm_MixedTomoReduction_lemma_3_6
import Theorems.hex_c4.hex_5f.Thm_MixedTomoReduction_lemma_3_7
import Theorems.hex_45.hex_a0.Thm_MixedTomoReduction_lemma_5_7
import Theorems.hex_9f.hex_38.Thm_MixedTomoReduction_lemma_6_2
import Theorems.hex_6b.hex_5e.Thm_MixedTomoReduction_lemma_5_8
import Theorems.hex_90.hex_05.Thm_MixedTomoReduction_proposition_2_1
import Theorems.hex_af.hex_8c.Thm_MixedTomoReduction_proposition_2_5

set_option autoImplicit false

open Matrix MeasureTheory MixedCloning.Optimal MixedTomoReduction
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

noncomputable section

namespace T63

section Young

variable {n : ℕ}

lemma cellOf_swap {L : YoungDiagram} (S T : SYT n L) (i j : Fin n)
    (hST : S.val = (Equiv.swap i j) ∘ T.val) : S.cellOf j = T.cellOf i := by
  unfold SYT.cellOf
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.ofBijective_apply]
  rw [hST, Function.comp_apply]
  have : T.val ((Equiv.ofBijective T.val T.property.1).symm i) = i :=
    (Equiv.ofBijective T.val T.property.1).apply_symm_apply i
  rw [this, Equiv.swap_apply_left]

lemma axial_swap {L : YoungDiagram} (S T : SYT n L) (i j : Fin n)
    (hST : S.val = (Equiv.swap i j) ∘ T.val) : S.axial i j = - T.axial i j := by
  have hTS : T.val = (Equiv.swap i j) ∘ S.val := by
    rw [hST]; funext c; simp
  unfold SYT.axial
  rw [cellOf_swap S T i j hST]
  have h2 : S.cellOf i = T.cellOf j := by
    have := cellOf_swap S T j i (by rw [hST, Equiv.swap_comm])
    exact this
  rw [h2]
  ring

lemma young_symm (L : YoungDiagram) (i : ℕ) (h : i + 1 < n) (S T : SYT n L) :
    youngMatrix (n := n) L i h S T = youngMatrix L i h T S := by
  unfold youngMatrix
  simp only
  by_cases hST : S = T
  · subst hST; rfl
  · rw [if_neg hST, if_neg (Ne.symm hST)]
    by_cases h1 : S.val = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩) ∘ T.val
    · have h2 : T.val = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩) ∘ S.val := by
        rw [h1]; funext c; simp
      rw [if_pos h1, if_pos h2, axial_swap S T _ _ h1]
      push_cast
      ring_nf
    · have h2 : ¬ T.val = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩) ∘ S.val := by
        intro h2; apply h1; rw [h2]; funext c; simp
      rw [if_neg h1, if_neg h2]

lemma young_transpose (L : YoungDiagram) (i : ℕ) (h : i + 1 < n) :
    (youngMatrix (n := n) L i h)ᵀ = youngMatrix L i h := by
  ext S T
  rw [Matrix.transpose_apply, young_symm]

/-- A representation of `Sₙ` taking Young's orthogonal form on adjacent transpositions is real
orthogonal: `κ(π) κ(π)ᵀ = 1`. -/
lemma kappa_orth (L : YoungDiagram) (κ : Equiv.Perm (Fin n) →* Matrix (SYT n L) (SYT n L) ℂ)
    (hκ : ∀ (i : ℕ) (h : i + 1 < n), κ (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) = youngMatrix L i h)
    (p : Equiv.Perm (Fin n)) : κ p * (κ p)ᵀ = 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : p = 1 := Subsingleton.elim _ _
    rw [this, map_one, Matrix.transpose_one, Matrix.one_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : p ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hsw : Equiv.swap i.castSucc i.succ =
        Equiv.swap (⟨i.val, by omega⟩ : Fin (m + 1)) ⟨i.val + 1, by omega⟩ := by
      congr 1
    show κ (Equiv.swap i.castSucc i.succ) * (κ (Equiv.swap i.castSucc i.succ))ᵀ = 1
    rw [hsw, hκ i.val (by omega), young_transpose]
    rw [← hκ i.val (by omega), ← map_mul, Equiv.swap_mul_self, map_one]
  | one => rw [map_one, Matrix.transpose_one, Matrix.one_mul]
  | mul x y _ _ hx hy =>
    rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (κ y), hy,
      Matrix.one_mul, hx]

/-- Two representations agreeing on adjacent transpositions agree. -/
lemma kappa_unique (L : YoungDiagram) (κ κ' : Equiv.Perm (Fin n) →* Matrix (SYT n L) (SYT n L) ℂ)
    (hκ : ∀ (i : ℕ) (h : i + 1 < n), κ (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) = youngMatrix L i h)
    (hκ' : ∀ (i : ℕ) (h : i + 1 < n), κ' (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) = youngMatrix L i h)
    (p : Equiv.Perm (Fin n)) : κ p = κ' p := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : p = 1 := Subsingleton.elim _ _
    rw [this, map_one, map_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : p ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hsw : Equiv.swap i.castSucc i.succ =
        Equiv.swap (⟨i.val, by omega⟩ : Fin (m + 1)) ⟨i.val + 1, by omega⟩ := by
      congr 1
    show κ (Equiv.swap i.castSucc i.succ) = κ' (Equiv.swap i.castSucc i.succ)
    rw [hsw, hκ i.val (by omega), hκ' i.val (by omega)]
  | one => rw [map_one, map_one]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end Young


section Schur

variable {d n : ℕ}

lemma tensorPower_one' : tensorPower n (1 : Op (Fin d)) = 1 := by
  ext i j
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma permMatrix_one' {a : Type} [DecidableEq a] : permMatrix (a := a) n 1 = 1 := by
  ext i j
  have : ((1 : Equiv.Perm (Fin n)).symm : Fin n → Fin n) = id := rfl
  simp only [permMatrix, Matrix.one_apply, this, Function.comp_id]

lemma U_perm (T : SchurTransform d n) (p : Equiv.Perm (Fin n)) :
    T.U * permMatrix (a := Fin d) n p * T.U.conjTranspose =
      schurBlock (fun L => T.κ L p) (fun L => T.ν L 1) := by
  have := T.duality p 1
  rwa [tensorPower_one', Matrix.mul_one] at this

lemma nu_one (T : SchurTransform d n) (L : PartIdx n d) (S : SYT n L.val) : T.ν L 1 = 1 := by
  have h := U_perm T 1
  rw [permMatrix_one', Matrix.mul_one, T.coisometry] at h
  ext Q Q'
  have := congrFun (congrFun h ⟨L, S, Q⟩) ⟨L, S, Q'⟩
  unfold schurBlock at this
  rw [dif_pos rfl] at this
  have e1 : castSYT (congrArg Subtype.val (rfl : L = L)) S = S := rfl
  have e2 : castSSYT (congrArg Subtype.val (rfl : L = L)) Q' = Q' := rfl
  rw [e1, e2] at this
  dsimp only at this
  simp only [map_one, Matrix.one_apply_eq, one_mul] at this
  rw [Matrix.one_apply, ← this]
  by_cases hq : Q = Q'
  · subst hq
    rw [if_pos rfl]
    exact Matrix.one_apply_eq (α := ℂ) (⟨L, (S, Q)⟩ : SchurIdx d n)
  · rw [if_neg hq]
    refine Matrix.one_apply_ne (α := ℂ) ?_
    intro hc
    apply hq
    have := (Sigma.mk.inj_iff.mp hc).2
    exact (Prod.ext_iff.mp (eq_of_heq this)).2

/-- The basis vector of a Schur label. -/
def bvec {ι : Type} [DecidableEq ι] (x : ι) : ι → ℂ := fun z => if z = x then 1 else 0

lemma schurBlock_bvec (T : SchurTransform d n) (p : Equiv.Perm (Fin n)) (L : PartIdx n d)
    (S : SYT n L.val) (Q : SSYT L.val d) :
    schurBlock (fun L => T.κ L p) (fun L => T.ν L 1) *ᵥ bvec (⟨L, S, Q⟩ : SchurIdx d n) =
      ∑ S1 : SYT n L.val, T.κ L p S1 S • bvec (⟨L, S1, Q⟩ : SchurIdx d n) := by
  funext z
  obtain ⟨L1, S1', Q1'⟩ := z
  simp only [Matrix.mulVec, dotProduct, bvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hL : L = L1
  · subst hL
    unfold schurBlock
    rw [dif_pos rfl]
    have e1 : castSYT (congrArg Subtype.val (rfl : L = L)) S = S := rfl
    have e2 : castSSYT (congrArg Subtype.val (rfl : L = L)) Q = Q := rfl
    rw [e1, e2]
    dsimp only
    rw [nu_one T L S, Matrix.one_apply]
    rw [Finset.sum_eq_single S1']
    · by_cases hq : Q1' = Q
      · subst hq; simp
      · rw [if_neg hq, if_neg]
        · ring
        intro hc
        have := (Sigma.mk.inj_iff.mp hc).2
        exact hq (Prod.ext_iff.mp (eq_of_heq this)).2
    · intro S1 _ hS1
      rw [if_neg]
      intro hc
      have := (Sigma.mk.inj_iff.mp hc).2
      exact hS1 (Prod.ext_iff.mp (eq_of_heq this)).1.symm
    · simp
  · unfold schurBlock
    rw [dif_neg hL]
    symm
    refine Finset.sum_eq_zero fun S1 _ => ?_
    rw [if_neg]
    intro hc
    exact hL (Sigma.mk.inj_iff.mp hc).1.symm

end Schur


section Double

variable {d h n : ℕ}

/-- Splitting a word over `Fin d × Fin h` into its two components. -/
def wsplit (d h n : ℕ) : Word (Fin d × Fin h) n ≃ Word (Fin d) n × Word (Fin h) n where
  toFun w := (fun t => (w t).1, fun t => (w t).2)
  invFun p := fun t => (p.1 t, p.2 t)
  left_inv w := by funext t; simp
  right_inv p := by ext <;> simp

lemma doubleU_eq (T1 : SchurTransform d n) (T2 : SchurTransform h n) :
    doubleU T1 T2 = ((T1.U ⊗ₖ T2.U)).submatrix id (wsplit d h n) := by
  ext X w
  simp [doubleU, Matrix.kroneckerMap_apply, wsplit]

lemma kron_submatrix_eq {A : Op (Word (Fin d) n)} {B : Op (Word (Fin h) n)}
    (P : Op (Word (Fin d × Fin h) n))
    (hP : ∀ w w', P w w' = A (fun t => (w t).1) (fun t => (w' t).1) *
      B (fun t => (w t).2) (fun t => (w' t).2)) :
    P = ((A ⊗ₖ B)).submatrix (wsplit d h n) (wsplit d h n) := by
  ext w w'
  rw [hP]
  simp [Matrix.kroneckerMap_apply, wsplit]

lemma doubleU_mul_conj (T1 : SchurTransform d n) (T2 : SchurTransform h n)
    (A : Op (Word (Fin d) n)) (B : Op (Word (Fin h) n))
    (P : Op (Word (Fin d × Fin h) n))
    (hP : ∀ w w', P w w' = A (fun t => (w t).1) (fun t => (w' t).1) *
      B (fun t => (w t).2) (fun t => (w' t).2)) :
    doubleU T1 T2 * P * (doubleU T1 T2).conjTranspose =
      (T1.U * A * T1.U.conjTranspose) ⊗ₖ (T2.U * B * T2.U.conjTranspose) := by
  rw [doubleU_eq, kron_submatrix_eq P hP, Matrix.conjTranspose_submatrix]
  have e1 : ((T1.U ⊗ₖ T2.U)).submatrix id (wsplit d h n) *
      ((A ⊗ₖ B)).submatrix (wsplit d h n) (wsplit d h n) =
      ((T1.U ⊗ₖ T2.U) * (A ⊗ₖ B)).submatrix id (wsplit d h n) := by
    have := Matrix.submatrix_mul ((T1.U ⊗ₖ T2.U)) ((A ⊗ₖ B)) id
      (wsplit d h n) (wsplit d h n) (wsplit d h n).bijective
    exact this.symm
  rw [e1]
  have e2 := Matrix.submatrix_mul ((T1.U ⊗ₖ T2.U) * (A ⊗ₖ B))
    ((T1.U ⊗ₖ T2.U))ᴴ id (wsplit d h n) id (wsplit d h n).bijective
  rw [← e2, Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

lemma doubleU_conj_mul (T1 : SchurTransform d n) (T2 : SchurTransform h n) :
    (doubleU T1 T2).conjTranspose * doubleU T1 T2 = 1 := by
  rw [doubleU_eq, Matrix.conjTranspose_submatrix]
  have := Matrix.submatrix_mul ((T1.U ⊗ₖ T2.U))ᴴ ((T1.U ⊗ₖ T2.U))
    (wsplit d h n) id (wsplit d h n) Function.bijective_id
  rw [← this, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, T1.isometry, T2.isometry,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma doubleU_mul_conj_one (T1 : SchurTransform d n) (T2 : SchurTransform h n) :
    doubleU T1 T2 * (doubleU T1 T2).conjTranspose = 1 := by
  rw [doubleU_eq, Matrix.conjTranspose_submatrix]
  have := Matrix.submatrix_mul ((T1.U ⊗ₖ T2.U)) ((T1.U ⊗ₖ T2.U))ᴴ
    id (wsplit d h n) id (wsplit d h n).bijective
  rw [← this, Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    T1.coisometry, T2.coisometry, Matrix.one_kronecker_one]

end Double

section Inv

variable {d h n : ℕ}

lemma permMatrix_pair (p : Equiv.Perm (Fin n)) (w w' : Word (Fin d × Fin h) n) :
    permMatrix (a := Fin d × Fin h) n p w w' =
      permMatrix (a := Fin d) n p (fun t => (w t).1) (fun t => (w' t).1) *
        permMatrix (a := Fin h) n p (fun t => (w t).2) (fun t => (w' t).2) := by
  simp only [permMatrix]
  by_cases h1 : w = w' ∘ p.symm
  · subst h1
    have e1 : (fun t => ((w' ∘ ⇑(Equiv.symm p)) t).1) = (fun t => (w' t).1) ∘ ⇑(Equiv.symm p) := rfl
    have e2 : (fun t => ((w' ∘ ⇑(Equiv.symm p)) t).2) = (fun t => (w' t).2) ∘ ⇑(Equiv.symm p) := rfl
    rw [if_pos rfl, if_pos e1, if_pos e2, mul_one]
  · rw [if_neg h1]
    by_cases h2 : (fun t => (w t).1) = (fun t => (w' t).1) ∘ p.symm
    · rw [if_pos h2, one_mul, if_neg]
      intro h3
      apply h1
      funext t
      exact Prod.ext (congrFun h2 t) (congrFun h3 t)
    · rw [if_neg h2, zero_mul]

lemma W_eq (T1 : SchurTransform d n) (T2 : SchurTransform h n) (p : Equiv.Perm (Fin n)) :
    doubleU T1 T2 * permMatrix (a := Fin d × Fin h) n p * (doubleU T1 T2).conjTranspose =
      schurBlock (fun L => T1.κ L p) (fun L => T1.ν L 1) ⊗ₖ
        schurBlock (fun L => T2.κ L p) (fun L => T2.ν L 1) := by
  rw [doubleU_mul_conj T1 T2 (permMatrix (a := Fin d) n p) (permMatrix (a := Fin h) n p) _
    (permMatrix_pair p), U_perm, U_perm]

lemma kron_mulVec_prod {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (f : ι → ℂ) (g : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun X => f X.1 * g X.2) = fun X => (A *ᵥ f) X.1 * (B *ᵥ g) X.2 := by
  funext X
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The `EPR_λ` column vector `Σ_S |λ S Q⟩ ⊗ |λ S T⟩`. -/
def epsVec (L : PartIdx n d) (L' : PartIdx n h) (hL : L'.val = L.val) (Q : SSYT L.val d)
    (Tk : SSYT L'.val h) : SchurIdx d n × SchurIdx h n → ℂ :=
  fun X => ∑ S : SYT n L.val, bvec (⟨L, S, Q⟩ : SchurIdx d n) X.1 *
    bvec (⟨L', castSYT hL.symm S, Tk⟩ : SchurIdx h n) X.2

lemma epsVec_inv (T1 : SchurTransform d n) (T2 : SchurTransform h n) (p : Equiv.Perm (Fin n))
    (L : PartIdx n d) (hmem : L.val ∈ partitions n h) (Q : SSYT L.val d) (Tk : SSYT L.val h) :
    (schurBlock (fun L => T1.κ L p) (fun L => T1.ν L 1) ⊗ₖ
        schurBlock (fun L => T2.κ L p) (fun L => T2.ν L 1)) *ᵥ
      epsVec L ⟨L.val, hmem⟩ rfl Q Tk = epsVec L ⟨L.val, hmem⟩ rfl Q Tk := by
  have hκ : T2.κ ⟨L.val, hmem⟩ p = T1.κ L p :=
    kappa_unique L.val (T2.κ ⟨L.val, hmem⟩) (T1.κ L) (T2.young ⟨L.val, hmem⟩) (T1.young L) p
  have horth := kappa_orth L.val (T1.κ L) (T1.young L) p
  unfold epsVec
  have e : ∀ S : SYT n L.val, castSYT (rfl : L.val = L.val).symm S = S := fun S => rfl
  simp only [e]
  have hsum : (fun X : SchurIdx d n × SchurIdx h n => ∑ S : SYT n L.val,
      bvec (⟨L, S, Q⟩ : SchurIdx d n) X.1 * bvec (⟨⟨L.val, hmem⟩, S, Tk⟩ : SchurIdx h n) X.2) =
      ∑ S : SYT n L.val, (fun X : SchurIdx d n × SchurIdx h n =>
        bvec (⟨L, S, Q⟩ : SchurIdx d n) X.1 * bvec (⟨⟨L.val, hmem⟩, S, Tk⟩ : SchurIdx h n) X.2) := by
    funext X; simp [Finset.sum_apply]
  rw [hsum, Matrix.mulVec_sum]
  simp only [kron_mulVec_prod, schurBlock_bvec, hκ]
  funext X
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  -- Σ_S Σ_{S2} Σ_{S1} κ(S1,S) b1(S1) κ(S2,S) b2(S2) = Σ_S b1(S) b2(S)
  have hrw : ∀ S1 S2 : SYT n L.val, ∑ S : SYT n L.val, T1.κ L p S1 S * T1.κ L p S2 S =
      if S1 = S2 then 1 else 0 := by
    intro S1 S2
    have := congrFun (congrFun horth S1) S2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    exact this
  calc ∑ S : SYT n L.val, ∑ S2 : SYT n L.val, ∑ S1 : SYT n L.val,
        T1.κ L p S1 S * bvec (⟨L, S1, Q⟩ : SchurIdx d n) X.1 *
          (T1.κ L p S2 S * bvec (⟨⟨L.val, hmem⟩, S2, Tk⟩ : SchurIdx h n) X.2)
      = ∑ S1 : SYT n L.val, ∑ S2 : SYT n L.val,
          (∑ S : SYT n L.val, T1.κ L p S1 S * T1.κ L p S2 S) *
            (bvec (⟨L, S1, Q⟩ : SchurIdx d n) X.1 *
              bvec (⟨⟨L.val, hmem⟩, S2, Tk⟩ : SchurIdx h n) X.2) := by
        simp only [Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, S2]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ =>
          Finset.sum_congr rfl fun S _ => ?_
        ring
    _ = ∑ S : SYT n L.val, bvec (⟨L, S, Q⟩ : SchurIdx d n) X.1 *
          bvec (⟨⟨L.val, hmem⟩, S, Tk⟩ : SchurIdx h n) X.2 := by
        refine Finset.sum_congr rfl fun S1 _ => ?_
        simp only [hrw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Inv

section Kraus

variable {d h n : ℕ}

lemma SYT.code_inj {L : YoungDiagram} {S S' : SYT n L} (hc : S.code = S'.code) : S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun hc c.1
  simp only [SYT.code, dif_pos c.2] at this
  exact Option.some.inj this

lemma SSYT.code_inj {L : YoungDiagram} {t : ℕ} {S S' : SSYT L t} (hc : S.code = S'.code) :
    S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun hc c.1
  simp only [SSYT.code, dif_pos c.2] at this
  exact Option.some.inj this

lemma sigma_ne_of_fst {L L1 : PartIdx n d} (hL : L1 ≠ L) (a : SYT n L1.val × SSYT L1.val d)
    (b : SYT n L.val × SSYT L.val d) : (⟨L1, a⟩ : SchurIdx d n) ≠ ⟨L, b⟩ := by
  intro hc; exact hL (Sigma.mk.inj_iff.mp hc).1

lemma sigma_eq_iff {L : PartIdx n d} (S S' : SYT n L.val) (Q Q' : SSYT L.val d) :
    (⟨L, S, Q⟩ : SchurIdx d n) = ⟨L, S', Q'⟩ ↔ S = S' ∧ Q = Q' := by
  constructor
  · intro hc
    have := (Sigma.mk.inj_iff.mp hc).2
    exact Prod.ext_iff.mp (eq_of_heq this)
  · rintro ⟨rfl, rfl⟩; rfl

/-- The columns of a Kraus operator `K_{λST}` (with `λ = L`) are multiples of `EPR` vectors. -/
lemma kraus_col (L : PartIdx n d) (hmem : L.val ∈ partitions n h) (Sk : SYT n L.val)
    (Tk : SSYT L.val h) (Sy : SYT n L.val) (Qy : SSYT L.val d) :
    (fun X => krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n) X ⟨L, Sy, Qy⟩) =
      ((if Sy = Sk then (1 : ℂ) else 0) * (((Real.sqrt (specht n L.val))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (weylDim L.val h))⁻¹ : ℝ) : ℂ)) •
        epsVec L ⟨L.val, hmem⟩ rfl Qy Tk := by
  funext X
  obtain ⟨⟨L1, S1, Q1⟩, ⟨L2, S2, T2⟩⟩ := X
  simp only [Pi.smul_apply, smul_eq_mul, epsVec, bvec]
  by_cases h1 : L1 = L
  · subst h1
    by_cases h2 : L2.val = L1.val
    · obtain rfl : L2 = ⟨L1.val, hmem⟩ := Subtype.ext h2
      have e : ∀ S : SYT n L1.val, castSYT (rfl : L1.val = L1.val).symm S = S := fun S => rfl
      simp only [e]
      rw [Finset.sum_eq_single S1]
      · simp only [krausOp, eprCoef]
        simp only [sigma_eq_iff, true_and, and_true]
        by_cases hS : Sy = Sk
        · subst hS
          by_cases hT : T2 = Tk
          · subst hT
            by_cases hQ : Q1 = Qy
            · subst hQ
              by_cases hS12 : S1 = S2
              · subst hS12; simp
              · have hc : ¬ S1.code = S2.code := fun hc => hS12 (SYT.code_inj hc)
                have hS21 : ¬ S2 = S1 := fun h' => hS12 h'.symm
                simp [hc, hS21]
            · have hc : ¬ Q1.code = Qy.code := fun hc => hQ (SSYT.code_inj hc)
              simp [hc, hQ]
          · have hc : ¬ T2.code = Tk.code := fun hc => hT (SSYT.code_inj hc)
            simp [hc, hT]
        · have hc : ¬ Sy.code = Sk.code := fun hc => hS (SYT.code_inj hc)
          simp [hc, hS]
      · intro S _ hS
        rw [if_neg]
        · ring
        rw [sigma_eq_iff]
        exact fun hc => hS hc.1.symm
      · simp
    · have hkr : krausOp (r := h) (⟨L1, Sk, Tk⟩ : KrausIdx d h n) (⟨L1, S1, Q1⟩, ⟨L2, S2, T2⟩)
          ⟨L1, Sy, Qy⟩ = 0 := by
        simp only [krausOp, eprCoef]
        split_ifs with hA hB <;> first | rfl | (exfalso; exact h2 hB.1.symm) | simp
      rw [hkr]
      symm
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [mul_eq_zero]; right
      rw [if_neg]
      intro hc
      exact h2 (congrArg Subtype.val (Sigma.mk.inj_iff.mp hc).1)
  · have hkr : krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n) (⟨L1, S1, Q1⟩, ⟨L2, S2, T2⟩)
        ⟨L, Sy, Qy⟩ = 0 := by
      simp only [krausOp]
      rw [if_neg]
      exact fun hc => h1 hc.2.1
    rw [hkr]
    symm
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [mul_eq_zero]; left
    rw [if_neg]
    exact sigma_ne_of_fst h1 _ _

end Kraus

section Sym

variable {d h n : ℕ}

lemma W_kraus (T1 : SchurTransform d n) (T2 : SchurTransform h n) (p : Equiv.Perm (Fin n))
    (L : PartIdx n d) (hmem : L.val ∈ partitions n h) (Sk : SYT n L.val) (Tk : SSYT L.val h) :
    (schurBlock (fun L => T1.κ L p) (fun L => T1.ν L 1) ⊗ₖ
        schurBlock (fun L => T2.κ L p) (fun L => T2.ν L 1)) *
      krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n) = krausOp (⟨L, Sk, Tk⟩ : KrausIdx d h n) := by
  ext X y
  have hcol : ∀ (M : Matrix (SchurIdx d n × SchurIdx h n) (SchurIdx d n × SchurIdx h n) ℂ),
      (M * krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n)) X y =
        (M *ᵥ (fun X' => krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n) X' y)) X := by
    intro M; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  obtain ⟨Ly, Sy, Qy⟩ := y
  by_cases hy : Ly = L
  · subst hy
    have hk := kraus_col Ly hmem Sk Tk Sy Qy
    rw [hk, Matrix.mulVec_smul, epsVec_inv T1 T2 p Ly hmem Qy Tk]
    exact (congrFun hk X).symm
  · have h0 : (fun X' => krausOp (r := h) (⟨L, Sk, Tk⟩ : KrausIdx d h n) X' ⟨Ly, Sy, Qy⟩) = 0 := by
      funext X'
      simp only [krausOp, Pi.zero_apply]
      rw [if_neg]
      exact fun hc => hy hc.1
    rw [h0, Matrix.mulVec_zero]
    have := congrFun h0 X
    simp only [Pi.zero_apply] at this
    rw [this]; rfl

lemma kraus_postWSS_zero (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d)
    (k : KrausIdx d h n) (hk : k.1 ≠ L) : krausOp k * postWSS T ρ L = 0 := by
  ext X z
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y.1 = k.1
  · rw [mul_eq_zero]; right
    simp only [postWSS]
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hk (hy ▸ h1)
  · rw [mul_eq_zero]; left
    simp only [krausOp]
    rw [if_neg]
    exact fun hc => hy hc.1

lemma W_purify (T1 : SchurTransform d n) (T2 : SchurTransform h n) (p : Equiv.Perm (Fin n))
    (ρ : Op (Fin d)) (L : PartIdx n d) (hmem : L.val ∈ partitions n h) :
    (schurBlock (fun L => T1.κ L p) (fun L => T1.ν L 1) ⊗ₖ
        schurBlock (fun L => T2.κ L p) (fun L => T2.ν L 1)) *
      purifySchur (r := h) (postWSS T1 ρ L) = purifySchur (r := h) (postWSS T1 ρ L) := by
  unfold purifySchur
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨Lk, Sk, Tk⟩ := k
  by_cases hk : Lk = L
  · subst hk
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W_kraus T1 T2 p Lk hmem Sk Tk]
  · have h0 := kraus_postWSS_zero (h := h) T1 ρ L ⟨Lk, Sk, Tk⟩ hk
    rw [h0, Matrix.zero_mul, Matrix.mul_zero]

lemma mem_diagramsInBox {L : YoungDiagram} {a w : ℕ}
    (hL : ∀ c ∈ L.cells, c.1 < a ∧ c.2 < w) : L ∈ diagramsInBox a w := by
  classical
  unfold diagramsInBox
  rw [@Finset.mem_biUnion _ _ _ _ _ _]
  refine ⟨L.cells, ?_, ?_⟩
  · rw [Finset.mem_powerset]
    intro c hc
    have := hL c hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact this
  · rw [dif_pos L.isLowerSet, Finset.mem_singleton]

lemma cells_of_mem_diagramsInBox {L : YoungDiagram} {a w : ℕ} (hL : L ∈ diagramsInBox a w) :
    ∀ c ∈ L.cells, c.1 < a ∧ c.2 < w := by
  classical
  unfold diagramsInBox at hL
  rw [@Finset.mem_biUnion _ _ _ _ _ _] at hL
  obtain ⟨S, hS, hLS⟩ := hL
  split_ifs at hLS with hs
  · rw [Finset.mem_singleton] at hLS
    subst hLS
    intro c hc
    have := Finset.mem_powerset.mp hS hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at this
    exact this
  · simp at hLS

lemma mem_partitions_height {L : YoungDiagram} {d : ℕ} (hL : L ∈ partitions n d) :
    L ∈ partitions n (height L) := by
  unfold partitions at hL ⊢
  rw [Finset.mem_filter] at hL ⊢
  refine ⟨mem_diagramsInBox fun c hc => ⟨?_, (cells_of_mem_diagramsInBox hL.1 c hc).2⟩, hL.2⟩
  unfold height
  have h1 : c.1 < L.colLen c.2 := (YoungDiagram.mem_iff_lt_colLen).mp hc
  exact lt_of_lt_of_le h1 (L.colLen_anti 0 c.2 (Nat.zero_le _))

/-- `τ_λ(ρ)` is permutation invariant. -/
lemma perm_tau (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d))
    (L : PartIdx n d) (p : Equiv.Perm (Fin n)) :
    permMatrix (a := Fin d × Fin (height L.val)) n p * tauState T Tℓ ρ L = tauState T Tℓ ρ L := by
  have hmem := mem_partitions_height L.2
  unfold tauState
  simp only []
  set V := doubleU T (Tℓ (height L.val)) with hV
  have hW := W_eq T (Tℓ (height L.val)) p
  have hPV : permMatrix (a := Fin d × Fin (height L.val)) n p * V.conjTranspose =
      V.conjTranspose * (V * permMatrix (a := Fin d × Fin (height L.val)) n p * V.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, doubleU_conj_mul, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV, hW, Matrix.mul_assoc V.conjTranspose,
    W_purify T _ p ρ L hmem]

lemma sym_tau (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d))
    (L : PartIdx n d) :
    symProjector (Fin d × Fin (height L.val)) n * tauState T Tℓ ρ L = tauState T Tℓ ρ L := by
  unfold symProjector
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [perm_tau]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_smul]

end Sym

lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (J : Matrix m m ℂ) (hJ : J.PosSemidef) :
    ∃ R : Matrix m m ℂ, J = R * Rᴴ := by
  set U : Matrix m m ℂ := (hJ.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  have h := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hd : (RCLike.ofReal ∘ hJ.1.eigenvalues : m → ℂ) = fun i =>
      ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) * star ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg i)]
    rfl
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  refine h.trans ?_
  rw [hd]
  rfl

section Density

variable {d n : ℕ}

lemma tensorPower_mul {a : Type} [Fintype a] (A B : Op a) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun t c => A (i t) c * B c (j t))]
  simp only [Finset.prod_mul_distrib]

lemma tensorPower_conjTranspose {a : Type} (A : Op a) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp only [tensorPower, Matrix.conjTranspose_apply, star_prod]

lemma tensorPower_psd {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (hA : A.PosSemidef) :
    (tensorPower n A).PosSemidef := by
  obtain ⟨R, hR⟩ := psd_factor A hA
  rw [hR, tensorPower_mul, tensorPower_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma wssProj_postWSS (T : SchurTransform d n) (ρ : Op (Fin d)) (L L' : PartIdx n d) :
    wssProj L * postWSS T ρ L' * wssProj L = if L' = L then postWSS T ρ L else 0 := by
  ext x y
  simp only [wssProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hLL : L' = L
  · rw [if_pos hLL]
    subst hLL
    simp only [postWSS]
    by_cases hx : x.1 = L'
    · by_cases hy : y.1 = L'
      · rw [if_pos hx, if_pos hy, one_mul, mul_one]
      · rw [if_neg hy, mul_zero, if_neg (fun h => hy h.2)]
    · rw [if_neg hx, zero_mul, zero_mul, if_neg (fun h => hx h.1)]
  · rw [if_neg hLL, Matrix.zero_apply]
    simp only [postWSS]
    by_cases hx : x.1 = L
    · rw [if_pos hx, one_mul]
      by_cases hy : y.1 = L
      · rw [if_pos hy, mul_one, if_neg]
        rintro ⟨h1, _⟩
        exact hLL (h1.symm.trans hx)
      · rw [if_neg hy, mul_zero]
    · rw [if_neg hx, zero_mul, zero_mul]

lemma postWSS_scaled (T : SchurTransform d n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (L : PartIdx n d) :
    ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) • postWSS T ρ L =
      wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L := by
  rw [← lemma_3_7 d n T ρ hρ]
  unfold wssMean
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, wssProj_postWSS]
  rw [Finset.sum_eq_single L]
  · rw [if_pos rfl]
    ext x y
    simp [Matrix.smul_apply, Complex.real_smul]
  · intro L' _ hL'
    rw [if_neg hL', smul_zero]
  · simp

lemma wssProj_herm (L : PartIdx n d) : (wssProj L)ᴴ = wssProj (d := d) L := by
  unfold wssProj
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma postWSS_psd (T : SchurTransform d n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (L : PartIdx n d) (hw : wssProb T (tensorPower n ρ) L ≠ 0) :
    (postWSS T ρ L).PosSemidef ∧ (postWSS T ρ L).trace = 1 := by
  have hM : (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L).PosSemidef := by
    have h1 := ((tensorPower_psd ρ hρ.1).mul_mul_conjTranspose_same T.U)
    have := h1.mul_mul_conjTranspose_same (wssProj L)
    rwa [wssProj_herm] at this
  have hs := postWSS_scaled T ρ hρ L
  set w := wssProb T (tensorPower n ρ) L with hwdef
  -- the trace of the projected state equals `w`
  have htr : (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L).trace = w := by
    have hre : (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L).trace.re = w := by
      rw [hwdef, wssProb, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
      have hPP : wssProj (d := d) L * wssProj L = wssProj L := by
        unfold wssProj
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext x; split_ifs <;> simp
      rw [hPP]
      simp only [Matrix.mul_assoc]
    have him := (Complex.nonneg_iff.mp hM.trace_nonneg).2
    apply Complex.ext
    · rw [hre]; simp
    · rw [← him]; simp
  have hw0 : 0 < w := by
    have := (Complex.nonneg_iff.mp hM.trace_nonneg).1
    rw [htr] at this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    exact lt_of_le_of_ne this (Ne.symm hw)
  have heq : postWSS T ρ L = ((w⁻¹ : ℝ) : ℂ) •
      (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L) := by
    rw [← hs, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw, Complex.ofReal_one, one_smul]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hM.smul (by exact_mod_cast (inv_pos.mpr hw0).le)
  · rw [heq, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw,
      Complex.ofReal_one]

end Density

section Tau

variable {d n : ℕ}

lemma trace_traceB1 {a b : Type} [Fintype a] [Fintype b] (X : Op (a × b)) :
    (traceB1 X).trace = X.trace := by
  simp only [traceB1, Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]

lemma height_pos {L : YoungDiagram} (hL : L ∈ partitions n d) (hn : 1 ≤ n) : 1 ≤ height L := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have hcard := hL.2
  obtain ⟨c, hc⟩ : L.cells.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have : L.card = 0 := by simp [YoungDiagram.card, h0]
    omega
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ L := L.isLowerSet (show ((0 : ℕ), (0 : ℕ)) ≤ c from
    ⟨Nat.zero_le _, Nat.zero_le _⟩) hc
  unfold height
  have := (YoungDiagram.mem_iff_lt_colLen).mp h00
  omega

lemma height_le {L : YoungDiagram} (hL : L ∈ partitions n d) : height L ≤ d := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have hbox := cells_of_mem_diagramsInBox hL.1
  unfold height
  by_contra hc
  push Not at hc
  have hmem : (d, 0) ∈ L := (YoungDiagram.mem_iff_lt_colLen).mpr hc
  have := (hbox (d, 0) hmem).1
  omega

lemma tau_density (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hn : 1 ≤ n) (L : PartIdx n d)
    (hw : wssProb T (tensorPower n ρ) L ≠ 0) :
    QAlgorithms.IsDensityMatrix (tauState T Tℓ ρ L) := by
  obtain ⟨hpsd, htr⟩ := postWSS_psd T ρ hρ L hw
  unfold tauState
  simp only []
  set V := doubleU T (Tℓ (height L.val))
  have hΦ : (purifySchur (r := height L.val) (postWSS T ρ L)).PosSemidef := by
    unfold purifySchur
    exact Matrix.posSemidef_sum _ fun k _ => hpsd.mul_mul_conjTranspose_same (krausOp k)
  refine ⟨hΦ.conjTranspose_mul_mul_same V, ?_⟩
  rw [Matrix.trace_mul_cycle, doubleU_mul_conj_one, Matrix.one_mul, ← trace_traceB1,
    lemma_3_6 d (height L.val) n (height_pos L.2 hn) (height_le L.2) T ρ hρ L le_rfl, htr]

lemma tau_sym (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hn : 1 ≤ n) (L : PartIdx n d)
    (hw : wssProb T (tensorPower n ρ) L ≠ 0) :
    IsSymState n (tauState T Tℓ ρ L) :=
  ⟨tau_density T Tℓ ρ hρ hn L hw, sym_tau T Tℓ ρ L⟩

end Tau


/-! ## Reindexing the Haar measure and the uniform measure on pure states -/

section Haar

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma reindex_mem_unitary (e : a ≃ b) (U : Matrix.unitaryGroup a ℂ) :
    Matrix.reindex e e (U : Matrix a a ℂ) ∈ Matrix.unitaryGroup b ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  simp only [Matrix.reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, h, Matrix.submatrix_one_equiv]

/-- Reindexing of unitary groups, as a homeomorphic group isomorphism. -/
def unitaryReindex (e : a ≃ b) : Matrix.unitaryGroup a ℂ ≃ₜ* Matrix.unitaryGroup b ℂ where
  toFun U := ⟨Matrix.reindex e e (U : Matrix a a ℂ), reindex_mem_unitary e U⟩
  invFun V := ⟨Matrix.reindex e.symm e.symm (V : Matrix b b ℂ), reindex_mem_unitary e.symm V⟩
  left_inv U := by ext; simp
  right_inv V := by ext; simp
  map_mul' U V := by
    ext
    simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.unitaryGroup]
    rw [Matrix.submatrix_mul_equiv]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val).matrix_submatrix _ _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val).matrix_submatrix _ _

instance unitary_secondCountable (c : Type) [Fintype c] [DecidableEq c] :
    SecondCountableTopology (Matrix.unitaryGroup c ℂ) := by
  haveI : SecondCountableTopology (Matrix c c ℂ) :=
    inferInstanceAs (SecondCountableTopology (c → c → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology (Matrix.unitaryGroup c ℂ : Set (Matrix c c ℂ))

lemma haarU_map (e : a ≃ b) : (haarU a).map (unitaryReindex e) = haarU b := by
  haveI : (haarU a).IsHaarMeasure := by unfold haarU; infer_instance
  haveI := ContinuousMulEquiv.isHaarMeasure_map (haarU a) (unitaryReindex e)
  rw [Measure.haarMeasure_unique ((haarU a).map (unitaryReindex e))
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩]
  have h1 : (haarU a).map (unitaryReindex e) Set.univ = 1 := by
    rw [Measure.map_apply (map_continuous (unitaryReindex e)).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  simp only [TopologicalSpace.PositiveCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk]
  rw [h1, one_smul]
  rfl

lemma uniformPure_reindex [Nonempty a] [Nonempty b] (e : a ≃ b)
    (he : e (Classical.arbitrary a) = Classical.arbitrary b) :
    (uniformPure a).map (fun v => v ∘ e.symm) = uniformPure b := by
  unfold uniformPure
  rw [dif_pos (inferInstance : Nonempty a), dif_pos (inferInstance : Nonempty b)]
  have hm1 : Measurable fun U : Matrix.unitaryGroup a ℂ =>
      (U : Matrix a a ℂ) *ᵥ Pi.single (Classical.arbitrary a) 1 :=
    (continuous_orbit a _).measurable
  have hm2 : Measurable fun v : a → ℂ => v ∘ e.symm :=
    (continuous_pi fun j => continuous_apply (e.symm j)).measurable
  have key : (fun v : a → ℂ => v ∘ e.symm) ∘ (fun U : Matrix.unitaryGroup a ℂ =>
      (U : Matrix a a ℂ) *ᵥ Pi.single (Classical.arbitrary a) 1) =
      (fun V : Matrix.unitaryGroup b ℂ => (V : Matrix b b ℂ) *ᵥ Pi.single (Classical.arbitrary b) 1) ∘
        (unitaryReindex e) := by
    funext U
    funext j
    simp only [Function.comp_apply, unitaryReindex, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, Matrix.reindex_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← he]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    congr 1
    funext k
    congr 1
    simp only [Pi.single_apply, e.apply_eq_iff_eq]
  rw [Measure.map_map hm2 hm1, key, ← Measure.map_map (continuous_orbit b _).measurable
    (map_continuous (unitaryReindex e)).measurable, haarU_map e]

end Haar

section Transport

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Site-wise reindexing of an operator on words. -/
def opRe (e : a ≃ b) (n : ℕ) (ψ : Op (Word a n)) : Op (Word b n) :=
  fun i j => ψ (fun t => e.symm (i t)) (fun t => e.symm (j t))

/-- Site-wise reindexing of words. -/
def wEq (e : a ≃ b) (n : ℕ) : Word a n ≃ Word b n where
  toFun w := fun t => e (w t)
  invFun w := fun t => e.symm (w t)
  left_inv w := by funext t; simp
  right_inv w := by funext t; simp

lemma opRe_eq_submatrix (e : a ≃ b) (n : ℕ) (ψ : Op (Word a n)) :
    opRe e n ψ = ψ.submatrix (wEq e n).symm (wEq e n).symm := rfl

lemma symProjector_re (e : a ≃ b) (n : ℕ) :
    symProjector b n = (symProjector a n).submatrix (wEq e n).symm (wEq e n).symm := by
  ext i j
  simp only [symProjector, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [permMatrix, wEq, Equiv.coe_fn_symm_mk]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; rfl
  · intro h
    funext t
    have := congrFun h t
    simpa using congrArg e this

lemma isSymState_re (e : a ≃ b) (n : ℕ) (ψ : Op (Word a n)) (hψ : IsSymState n ψ) :
    IsSymState n (opRe e n ψ) := by
  obtain ⟨⟨hpsd, htr⟩, hsym⟩ := hψ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [opRe_eq_submatrix]; exact hpsd.submatrix _
  · rw [opRe_eq_submatrix, ← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp (wEq e n).symm (fun i => ψ i i)
  · rw [opRe_eq_submatrix, symProjector_re e n, Matrix.submatrix_mul_equiv, hsym]

lemma hayashiWeight_re (e : a ≃ b) (n : ℕ) (ψ : Op (Word a n)) (v : b → ℂ) :
    hayashiWeight n ψ (v ∘ e) = hayashiWeight n (opRe e n ψ) v := by
  unfold hayashiWeight
  have hc : symDim a n = symDim b n := by
    unfold symDim; rw [Fintype.card_congr e]
  rw [hc]
  congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPower, MixedCloning.Optimal.pure,
    opRe, Function.comp_apply]
  rw [← Equiv.sum_comp (wEq e n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (wEq e n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [wEq]

lemma gpsEst_re (e : a ≃ b) (n : ℕ) (v : b → ℂ) (x y : a) :
    gpsEst n (v ∘ e) x y = gpsEst n v (e x) (e y) := by
  have hc : (Fintype.card a : ℂ) = Fintype.card b := by rw [Fintype.card_congr e]
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure,
    Function.comp_apply, Matrix.one_apply, e.apply_eq_iff_eq, hc]

lemma marginal1_re (e : a ≃ b) (n : ℕ) (ψ : Op (Word a n)) (x y : a) :
    marginal1 (opRe e n ψ) (e x) (e y) = marginal1 ψ x y := by
  simp only [marginal1, ofOne, marginal, opRe]
  rw [← Equiv.sum_comp (wEq e (n - 1))]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · funext t; simp only [joinAt, wEq, Equiv.coe_fn_mk]; split_ifs <;> simp
  · funext t; simp only [joinAt, wEq, Equiv.coe_fn_mk]; split_ifs <;> simp

/-- Precomposition with `e`, as a measurable equivalence of vector spaces. -/
def vecRe (e : a ≃ b) : (b → ℂ) ≃ᵐ (a → ℂ) where
  toFun v := v ∘ e
  invFun u := u ∘ e.symm
  left_inv v := by funext y; simp
  right_inv u := by funext x; simp
  measurable_toFun := measurable_pi_lambda _ fun x => measurable_pi_apply (e x)
  measurable_invFun := measurable_pi_lambda _ fun y => measurable_pi_apply (e.symm y)

lemma integral_uniformPure_re [Nonempty a] [Nonempty b] (e : a ≃ b)
    (he : e.symm (Classical.arbitrary b) = Classical.arbitrary a) (f : (a → ℂ) → ℂ) :
    ∫ u, f u ∂(uniformPure a) = ∫ v, f (v ∘ e) ∂(uniformPure b) := by
  have h := uniformPure_reindex e.symm he
  simp only [Equiv.symm_symm] at h
  rw [← h]
  exact integral_map_equiv (vecRe e) f

/-- Lemma 5.7 for an arbitrary site type. -/
theorem lemma_5_7_gen (ha : 1 ≤ Fintype.card a) (n : ℕ) (hn : 1 ≤ n) (ψ : Op (Word a n))
    (hψ : IsSymState n ψ) : hayashiMean n ψ (gpsEst n) = marginal1 ψ := by
  haveI : Nonempty a := Fintype.card_pos_iff.mp ha
  set D := Fintype.card a with hD
  haveI : Nonempty (Fin D) := ⟨⟨0, ha⟩⟩
  set e0 := Fintype.equivFin a
  set e : a ≃ Fin D := e0.trans (Equiv.swap (e0 (Classical.arbitrary a)) (Classical.arbitrary (Fin D)))
    with he_def
  have he : e.symm (Classical.arbitrary (Fin D)) = Classical.arbitrary a := by
    rw [Equiv.symm_apply_eq]
    simp [he_def]
  have h57 := lemma_5_7 D n ha hn (opRe e n ψ) (isSymState_re e n ψ hψ)
  ext x y
  have hL : hayashiMean n ψ (gpsEst n) x y =
      ∫ v, (hayashiWeight n (opRe e n ψ) v : ℂ) * gpsEst n v (e x) (e y) ∂(uniformPure (Fin D)) := by
    simp only [hayashiMean, opIntegral, Matrix.smul_apply, smul_eq_mul]
    rw [integral_uniformPure_re e he]
    simp only [hayashiWeight_re, gpsEst_re]
  rw [hL, ← marginal1_re e n ψ x y, ← h57]
  simp only [hayashiMean, opIntegral, Matrix.smul_apply, smul_eq_mul]

end Transport


section Final

lemma integrable_cont {c : Type} [Fintype c] [DecidableEq c] (F : (c → ℂ) → ℂ)
    (hF : Continuous F) : Integrable F (uniformPure c) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hF.aestronglyMeasurable (continuous_orbit c _).aemeasurable]
    exact (hF.comp (continuous_orbit c _)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma cont_weight_gps {c : Type} [Fintype c] [DecidableEq c] (n : ℕ) (ψ : Op (Word c n))
    (x y : c) : Continuous fun u : c → ℂ => (hayashiWeight n ψ u : ℂ) * gpsEst n u x y := by
  have h1 : Continuous fun u : c → ℂ => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  have h2 : Continuous fun u : c → ℂ => gpsEst n u x y := by
    simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
    fun_prop
  unfold hayashiWeight
  exact (Complex.continuous_ofReal.comp (continuous_const.mul
    (Complex.continuous_re.comp h1))).mul h2

lemma hayashiMean_traceB1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (ψ : Op (Word (a × b) n)) :
    hayashiMean n ψ (fun v => traceB1 (gpsEst n v)) = traceB1 (hayashiMean n ψ (gpsEst n)) := by
  ext i j
  simp only [hayashiMean, opIntegral, traceB1, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finset_sum]
  intro z _
  exact integrable_cont _ (cont_weight_gps n ψ (i, z) (j, z))

end Final

section Index

variable {a b : Type} [Fintype a] [Fintype b]

/-- Splitting a word over `a × b` into its two components. -/
def wsplitG (a b : Type) (m : ℕ) : Word (a × b) m ≃ Word a m × Word b m where
  toFun w := (fun t => (w t).1, fun t => (w t).2)
  invFun p := fun t => (p.1 t, p.2 t)
  left_inv w := by funext t; simp
  right_inv p := by ext <;> simp

lemma joinAt_pair {m : ℕ} (i : a) (z0 : b) (yA : Word a (m - 1)) (yB : Word b (m - 1)) :
    joinAt (n := m) 1 (fun _ => (i, z0)) (fun s => (yA s, yB s)) =
      fun t => (joinAt (n := m) 1 (fun _ => i) yA t, joinAt (n := m) 1 (fun _ => z0) yB t) := by
  funext t
  simp only [joinAt]
  split_ifs <;> rfl

lemma joinAt_bij {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (fun p : b × Word b (m - 1) => joinAt (n := m) 1 (fun _ => p.1) p.2) := by
  constructor
  · rintro ⟨z0, yB⟩ ⟨z0', yB'⟩ hzz
    simp only at hzz
    have h0 := congrFun hzz ⟨0, by omega⟩
    simp only [joinAt, show (0 : ℕ) < 1 from Nat.one_pos, dif_pos] at h0
    have h1 : yB = yB' := by
      funext s
      have := congrFun hzz ⟨s.val + 1, by have := s.isLt; omega⟩
      simp only [joinAt] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      have e : (⟨s.val + 1 - 1, by have := s.isLt; omega⟩ : Fin (m - 1)) = s := by
        ext; simp
      rw [e] at this
      exact this
    rw [h0, h1]
  · intro zz
    refine ⟨(zz ⟨0, by omega⟩, fun s => zz ⟨s.val + 1, by have := s.isLt; omega⟩), ?_⟩
    funext t
    simp only [joinAt]
    split_ifs with ht
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega

lemma traceB1_marginal1 (n : ℕ) (hn : 1 ≤ n) (X : Op (Word (a × b) n)) :
    traceB1 (marginal1 X) = ofOne (marginal 1 (partialTrace n X)) := by
  ext i j
  simp only [traceB1, marginal1, ofOne, marginal, partialTrace]
  -- left: split the remaining word
  have hL : ∀ z0 : b, ∑ z : Word (a × b) (n - 1), X (joinAt 1 (fun _ => (i, z0)) z)
      (joinAt 1 (fun _ => (j, z0)) z) =
      ∑ yA : Word a (n - 1), ∑ yB : Word b (n - 1),
        X (fun t => (joinAt (n := n) 1 (fun _ => i) yA t, joinAt (n := n) 1 (fun _ => z0) yB t))
          (fun t => (joinAt (n := n) 1 (fun _ => j) yA t, joinAt (n := n) 1 (fun _ => z0) yB t)) := by
    intro z0
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (wsplitG a b (n - 1)).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [wsplitG, Equiv.coe_fn_symm_mk]
    rw [joinAt_pair, joinAt_pair]
  simp only [hL]
  -- right: split the purifying word
  have hR : ∀ yA : Word a (n - 1), ∑ zz : Word b n,
      X (fun t => (joinAt (n := n) 1 (fun _ => i) yA t, zz t))
        (fun t => (joinAt (n := n) 1 (fun _ => j) yA t, zz t)) =
      ∑ p : b × Word b (n - 1),
        X (fun t => (joinAt (n := n) 1 (fun _ => i) yA t, joinAt (n := n) 1 (fun _ => p.1) p.2 t))
          (fun t => (joinAt (n := n) 1 (fun _ => j) yA t, joinAt (n := n) 1 (fun _ => p.1) p.2 t)) := by
    intro yA
    exact (Fintype.sum_bijective _ (joinAt_bij hn) _ _ fun _ => rfl).symm
  simp only [hR, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end Index

section Main

theorem main (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    mixPlusMean T Tℓ ρ (fun _ v => traceB1 (gpsEst n v)) = ρ := by
  have hd : 1 ≤ d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    subst hd0
    have := hρ.2
    simp [Matrix.trace] at this
  have h62 := lemma_6_2 d n T Tℓ ρ hρ 1 le_rfl hn
  have key : ∀ L : PartIdx n d, wssProb T (tensorPower n ρ) L •
      hayashiMean n (tauState T Tℓ ρ L) (fun v => traceB1 (gpsEst n v)) =
      wssProb T (tensorPower n ρ) L • ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L))) := by
    intro L
    by_cases hw : wssProb T (tensorPower n ρ) L = 0
    · rw [hw, zero_smul, zero_smul]
    · congr 1
      have hcard : 1 ≤ Fintype.card (Fin d × Fin (height L.val)) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
          (by have := height_pos L.2 hn; omega))
      rw [hayashiMean_traceB1, lemma_5_7_gen hcard n hn _ (tau_sym T Tℓ ρ hρ hn L hw),
        traceB1_marginal1 n hn]
  unfold mixPlusMean wssMean
  simp only [key]
  unfold wssMean at h62
  have hsum : ∑ L : PartIdx n d, wssProb T (tensorPower n ρ) L •
      ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L))) =
      ofOne (∑ L : PartIdx n d, wssProb T (tensorPower n ρ) L •
        marginal 1 (partialTrace n (tauState T Tℓ ρ L))) := by
    ext i j
    simp only [ofOne, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsum, h62]
  ext i j
  simp [ofOne, tensorPower]

end Main

section Transport2

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma marginal_re (e : a ≃ b) (n k : ℕ) (ψ : Op (Word a n)) (x y : Word a k) :
    marginal k (opRe e n ψ) (fun t => e (x t)) (fun t => e (y t)) = marginal k ψ x y := by
  simp only [marginal, opRe]
  rw [← Equiv.sum_comp (wEq e (n - k))]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · funext t; simp only [joinAt, wEq, Equiv.coe_fn_mk]; split_ifs <;> simp
  · funext t; simp only [joinAt, wEq, Equiv.coe_fn_mk]; split_ifs <;> simp

lemma mul_perm_apply {c : Type} [Fintype c] [DecidableEq c] {m : ℕ} (M : Op (Word c m))
    (p : Equiv.Perm (Fin m)) (x y : Word c m) :
    (M * permMatrix (a := c) m p) x y = M x (y ∘ p.symm) := by
  simp only [Matrix.mul_apply, permMatrix, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma swapOp_re (e : a ≃ b) (x y : Word a 2) :
    swapOp a x y = swapOp b (fun t => e (x t)) (fun t => e (y t)) := by
  simp only [swapOp, permMatrix]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; rfl
  · intro h
    funext t
    have := congrFun h t
    simpa using this

lemma sos_re (e : a ≃ b) (M : Op (Word b 2)) (hM : M ∈ SoS b) :
    (fun x y : Word a 2 => M (fun t => e (x t)) (fun t => e (y t))) ∈ SoS a := by
  obtain ⟨N, w, X, hwX, rfl⟩ := hM
  refine ⟨N, w, fun k => (X k).submatrix e e, fun k => ⟨(hwX k).1, (hwX k).2.submatrix e⟩, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensor2, Matrix.submatrix_apply]

/-- Lemma 5.8 for an arbitrary site type. -/
theorem lemma_5_8_gen (ha : 1 ≤ Fintype.card a) (n : ℕ) (hn : 1 ≤ n) (ψ : Op (Word a n))
    (hψ : IsSymState n ψ) :
    ∃ Lower ∈ SoS a,
      hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • marginal 2 ψ +
          ((n : ℂ)⁻¹) • ((tensor2 (marginal1 ψ) 1 + tensor2 1 (marginal1 ψ)) * swapOp a) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp a - Lower := by
  haveI : Nonempty a := Fintype.card_pos_iff.mp ha
  set D := Fintype.card a with hD
  haveI : Nonempty (Fin D) := ⟨⟨0, ha⟩⟩
  set e0 := Fintype.equivFin a
  set e : a ≃ Fin D := e0.trans (Equiv.swap (e0 (Classical.arbitrary a)) (Classical.arbitrary (Fin D)))
    with he_def
  have he : e.symm (Classical.arbitrary (Fin D)) = Classical.arbitrary a := by
    rw [Equiv.symm_apply_eq]
    simp [he_def]
  obtain ⟨Lw, hLw, h58⟩ := lemma_5_8 D n ha hn (opRe e n ψ) (isSymState_re e n ψ hψ)
  refine ⟨fun x y => Lw (fun t => e (x t)) (fun t => e (y t)), sos_re e Lw hLw, ?_⟩
  ext x y
  have hL : hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v)) x y =
      hayashiMean n (opRe e n ψ) (fun v => tensor2 (gpsEst n v) (gpsEst n v))
        (fun t => e (x t)) (fun t => e (y t)) := by
    simp only [hayashiMean, opIntegral, Matrix.smul_apply, smul_eq_mul]
    rw [integral_uniformPure_re e he]
    simp only [hayashiWeight_re, tensor2, gpsEst_re]
  have p1 : marginal 2 (opRe e n ψ) (fun t => e (x t)) (fun t => e (y t)) = marginal 2 ψ x y :=
    marginal_re e n 2 ψ x y
  have p2 : ((tensor2 (marginal1 (opRe e n ψ)) 1 + tensor2 1 (marginal1 (opRe e n ψ))) *
      swapOp (Fin D)) (fun t => e (x t)) (fun t => e (y t)) =
      ((tensor2 (marginal1 ψ) 1 + tensor2 1 (marginal1 ψ)) * swapOp a) x y := by
    unfold swapOp
    rw [mul_perm_apply, mul_perm_apply]
    simp only [Matrix.add_apply, tensor2, Function.comp_apply, Matrix.one_apply, e.apply_eq_iff_eq,
      marginal1_re]
  have p3 : swapOp (Fin D) (fun t => e (x t)) (fun t => e (y t)) = swapOp a x y :=
    (swapOp_re e x y).symm
  rw [hL, h58]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, p1, p2, p3]
  rfl

end Transport2

section Second

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma sum_word2 {c : Type} [Fintype c] (f : Word c 2 → ℂ) :
    ∑ z, f z = ∑ z0 : c, ∑ z1 : c, f ![z0, z1] := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (finTwoArrowEquiv c).symm]
  rfl

lemma cont_weight_gps2 {c : Type} [Fintype c] [DecidableEq c] (n : ℕ) (ψ : Op (Word c n))
    (x y x' y' : c) : Continuous fun u : c → ℂ =>
      (hayashiWeight n ψ u : ℂ) * (gpsEst n u x y * gpsEst n u x' y') := by
  have h1 : Continuous fun u : c → ℂ => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  have h2 : ∀ x y : c, Continuous fun u : c → ℂ => gpsEst n u x y := by
    intro x y
    simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
    fun_prop
  unfold hayashiWeight
  exact (Complex.continuous_ofReal.comp (continuous_const.mul
    (Complex.continuous_re.comp h1))).mul ((h2 x y).mul (h2 x' y'))

lemma hayashiMean_tensor2_traceB1 (n : ℕ) (ψ : Op (Word (a × b) n)) :
    hayashiMean n ψ (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
      partialTrace 2 (hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v))) := by
  ext i j
  simp only [hayashiMean, opIntegral, partialTrace, Matrix.smul_apply, smul_eq_mul, tensor2,
    traceB1]
  set F : (a × b → ℂ) → b → b → ℂ := fun u z0 z1 => (hayashiWeight n ψ u : ℂ) *
    (gpsEst n u (i 0, z0) (j 0, z0) * gpsEst n u (i 1, z1) (j 1, z1)) with hF
  have hint : ∀ z0 z1, Integrable (fun u => F u z0 z1) (uniformPure (a × b)) :=
    fun z0 z1 => integrable_cont _ (cont_weight_gps2 n ψ _ _ _ _)
  have hfun : ∀ u : a × b → ℂ, (hayashiWeight n ψ u : ℂ) *
      ((∑ z0, gpsEst n u (i 0, z0) (j 0, z0)) * (∑ z1, gpsEst n u (i 1, z1) (j 1, z1))) =
      ∑ z0, ∑ z1, F u z0 z1 := by
    intro u
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    rw [Finset.mul_sum]
  have e1 : (∫ u, (hayashiWeight n ψ u : ℂ) *
      ((∑ z0, gpsEst n u (i 0, z0) (j 0, z0)) * (∑ z1, gpsEst n u (i 1, z1) (j 1, z1)))
        ∂(uniformPure (a × b))) = ∫ u, ∑ z0, ∑ z1, F u z0 z1 ∂(uniformPure (a × b)) :=
    integral_congr_ae (Filter.Eventually.of_forall hfun)
  have e2 : ∫ u, ∑ z0, ∑ z1, F u z0 z1 ∂(uniformPure (a × b)) =
      ∑ z0, ∑ z1, ∫ u, F u z0 z1 ∂(uniformPure (a × b)) := by
    rw [integral_finset_sum _ fun z0 _ => integrable_finset_sum _ fun z1 _ => hint z0 z1]
    exact Finset.sum_congr rfl fun z0 _ => integral_finset_sum _ fun z1 _ => hint z0 z1
  rw [e1, e2, sum_word2]
  rfl

lemma tensor2_mul_swap_apply {c : Type} [Fintype c] [DecidableEq c] (X Y : Op c)
    (u v : Word c 2) : (tensor2 X Y * swapOp c) u v = X (u 0) (v 1) * Y (u 1) (v 0) := by
  unfold swapOp
  rw [mul_perm_apply]
  simp [tensor2, Equiv.swap_apply_of_ne_of_ne]

lemma ptr_tensor2_one_swap (M : Op (a × b)) :
    partialTrace 2 (tensor2 M 1 * swapOp (a × b)) = tensor2 (traceB1 M) 1 * swapOp a := by
  ext i j
  simp only [partialTrace, tensor2_mul_swap_apply, traceB1, Matrix.one_apply]
  rw [sum_word2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [Finset.sum_eq_single z0]
  · by_cases h : i 1 = j 0
    · simp [h]
    · simp [h]
  · intro z1 _ hz; simp [hz, Ne.symm hz]
  · simp

lemma ptr_one_tensor2_swap (M : Op (a × b)) :
    partialTrace 2 (tensor2 1 M * swapOp (a × b)) = tensor2 1 (traceB1 M) * swapOp a := by
  ext i j
  simp only [partialTrace, tensor2_mul_swap_apply, traceB1, Matrix.one_apply]
  rw [sum_word2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Prod.mk.injEq]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  rw [Finset.sum_eq_single z1]
  · by_cases h : i 0 = j 1
    · simp [h]
    · simp [h]
  · intro z0 _ hz; simp [hz, Ne.symm hz]
  · simp

lemma ptr_swap : partialTrace 2 (swapOp (a × b)) = (Fintype.card b : ℂ) • swapOp a := by
  ext i j
  have h1 : ∀ (u v : Word (a × b) 2), swapOp (a × b) u v = (1 * swapOp (a × b)) u v := by
    intro u v; rw [Matrix.one_mul]
  simp only [partialTrace, Matrix.smul_apply, smul_eq_mul]
  have h2 : ∀ (u v : Word a 2), swapOp a u v = (1 * swapOp a) u v := by
    intro u v; rw [Matrix.one_mul]
  have h3 : (1 : Op (Word (a × b) 2)) = tensor2 1 1 := by
    ext u v
    simp only [tensor2, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h]
      by_cases h0 : u 0 = v 0
      · rw [if_pos h0, one_mul, if_neg]
        intro h1'
        apply h
        funext t
        fin_cases t
        · exact h0
        · exact h1'
      · rw [if_neg h0, zero_mul]
  have h4 : (1 : Op (Word a 2)) = tensor2 1 1 := by
    ext u v
    simp only [tensor2, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h]
      by_cases h0 : u 0 = v 0
      · rw [if_pos h0, one_mul, if_neg]
        intro h1'
        apply h
        funext t
        fin_cases t
        · exact h0
        · exact h1'
      · rw [if_neg h0, zero_mul]
  simp only [h1, h2, h3, h4, tensor2_mul_swap_apply, Matrix.one_apply]
  rw [sum_word2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Prod.mk.injEq]
  have : ∀ z0 : b, ∑ z1 : b, ((if i 0 = j 1 ∧ z0 = z1 then (1:ℂ) else 0) *
      if i 1 = j 0 ∧ z1 = z0 then 1 else 0) =
      (if i 0 = j 1 then 1 else 0) * (if i 1 = j 0 then 1 else 0) := by
    intro z0
    rw [Finset.sum_eq_single z0]
    · simp [ite_and]
    · intro z1 _ hz; simp [Ne.symm hz]
    · simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Second

section Index2

variable {a b : Type} [Fintype a] [Fintype b]

lemma joinAt_pairK {m k : ℕ} (i : Word a k) (zz : Word b k) (yA : Word a (m - k))
    (yB : Word b (m - k)) :
    joinAt (n := m) k (fun t => (i t, zz t)) (fun s => (yA s, yB s)) =
      fun t => (joinAt (n := m) k i yA t, joinAt (n := m) k zz yB t) := by
  funext t
  simp only [joinAt]
  split_ifs <;> rfl

lemma joinAt_bijK {m k : ℕ} (hk : k ≤ m) :
    Function.Bijective (fun p : Word b k × Word b (m - k) => joinAt (n := m) k p.1 p.2) := by
  constructor
  · rintro ⟨z0, yB⟩ ⟨z0', yB'⟩ hzz
    simp only at hzz
    have h0 : z0 = z0' := by
      funext s
      have := congrFun hzz ⟨s.val, by have := s.isLt; omega⟩
      simp only [joinAt, dif_pos s.isLt] at this
      exact this
    have h1 : yB = yB' := by
      funext s
      have := congrFun hzz ⟨s.val + k, by have := s.isLt; omega⟩
      simp only [joinAt] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      have e : (⟨s.val + k - k, by have := s.isLt; omega⟩ : Fin (m - k)) = s := by
        ext; simp
      rw [e] at this
      exact this
    rw [h0, h1]
  · intro zz
    refine ⟨(fun s => zz ⟨s.val, by have := s.isLt; omega⟩,
      fun s => zz ⟨s.val + k, by have := s.isLt; omega⟩), ?_⟩
    funext t
    simp only [joinAt]
    split_ifs with ht
    · rfl
    · congr 1; ext; simp; omega

lemma ptr_marginal2 (n : ℕ) (hn : 2 ≤ n) (X : Op (Word (a × b) n)) :
    partialTrace 2 (marginal 2 X) = marginal 2 (partialTrace n X) := by
  ext i j
  simp only [marginal, partialTrace]
  have hL : ∀ zz : Word b 2, ∑ z : Word (a × b) (n - 2), X (joinAt 2 (fun t => (i t, zz t)) z)
      (joinAt 2 (fun t => (j t, zz t)) z) =
      ∑ yA : Word a (n - 2), ∑ yB : Word b (n - 2),
        X (fun t => (joinAt (n := n) 2 i yA t, joinAt (n := n) 2 zz yB t))
          (fun t => (joinAt (n := n) 2 j yA t, joinAt (n := n) 2 zz yB t)) := by
    intro zz
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (wsplitG a b (n - 2)).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [wsplitG, Equiv.coe_fn_symm_mk]
    rw [joinAt_pairK, joinAt_pairK]
  simp only [hL]
  have hR : ∀ yA : Word a (n - 2), ∑ ZZ : Word b n,
      X (fun t => (joinAt (n := n) 2 i yA t, ZZ t)) (fun t => (joinAt (n := n) 2 j yA t, ZZ t)) =
      ∑ p : Word b 2 × Word b (n - 2),
        X (fun t => (joinAt (n := n) 2 i yA t, joinAt (n := n) 2 p.1 p.2 t))
          (fun t => (joinAt (n := n) 2 j yA t, joinAt (n := n) 2 p.1 p.2 t)) := by
    intro yA
    exact (Fintype.sum_bijective _ (joinAt_bijK hn) _ _ fun _ => rfl).symm
  simp only [hR, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end Index2

section SoSlemmas

variable {a : Type} [Fintype a]

lemma sos_zero : (0 : Op (Word a 2)) ∈ SoS a :=
  ⟨0, fun _ => 0, fun _ => 0, fun k => k.elim0, by simp⟩

lemma sos_add {M1 M2 : Op (Word a 2)} (h1 : M1 ∈ SoS a) (h2 : M2 ∈ SoS a) : M1 + M2 ∈ SoS a := by
  obtain ⟨N1, w1, X1, hw1, rfl⟩ := h1
  obtain ⟨N2, w2, X2, hw2, rfl⟩ := h2
  refine ⟨N1 + N2, Fin.append w1 w2, Fin.append X1 X2, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]; exact hw1 i
    · simp only [Fin.append_right]; exact hw2 i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma sos_smul {M : Op (Word a 2)} (h : M ∈ SoS a) (c : ℝ) (hc : 0 ≤ c) :
    (c : ℂ) • M ∈ SoS a := by
  obtain ⟨N, w, X, hw, rfl⟩ := h
  refine ⟨N, fun k => c * w k, X, fun k => ⟨mul_nonneg hc (hw k).1, (hw k).2⟩, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  push_cast
  rfl

lemma sos_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (M : ι → Op (Word a 2))
    (hM : ∀ i, M i ∈ SoS a) : ∑ i ∈ s, (c i : ℂ) • M i ∈ SoS a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sos_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sos_add (sos_smul (hM i) (c i) (hc i)) ih

end SoSlemmas

section Lin

variable {a b : Type} [Fintype a] [Fintype b]

lemma ptr_add {m : ℕ} (X Y : Op (Word (a × b) m)) :
    partialTrace m (X + Y) = partialTrace m X + partialTrace m Y := by
  ext i j; simp only [partialTrace, Matrix.add_apply, Finset.sum_add_distrib]

lemma ptr_sub {m : ℕ} (X Y : Op (Word (a × b) m)) :
    partialTrace m (X - Y) = partialTrace m X - partialTrace m Y := by
  ext i j; simp only [partialTrace, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma ptr_smul {m : ℕ} (c : ℂ) (X : Op (Word (a × b) m)) :
    partialTrace m (c • X) = c • partialTrace m X := by
  ext i j; simp only [partialTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

end Lin

lemma tensorPower_two {a : Type} (X : Op a) : tensorPower 2 X = tensor2 X X := by
  ext i j
  simp [tensorPower, tensor2, Fin.prod_univ_two]

lemma ofOne_tensorPower_one {a : Type} (X : Op a) : ofOne (tensorPower 1 X) = X := by
  ext i j
  simp [ofOne, tensorPower]

lemma wssProb_nonneg {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d) : 0 ≤ wssProb T (tensorPower n ρ) L := by
  have hM : (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L).PosSemidef := by
    have h1 := ((tensorPower_psd ρ hρ.1).mul_mul_conjTranspose_same T.U)
    have := h1.mul_mul_conjTranspose_same (wssProj L)
    rwa [wssProj_herm] at this
  have hre : (wssProj L * (T.U * tensorPower n ρ * T.U.conjTranspose) * wssProj L).trace.re =
      wssProb T (tensorPower n ρ) L := by
    rw [wssProb, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hPP : wssProj (d := d) L * wssProj L = wssProj L := by
      unfold wssProj
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext x; split_ifs <;> simp
    rw [hPP]
    simp only [Matrix.mul_assoc]
  rw [← hre]
  exact (Complex.nonneg_iff.mp hM.trace_nonneg).1

section Main64

variable {d n : ℕ}

lemma per_lambda (hn : 1 ≤ n) (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (hd : 1 ≤ d) (L : PartIdx n d)
    (hw : wssProb T (tensorPower n ρ) L ≠ 0) :
    ∃ Low ∈ SoS (Fin d),
      hayashiMean n (tauState T Tℓ ρ L)
          (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • partialTrace 2 (marginal 2 (tauState T Tℓ ρ L)) +
          ((n : ℂ)⁻¹) • (tensor2 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) 1 *
              swapOp (Fin d) +
            tensor2 1 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) * swapOp (Fin d)) +
          ((height L.val : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Low := by
  have hcard : 1 ≤ Fintype.card (Fin d × Fin (height L.val)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (by have := height_pos L.2 hn; omega))
  obtain ⟨Low', hLow', h58⟩ := lemma_5_8_gen hcard n hn _ (tau_sym T Tℓ ρ hρ hn L hw)
  refine ⟨partialTrace 2 Low', proposition_2_1 d (height L.val) Low' hLow', ?_⟩
  rw [hayashiMean_tensor2_traceB1, h58, ptr_sub, ptr_add, ptr_add, ptr_smul, ptr_smul, ptr_smul,
    Matrix.add_mul, ptr_add, ptr_tensor2_one_swap, ptr_one_tensor2_swap, ptr_swap,
    traceB1_marginal1 n hn, Fintype.card_fin, smul_smul]
  congr 2
  field_simp

lemma tensor2_sum_left {a ι : Type} (s : Finset ι) (X : ι → Op a) (Y : Op a) :
    tensor2 (∑ i ∈ s, X i) Y = ∑ i ∈ s, tensor2 (X i) Y := by
  ext u v; simp [tensor2, Matrix.sum_apply, Finset.sum_mul]

lemma tensor2_sum_right {a ι : Type} (s : Finset ι) (X : Op a) (Y : ι → Op a) :
    tensor2 X (∑ i ∈ s, Y i) = ∑ i ∈ s, tensor2 X (Y i) := by
  ext u v; simp [tensor2, Matrix.sum_apply, Finset.mul_sum]

lemma tensor2_smul_left {a : Type} (c : ℂ) (X Y : Op a) : tensor2 (c • X) Y = c • tensor2 X Y := by
  ext u v; simp [tensor2, mul_assoc]

lemma tensor2_smul_right {a : Type} (c : ℂ) (X Y : Op a) : tensor2 X (c • Y) = c • tensor2 X Y := by
  ext u v; simp [tensor2]; ring

theorem main64 (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by
  have hd : 1 ≤ d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    subst hd0
    have := hρ.2
    simp [Matrix.trace] at this
  have hex : ∀ L : PartIdx n d, ∃ Low ∈ SoS (Fin d),
      wssProb T (tensorPower n ρ) L • hayashiMean n (tauState T Tℓ ρ L)
          (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        ((wssProb T (tensorPower n ρ) L : ℂ)) •
          ((((n : ℂ) - 1) / n) • partialTrace 2 (marginal 2 (tauState T Tℓ ρ L)) +
          ((n : ℂ)⁻¹) • (tensor2 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) 1 *
              swapOp (Fin d) +
            tensor2 1 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) * swapOp (Fin d)) +
          ((height L.val : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Low) := by
    intro L
    by_cases hw : wssProb T (tensorPower n ρ) L = 0
    · refine ⟨0, sos_zero, ?_⟩
      rw [hw]; simp
    · obtain ⟨Low, hLow, h⟩ := per_lambda hn T Tℓ ρ hρ hd L hw
      refine ⟨Low, hLow, ?_⟩
      rw [h, ← Complex.coe_smul]
  choose Low hLow hEq using hex
  refine ⟨∑ L, (wssProb T (tensorPower n ρ) L : ℂ) • Low L,
    sos_sum _ _ (fun L => wssProb_nonneg T ρ hρ L) _ hLow, ?_⟩
  unfold mixPlusMean wssMean
  rw [Finset.sum_congr rfl fun L _ => hEq L]
  have h1 := lemma_6_2 d n T Tℓ ρ hρ 1 le_rfl hn
  unfold wssMean at h1
  have hRsum : ∑ L, (wssProb T (tensorPower n ρ) L : ℂ) •
      ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L))) = ρ := by
    have e : ∑ L, (wssProb T (tensorPower n ρ) L : ℂ) •
        ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L))) =
        ofOne (∑ L, wssProb T (tensorPower n ρ) L •
          marginal 1 (partialTrace n (tauState T Tℓ ρ L))) := by
      ext i j
      simp only [ofOne, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [e, h1, ofOne_tensorPower_one]
  have hPsum : (((n : ℂ) - 1) / n) • tensor2 ρ ρ = (((n : ℂ) - 1) / n) •
      ∑ L, (wssProb T (tensorPower n ρ) L : ℂ) • partialTrace 2 (marginal 2 (tauState T Tℓ ρ L)) := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : n = 1 := by omega
      subst this
      simp
    · congr 1
      have h2 := lemma_6_2 d n T Tℓ ρ hρ 2 (by norm_num) hn2
      unfold wssMean at h2
      rw [← tensorPower_two, ← h2]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [ptr_marginal2 n hn2, Complex.coe_smul]
  have hEsum : (expectedHeight T ρ : ℂ) =
      ∑ L, (wssProb T (tensorPower n ρ) L : ℂ) * (height L.val : ℂ) := by
    unfold expectedHeight wssMean
    push_cast
    simp [smul_eq_mul]
  have hT1 : tensor2 ρ 1 = tensor2 (∑ L, (wssProb T (tensorPower n ρ) L : ℂ) •
      ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) 1 := by rw [hRsum]
  have hT2 : tensor2 1 ρ = tensor2 1 (∑ L, (wssProb T (tensorPower n ρ) L : ℂ) •
      ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) := by rw [hRsum]
  rw [hPsum, hT1, hT2, hEsum]
  ext i j
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_mul, tensor2_mul_swap_apply, Finset.sum_div, Finset.sum_mul, mul_add,
    Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  ring

end Main64

end T63

open MixedTomoReduction in
/-- Theorem 6.4 (p. 39): the second moment of `Mix⁺(A_GPS)`, with `E[ℓ(λ)]/n² · SWAP`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower :=
  T63.main64 hn T Tℓ ρ hρ
