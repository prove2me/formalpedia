-- Prove2me | solution 1 for ObfArbQC.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:17.4+00:00
-- url     : https://prove2.me/submissions/f5909bc7-5d59-4587-b7c0-e3551e0abf86

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Matrix ComplexOrder

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace L48Aux

/-! ### Right multiplication by coordinate unitaries -/

lemma geom_sum_two (m : ℕ) : ∀ k, k ≤ m →
    ∑ j ∈ Finset.range k, 2 ^ (m - 1 - j) = 2 ^ m - 2 ^ (m - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : 2 ^ (m - k) = 2 * 2 ^ (m - 1 - k) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : 2 ^ (m - (k + 1)) = 2 ^ (m - 1 - k) := by congr 1; omega
    have h3 : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2]; omega

lemma ones_not_mem_ancT (m n : ℕ) (hnm : n ≤ m) (z : Bits m)
    (hz : ∀ i : Fin m, (i : ℕ) < m - n → z i = true) : z ∉ ancT m n := by
  intro hmem
  simp only [ancT, lowCoords, Set.mem_ofPred_eq] at hmem
  have hge : 2 ^ m - 2 ^ n ≤ bval z := by
    unfold bval
    have hsub : ∑ i : Fin m, (if (i : ℕ) < m - n then 2 ^ (m - 1 - (i : ℕ)) else 0) ≤
        ∑ i : Fin m, (if z i then 2 ^ (m - 1 - (i : ℕ)) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (i : ℕ) < m - n
      · rw [if_pos hi, if_pos (hz i hi)]
      · rw [if_neg hi]; exact Nat.zero_le _
    refine le_trans ?_ hsub
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m - n then 2 ^ (m - 1 - i) else 0) m]
    rw [← Finset.sum_filter, show (Finset.range m).filter (fun i => i < m - n) = Finset.range (m - n) by
      ext i; simp; omega]
    rw [geom_sum_two m (m - n) (by omega), show m - (m - n) = n by omega]
  omega

lemma coord_col {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) (U : UGrp ι)
    (hU : IsCoordUnitary T U) (x : ι) (hx : x ∉ T) (y : ι) :
    (U : Op ι) y x = if y = x then 1 else 0 := by
  have h := congrFun (hU x hx) y
  simp only [Matrix.mulVec, dotProduct, ket] at h
  rw [Finset.sum_eq_single x] at h
  · simpa using h
  · intro b _ hb; simp [hb]
  · simp

lemma coord_fix_ancOnes (m n : ℕ) (hnm : n ≤ m) (U : UGrp (Bits m))
    (hU : IsCoordUnitary (ancT m n) U) (ρ : QOp n) :
    (U : QOp m) * ancOnes m ρ * (U : QOp m)ᴴ = ancOnes m ρ := by
  set S : Bits m → Prop := fun z => ∀ i : Fin m, (i : ℕ) < m - n → z i = true with hS
  have hcol : ∀ z, S z → ∀ y, (U : QOp m) y z = if y = z then 1 else 0 :=
    fun z hz y => coord_col _ U hU z (ones_not_mem_ancT m n hnm z hz) y
  have hA : ∀ z z', ¬ S z → ancOnes m ρ z z' = 0 := by
    intro z z' hz; simp only [ancOnes]; rw [if_neg]; intro h; exact hz h.1
  have hA' : ∀ z z', ¬ S z' → ancOnes m ρ z z' = 0 := by
    intro z z' hz; simp only [ancOnes]; rw [if_neg]; intro h; exact hz h.2
  have h1 : (U : QOp m) * ancOnes m ρ = ancOnes m ρ := by
    ext y z'
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hy : S y
      · rw [hcol y hy y, if_pos rfl, one_mul]
      · rw [hA y z' hy, mul_zero]
    · intro b _ hb
      by_cases hbS : S b
      · rw [hcol b hbS y, if_neg (Ne.symm hb), zero_mul]
      · rw [hA b z' hbS, mul_zero]
    · simp
  have h2 : ancOnes m ρ * (U : QOp m)ᴴ = ancOnes m ρ := by
    ext z y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hy : S y
      · rw [Matrix.conjTranspose_apply, hcol y hy y, if_pos rfl, star_one, mul_one]
      · rw [hA' z y hy, zero_mul]
    · intro b _ hb
      by_cases hbS : S b
      · rw [Matrix.conjTranspose_apply, hcol b hbS y, if_neg (Ne.symm hb), star_zero, mul_zero]
      · rw [hA' z b hbS, zero_mul]
    · simp
  rw [h1, h2]

/-! ### Left multiplication by `U ⊗ I` -/

lemma splitBits_apply (r n' : ℕ) (y : Bits (r + n')) :
    splitBits r n' y = (fun i => y (Fin.castAdd n' i), fun j => y (Fin.natAdd r j)) := by
  rfl

lemma joinLast_eq_split (r n' : ℕ) (u : Bits (r + n' - n')) (v : Bits n') :
    joinLast n' u v = (splitBits r n').symm (fun i => u (Fin.cast (by omega) i), v) := by
  rw [Equiv.eq_symm_apply, splitBits_apply]
  apply Prod.ext
  · funext i
    simp only [joinLast]
    have h' : ((Fin.castAdd n' i : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_pos h']
    congr 1
  · funext j
    simp only [joinLast]
    have h' : ¬ ((Fin.natAdd r j : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_neg h']
    congr 1; ext; simp

lemma kron_entry (r n' : ℕ) (U : QOp r) (B : QOp n') (a a1 : Bits r) (b b1 : Bits n') :
    kronBits U B ((splitBits r n').symm (a, b)) ((splitBits r n').symm (a1, b1)) = U a a1 * B b b1 := by
  simp [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

lemma sum_split (r n' : ℕ) (f : Bits (r + n') → ℂ) :
    ∑ z, f z = ∑ a, ∑ b, f ((splitBits r n').symm (a, b)) := by
  rw [← Equiv.sum_comp (splitBits r n').symm, Fintype.sum_prod_type]

lemma ptrace_split (r n' : ℕ) (Y : QOp (r + n')) (v v' : Bits n') :
    ptraceLast n' Y v v' = ∑ a : Bits r, Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')) := by
  unfold ptraceLast
  simp only [joinLast_eq_split]
  let e : Bits (r + n' - n') ≃ Bits r :=
    { toFun := fun u i => u (Fin.cast (by omega) i)
      invFun := fun a i => a (Fin.cast (by omega) i)
      left_inv := fun u => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact Equiv.sum_comp e (fun a => Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')))

lemma ptrace_kron (r n' : ℕ) (U : QOp r) (hU : star U * U = 1) (X : QOp (r + n')) :
    ptraceLast n' (kronBits U (1 : QOp n') * X * (kronBits U (1 : QOp n'))ᴴ) = ptraceLast n' X := by
  ext v v'
  rw [ptrace_split, ptrace_split]
  have hY : ∀ a, (kronBits U (1 : QOp n') * X * (kronBits U (1 : QOp n'))ᴴ)
      ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')) =
      ∑ a2, (∑ a1, U a a1 * X ((splitBits r n').symm (a1, v)) ((splitBits r n').symm (a2, v'))) *
        star (U a a2) := by
    intro a
    rw [Matrix.mul_apply, sum_split r n']
    refine Finset.sum_congr rfl (fun a2 _ => ?_)
    rw [Finset.sum_eq_single v']
    · rw [Matrix.mul_apply, sum_split r n', Matrix.conjTranspose_apply, kron_entry]
      simp only [Matrix.one_apply, if_true, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun a1 _ => ?_)
      rw [Finset.sum_eq_single v]
      · rw [kron_entry]; simp
      · intro b _ hb; rw [kron_entry]; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, kron_entry]
      simp [Ne.symm hb]
    · simp
  simp only [hY]
  have hUU : ∀ a1 a2, ∑ a, star (U a a2) * U a a1 = if a2 = a1 then 1 else 0 := by
    intro a1 a2
    have := congrFun (congrFun hU a2) a1
    rw [Matrix.mul_apply] at this
    simp only [Matrix.star_apply] at this
    rw [this, Matrix.one_apply]
  set Y : Bits r → Bits r → ℂ := fun a1 a2 =>
    X ((splitBits r n').symm (a1, v)) ((splitBits r n').symm (a2, v')) with hYdef
  have hstep : ∀ a, ∑ a2, (∑ a1, U a a1 * Y a1 a2) * star (U a a2) =
      ∑ a1, ∑ a2, Y a1 a2 * (star (U a a2) * U a a1) := by
    intro a
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    ring
  show ∑ a, ∑ a2, (∑ a1, U a a1 * Y a1 a2) * star (U a a2) = ∑ a1, Y a1 a1
  simp only [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a1 _ => ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hUU]
  rw [Finset.sum_eq_single a1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### Splitting bit strings -/

/-- The first `m − j` bits. -/
def fstBits {m : ℕ} (j : ℕ) (y : Bits m) : Bits (m - j) := fun i => y ⟨i, by omega⟩

lemma fst_joinLast {m j : ℕ} (u : Bits (m - j)) (v : Bits j) : fstBits j (joinLast j u v) = u := by
  funext i
  simp only [fstBits, joinLast]
  rw [dif_pos i.2]

lemma last_joinLast {m j : ℕ} (hj : j ≤ m) (u : Bits (m - j)) (v : Bits j) :
    lastBits j (joinLast (m := m) j u v) = v := by
  funext t
  simp only [lastBits, joinLast]
  have h1 : m - j + (t : ℕ) < m := by omega
  rw [dif_pos h1]
  rw [dif_neg (by simp)]
  congr 1; ext; simp

lemma joinLast_fst_last {m j : ℕ} (hj : j ≤ m) (y : Bits m) :
    joinLast j (fstBits j y) (lastBits j y) = y := by
  funext i
  simp only [joinLast, fstBits, lastBits]
  by_cases h : (i : ℕ) < m - j
  · rw [dif_pos h]
  · rw [dif_neg h]
    have h1 : m - j + ((i : ℕ) - (m - j)) < m := by omega
    rw [dif_pos h1]
    congr 1; ext; simp; omega

lemma sum_joinLast {m j : ℕ} (hj : j ≤ m) (f : Bits m → ℂ) :
    ∑ y, f y = ∑ u : Bits (m - j), ∑ v : Bits j, f (joinLast j u v) := by
  let e : Bits (m - j) × Bits j ≃ Bits m :=
    { toFun := fun p => joinLast j p.1 p.2
      invFun := fun y => (fstBits j y, lastBits j y)
      left_inv := fun p => by simp [fst_joinLast, last_joinLast hj]
      right_inv := fun y => joinLast_fst_last hj y }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-! ### A Kraus representation with at most `2^{n+n'}` operators -/

lemma kraus_square (n n' : ℕ) (Φ : Superop (Bits n) (Bits n')) (hΦ : IsCPTP Φ) :
    ∃ M : (Bits n' × Bits n) → Matrix (Bits n') (Bits n) ℂ,
      (∀ b b', ∑ e, ∑ a, star (M e a b) * M e a b' = if b = b' then 1 else 0) ∧
      (∀ ρ v v', Φ ρ v v' = ∑ b, ∑ b', ρ b b' * ∑ e, M e v b * star (M e v' b')) := by
  obtain ⟨K, Kr, hsum, hΦ⟩ := hΦ
  set vecK : Fin K → (Bits n' × Bits n) → ℂ := fun j p => Kr j p.1 p.2 with hvecK
  set C : Matrix (Bits n' × Bits n) (Bits n' × Bits n) ℂ :=
    ∑ j, Matrix.vecMulVec (vecK j) (star (vecK j)) with hCdef
  have hC : C.PosSemidef := Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_vecMulVec_self_star _)
  have hCe : ∀ a b a' b', C (a, b) (a', b') = ∑ j, Kr j a b * star (Kr j a' b') := by
    intro a b a' b'
    simp [hCdef, Matrix.sum_apply, Matrix.vecMulVec_apply, hvecK]
  have hH := hC.1
  set U := (hH.eigenvectorUnitary : Matrix (Bits n' × Bits n) (Bits n' × Bits n) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : C = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hC.eigenvalues_nonneg i
  set T := U * Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) with hT
  have hTT : T * Tᴴ = C := by
    rw [hspec, hT, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.star_eq_conjTranspose]
    have hd : Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext e
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 e)]
    rw [show U * Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        (Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ))) * star U) =
        U * (Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)))) * star U by
      simp only [Matrix.mul_assoc], hd]
  refine ⟨fun e a b => T (a, b) e, ?_, ?_⟩
  · intro b b'
    have h1 : ∀ a, ∑ e, star (T (a, b) e) * T (a, b') e = C (a, b') (a, b) := by
      intro a; rw [← hTT, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun e _ => ?_); rw [Matrix.conjTranspose_apply]; ring
    rw [Finset.sum_comm]
    simp only [h1, hCe]
    have h3 := congrFun (congrFun hsum b) b'
    rw [Matrix.sum_apply] at h3
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h3
    rw [Matrix.one_apply] at h3
    rw [← h3, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => ?_)); ring
  · intro ρ v v'
    rw [hΦ ρ]
    have h2 : ∀ b b', ∑ e, T (v, b) e * star (T (v', b') e) = ∑ j, Kr j v b * star (Kr j v' b') := by
      intro b b'; rw [← hCe, ← hTT, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun e _ => ?_); rw [Matrix.conjTranspose_apply]
    simp only [h2]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
      Finset.sum_congr rfl (fun j _ => ?_)))
    ring

lemma collapse {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α ↪ β) (x y : α → ℂ) :
    ∑ u, (∑ e, if ι e = u then x e else 0) * star (∑ e, if ι e = u then y e else 0) =
      ∑ e, x e * star (y e) := by
  have hz : ∀ u, u ∉ Finset.univ.map ι →
      (∑ e, if ι e = u then x e else 0) * star (∑ e, if ι e = u then y e else 0) = 0 := by
    intro u hu
    have h0 : ∀ e, ι e ≠ u := fun e he => hu (Finset.mem_map.2 ⟨e, Finset.mem_univ _, he⟩)
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) (fun u _ hu => hz u hu),
    Finset.sum_map]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hs : ∀ f : α → ℂ, (∑ e', if ι e' = ι e then f e' else 0) = f e := by
    intro f
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (ι.injective h))]
    · simp
  rw [hs x, hs y]

lemma ancCond_iff {m n : ℕ} (z : Bits m) :
    (∀ i : Fin m, (i : ℕ) < m - n → z i = true) ↔ fstBits n z = fun _ => true := by
  constructor
  · intro h; funext i; exact h ⟨i, by omega⟩ i.2
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [fstBits] using this

lemma extSet_nonempty (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) : (extSet r n n' Φ).Nonempty := by
  obtain ⟨M, hM1, hM2⟩ := kraus_square n n' Φ hΦ
  have hn'm : n' ≤ r + n' := by omega
  have hnm : n ≤ r + n' := by omega
  have hcard : Fintype.card (Bits n' × Bits n) ≤ Fintype.card (Bits (r + n' - n')) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- the Stinespring vectors
  obtain ⟨w, hw⟩ : ∃ w : Bits n → Bits (r + n') → ℂ, w = fun b y =>
    ∑ e, if ι e = fstBits n' y then M e (lastBits n' y) b else 0 := ⟨_, rfl⟩
  have hwj : ∀ b u v, w b (joinLast n' u v) = ∑ e, if ι e = u then M e v b else 0 := by
    intro b u v
    rw [hw]; simp only [fst_joinLast, last_joinLast hn'm]
  have hworth : ∀ b b', ∑ y, star (w b y) * w b' y = if b = b' then 1 else 0 := by
    intro b b'
    rw [sum_joinLast hn'm]
    simp only [hwj]
    rw [Finset.sum_comm]
    have : ∀ v, ∑ u : Bits (r + n' - n'), star (∑ e, if ι e = u then M e v b else 0) *
        (∑ e, if ι e = u then M e v b' else 0) = ∑ e, star (M e v b) * M e v b' := by
      intro v
      have := collapse ι (fun e => M e v b') (fun e => M e v b)
      calc ∑ u : Bits (r + n' - n'), star (∑ e, if ι e = u then M e v b else 0) *
            (∑ e, if ι e = u then M e v b' else 0)
          = ∑ u : Bits (r + n' - n'), (∑ e, if ι e = u then M e v b' else 0) *
              star (∑ e, if ι e = u then M e v b else 0) :=
            Finset.sum_congr rfl (fun u _ => mul_comm _ _)
        _ = ∑ e, M e v b' * star (M e v b) := this
        _ = ∑ e, star (M e v b) * M e v b' := Finset.sum_congr rfl (fun e _ => mul_comm _ _)
    simp only [this]
    rw [Finset.sum_comm]
    exact hM1 b b'
  -- the orthonormal basis extension
  set S : Set (Bits (r + n')) := {z | fstBits n z = fun _ => true} with hS
  obtain ⟨vfun, hvfun⟩ : ∃ vfun : Bits (r + n') → EuclideanSpace ℂ (Bits (r + n')),
      vfun = fun z => WithLp.toLp 2 (w (lastBits n z)) := ⟨_, rfl⟩
  have hinner : ∀ b b', inner ℂ (WithLp.toLp 2 (w b) : EuclideanSpace ℂ (Bits (r + n')))
      (WithLp.toLp 2 (w b')) = if b = b' then 1 else 0 := by
    intro b b'
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct, ← hworth]
    exact Finset.sum_congr rfl (fun y _ => by rw [Pi.star_apply, mul_comm])
  have hlb : ∀ z ∈ S, ∀ z' ∈ S, lastBits n z = lastBits n z' → z = z' := by
    intro z hz z' hz' heq
    have hz1 : fstBits n z = fun _ => true := hz
    have hz2 : fstBits n z' = fun _ => true := hz'
    rw [← joinLast_fst_last hnm z, ← joinLast_fst_last hnm z', hz1, hz2, heq]
  have horth : Orthonormal ℂ (S.domRestrict vfun) := by
    rw [orthonormal_iff_ite]
    intro z z'
    show inner ℂ (vfun z) (vfun z') = _
    rw [hvfun]
    simp only []
    rw [hinner]
    by_cases hzz : z = z'
    · subst hzz; simp
    · rw [if_neg hzz, if_neg]; intro heq; exact hzz (Subtype.ext (hlb z z.2 z' z'.2 heq))
  obtain ⟨bas, hbas⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Bits (r + n')) (Bits (r + n')) ℂ,
      V = Matrix.of fun y z => WithLp.ofLp (bas z) y := ⟨_, rfl⟩
  have hVu : V ∈ Matrix.unitaryGroup (Bits (r + n')) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext z z'
    have h1 := (orthonormal_iff_ite.1 bas.orthonormal) z z'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1, hV]
    simp only [Matrix.star_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
  have hVS : ∀ b y, V y (joinLast n (fun _ => true) b) = w b y := by
    intro b y
    have hmem : joinLast n (fun _ => true) b ∈ S := by
      show fstBits n _ = _; rw [fst_joinLast]
    rw [hV, Matrix.of_apply, hbas _ hmem, hvfun]
    simp only [WithLp.ofLp_toLp, last_joinLast hnm]
  refine ⟨⟨V, hVu⟩, ?_⟩
  intro ρ
  show extMap (r + n') n n' V ρ = Φ ρ
  have hA : ∀ u1 b u2 b', ancOnes (r + n') ρ (joinLast n u1 b) (joinLast n u2 b') =
      if u1 = (fun _ => true) ∧ u2 = (fun _ => true) then ρ b b' else 0 := by
    intro u1 b u2 b'
    simp only [ancOnes, ancCond_iff, fst_joinLast, last_joinLast hnm]
  have hVA : ∀ y b', (V * ancOnes (r + n') ρ) y (joinLast n (fun _ => true) b') =
      ∑ b, w b y * ρ b b' := by
    intro y b'
    rw [Matrix.mul_apply, sum_joinLast hnm, Finset.sum_eq_single (fun _ => true)]
    · refine Finset.sum_congr rfl (fun b _ => ?_); rw [hA, if_pos ⟨rfl, rfl⟩, hVS]
    · intro u1 _ hu1; apply Finset.sum_eq_zero; intro b _
      rw [hA, if_neg (fun h => hu1 h.1), mul_zero]
    · simp
  have hVA0 : ∀ y u2 b', u2 ≠ (fun _ => true) →
      (V * ancOnes (r + n') ρ) y (joinLast n u2 b') = 0 := by
    intro y u2 b' hu2
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
    rw [← joinLast_fst_last hnm z, hA, if_neg (fun h => hu2 h.2), mul_zero]
  have hVAV : ∀ y y', (V * ancOnes (r + n') ρ * Vᴴ) y y' =
      ∑ b, ∑ b', w b y * ρ b b' * star (w b' y') := by
    intro y y'
    rw [Matrix.mul_apply, sum_joinLast hnm, Finset.sum_eq_single (fun _ => true)]
    · simp only [hVA, Matrix.conjTranspose_apply, hVS, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro u2 _ hu2
      apply Finset.sum_eq_zero; intro b' _
      rw [hVA0 y u2 b' hu2, zero_mul]
    · simp
  ext v v'
  simp only [extMap, ptraceLast, hVAV]
  rw [hM2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  simp only [hwj]
  rw [← collapse ι (fun e => M e v b) (fun e => M e v' b'), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

end L48Aux

open L48Aux

theorem solution (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) :
    (extSet r n n' Φ).Nonempty ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U : UGrp (Bits r), kronIdU n' U * V ∈ extSet r n n' Φ) ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U' : UGrp (Bits (r + n')),
      IsCoordUnitary (ancT (r + n') n) U' → V * U' ∈ extSet r n n' Φ) := by
  refine ⟨extSet_nonempty r n n' h Φ hΦ, ?_, ?_⟩
  · intro V hV U ρ
    have hU : star (U : QOp r) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hcoe : ((kronIdU n' U * V : UGrp (Bits (r + n'))) : QOp (r + n')) =
        kronBits (U : QOp r) (1 : QOp n') * (V : QOp (r + n')) := rfl
    show extMap (r + n') n n' ((kronIdU n' U * V : UGrp (Bits (r + n'))) : QOp (r + n')) ρ = Φ ρ
    rw [hcoe]
    unfold extMap
    rw [Matrix.conjTranspose_mul,
      show kronBits (U : QOp r) (1 : QOp n') * (V : QOp (r + n')) * ancOnes (r + n') ρ *
        ((V : QOp (r + n'))ᴴ * (kronBits (U : QOp r) (1 : QOp n'))ᴴ) =
        kronBits (U : QOp r) (1 : QOp n') * ((V : QOp (r + n')) * ancOnes (r + n') ρ *
          (V : QOp (r + n'))ᴴ) * (kronBits (U : QOp r) (1 : QOp n'))ᴴ by
        simp only [Matrix.mul_assoc],
      ptrace_kron r n' (U : QOp r) hU]
    exact hV ρ
  · intro V hV U' hU' ρ
    show extMap (r + n') n n' ((V * U' : UGrp (Bits (r + n'))) : QOp (r + n')) ρ = Φ ρ
    have hcoe : ((V * U' : UGrp (Bits (r + n'))) : QOp (r + n')) =
        (V : QOp (r + n')) * (U' : QOp (r + n')) := rfl
    rw [hcoe]
    unfold extMap
    rw [Matrix.conjTranspose_mul,
      show (V : QOp (r + n')) * (U' : QOp (r + n')) * ancOnes (r + n') ρ *
        ((U' : QOp (r + n'))ᴴ * (V : QOp (r + n'))ᴴ) =
        (V : QOp (r + n')) * ((U' : QOp (r + n')) * ancOnes (r + n') ρ * (U' : QOp (r + n'))ᴴ) *
          (V : QOp (r + n'))ᴴ by simp only [Matrix.mul_assoc],
      coord_fix_ancOnes (r + n') n (by omega) U' hU' ρ]
    exact hV ρ
