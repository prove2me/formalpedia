-- Prove2me | solution 2 for QubitTracking.Supplement.theorem_9_3
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:21.46253+00:00
-- url     : https://prove2.me/submissions/2dc7a42c-49f7-446b-81b9-551a7ab83783

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_d3.hex_be.Def_QubitTracking_sched95
import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92
import Definitions.hex_37.hex_fb.Def_QubitTracking_Supplement_ndDist95

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- inverse matrix of an element of GL -/
def Ui (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := ((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))

def Um (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := (U : Matrix (Fin d) (Fin d) (ZMod 2))

lemma Ui_mul (U : GL (Fin d) (ZMod 2)) : Ui U * Um U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Um_mul (U : GL (Fin d) (ZMod 2)) : Um U * Ui U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Ui_mulVec_Um (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Ui U *ᵥ (Um U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Ui_mul, Matrix.one_mulVec]

lemma Um_mulVec_Ui (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Um U *ᵥ (Ui U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Um_mul, Matrix.one_mulVec]

lemma col_eq (U : GL (Fin d) (ZMod 2)) (j : Fin d) :
    (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) = Um U *ᵥ Pi.single j 1 := by
  ext i; simp [Um, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- membership in `colSpan` in `U⁻¹`-coordinates. -/
lemma mem_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (s : Bits (Fin d)) :
    s ∈ colSpan U k ↔ ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0 := by
  constructor
  · intro hs
    let P : Submodule (ZMod 2) (Bits (Fin d)) :=
      { carrier := {s | ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0}
        add_mem' := by
          intro a b ha hb i hi
          simp [Matrix.mulVec_add, ha i hi, hb i hi]
        zero_mem' := by intro i _; simp
        smul_mem' := by
          intro c a ha i hi
          simp [Matrix.mulVec_smul, ha i hi] }
    have : colSpan U k ≤ P := by
      unfold colSpan
      rw [Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩
      intro i hi
      show (Ui U *ᵥ _) i = 0
      rw [col_eq, Ui_mulVec_Um]
      have : i ≠ j := by
        intro h; subst h; omega
      simp [Pi.single_apply, this]
    exact this hs
  · intro h
    have hs : s = ∑ j : Fin d, (Ui U *ᵥ s) j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
      ext i
      conv_lhs => rw [← Um_mulVec_Ui U s]
      simp [Um, Matrix.mulVec, dotProduct, mul_comm]
    rw [hs]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (j : ℕ) < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (by omega)]; simp

/-- membership in the dual of `colSpan` -/
lemma mem_perp_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (z : Bits (Fin d)) :
    z ∈ perp (colSpan U k) ↔ ∀ j : Fin d, (j : ℕ) < k → ((Um U)ᵀ *ᵥ z) j = 0 := by
  constructor
  · intro h j hj
    have := h _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
  · intro h s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro x ⟨j, hj, rfl⟩
      have := h j hj
      simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
    · simp
    · intro x y _ _ hx hy; simp [dotProduct_add, hx, hy]
    · intro a x _ hx; simp [dotProduct_smul, hx]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- block indices -/
def i1 (a b c : ℕ) (hd : a + b + c = d) (i : Fin a) : Fin d := ⟨i, by omega⟩
def i2 (a b c : ℕ) (hd : a + b + c = d) (i : Fin b) : Fin d := ⟨a + i, by omega⟩
def i3 (a b c : ℕ) (hd : a + b + c = d) (i : Fin c) : Fin d := ⟨a + b + i, by omega⟩

/-- the block equivalence -/
def blockEquiv (a b c : ℕ) (hd : a + b + c = d) : Fin a ⊕ Fin b ⊕ Fin c ≃ Fin d :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

lemma blockEquiv_inl (a b c : ℕ) (hd : a + b + c = d) (i : Fin a) :
    blockEquiv a b c hd (Sum.inl i) = i1 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i1, finSumFinEquiv]

lemma blockEquiv_inr_inl (a b c : ℕ) (hd : a + b + c = d) (i : Fin b) :
    blockEquiv a b c hd (Sum.inr (Sum.inl i)) = i2 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i2, finSumFinEquiv]

lemma blockEquiv_inr_inr (a b c : ℕ) (hd : a + b + c = d) (i : Fin c) :
    blockEquiv a b c hd (Sum.inr (Sum.inr i)) = i3 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i3, finSumFinEquiv]; omega

lemma sum_blocks {M : Type*} [AddCommMonoid M] (a b c : ℕ) (hd : a + b + c = d) (f : Fin d → M) :
    ∑ i, f i = (∑ j : Fin a, f (i1 a b c hd j)) + (∑ j : Fin b, f (i2 a b c hd j)) +
      ∑ j : Fin c, f (i3 a b c hd j) := by
  rw [← (blockEquiv a b c hd).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [blockEquiv_inl, blockEquiv_inr_inl, blockEquiv_inr_inr, add_assoc]

/-- every index is in a block -/
lemma blocks_cases (a b c : ℕ) (hd : a + b + c = d) (i : Fin d) :
    (∃ j, i = i1 a b c hd j) ∨ (∃ j, i = i2 a b c hd j) ∨ ∃ j, i = i3 a b c hd j := by
  obtain ⟨x, rfl⟩ := (blockEquiv a b c hd).surjective i
  rcases x with j | j | j
  · exact Or.inl ⟨j, blockEquiv_inl a b c hd j⟩
  · exact Or.inr (Or.inl ⟨j, blockEquiv_inr_inl a b c hd j⟩)
  · exact Or.inr (Or.inr ⟨j, blockEquiv_inr_inr a b c hd j⟩)

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

lemma blk_i1 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin nh) :
    blk (d := d) a b c (i1 nh ne ns hd j) = a j := by
  simp [blk, i1]

lemma blk_i2 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ne) :
    blk (d := d) a b c (i2 nh ne ns hd j) = b j := by
  have h1 : ¬ (nh + (j : ℕ) < nh) := by omega
  have h2 : nh + (j : ℕ) < nh + ne := by omega
  simp [blk, i2, h1, h2]

lemma blk_val3 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ns)
    (i : Fin d) (hi : (i : ℕ) = nh + ne + j) : blk (d := d) a b c i = c j := by
  simp only [blk]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg c (Fin.ext (by simp; omega))

lemma blk_i3 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ns) :
    blk (d := d) a b c (i3 nh ne ns hd j) = c j :=
  blk_val3 nh ne ns a b c j _ rfl

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma dot_transpose_mulVec (M : Matrix (Fin d) (Fin d) (ZMod 2)) (s y : Bits (Fin d)) :
    s ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ s) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma sub_blk_mem (nh ne ns : ℕ) (hd : nh + ne + ns = d) (c : Bits (Fin d)) (x : Bits (Fin ne))
    (v' : Bits (Fin ns)) :
    (∀ i : Fin d, nh ≤ (i : ℕ) →
      c i - blk (nh := nh) (ns := ns) 0 x 0 i - blk (nh := nh) (ne := ne) 0 0 v' i = 0) ↔
    (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := h (i2 nh ne ns hd i) (by simp [i2])
      rw [blk_i2, blk_i2] at this
      simpa [sub_eq_zero] using this
    · have := h (i3 nh ne ns hd k) (by simp [i3]; omega)
      rw [blk_i3, blk_i3] at this
      simpa [sub_eq_zero] using this
  · rintro ⟨hx, hv⟩ i hi
    rcases blocks_cases nh ne ns hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [i1] at hi; omega
    · rw [blk_i2, blk_i2, hx]; simp
    · rw [blk_i3, blk_i3, hv]; simp

lemma anchorVec_eq (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    anchorVec ne nh ns U u' v' (x, b) =
      if (∀ i, (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧ (∀ k, (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k)
      then ((Real.sqrt 2 : ℂ) ^ (ne + nh))⁻¹ *
        sgn (∑ j, (Ui U *ᵥ b) (i1 nh ne ns hd j) * u' j) else 0 := by
  classical
  set c := Ui U *ᵥ b with hc
  have hs : Ui U *ᵥ (b - (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ blk (nh := nh) (ns := ns) 0 x 0
      - anchorV nh ne ns U v') = c - blk (nh := nh) (ns := ns) 0 x 0 - blk (nh := nh) (ne := ne) 0 0 v' := by
    have : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_sub]
    have h2 : (U : Matrix (Fin d) (Fin d) (ZMod 2)) = Um U := rfl
    rw [h2, Ui_mulVec_Um, Ui_mulVec_Um]
  unfold anchorVec
  simp only
  have hmem : (b - (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ blk (nh := nh) (ns := ns) 0 x 0
      - anchorV nh ne ns U v') ∈ anchorS nh U ↔
      (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k := by
    unfold anchorS
    rw [mem_colSpan_iff, hs, ← sub_blk_mem nh ne ns hd]
    simp
  by_cases h : (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k
  · rw [if_pos (hmem.2 h), if_pos h]
    congr 2
    unfold anchorU
    have hU : (((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))ᵀ) = (Ui U)ᵀ := rfl
    rw [hU, dot_transpose_mulVec, hs, dotProduct, sum_blocks nh ne ns hd]
    simp [blk_i1, blk_i2, blk_i3]
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- `c ↦ U c` as an equivalence -/
def mulVecEquiv (U : GL (Fin d) (ZMod 2)) : Bits (Fin d) ≃ Bits (Fin d) where
  toFun c := Um U *ᵥ c
  invFun b := Ui U *ᵥ b
  left_inv c := Ui_mulVec_Um U c
  right_inv b := Um_mulVec_Ui U b

lemma sgn_one : sgn (1 : ZMod 2) = -1 := by
  unfold sgn
  have : (1 : ZMod 2).val = 1 := rfl
  rw [this]; simp

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by
  unfold sgn
  have : (0 : ZMod 2).val = 0 := rfl
  rw [this]; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, sgn_zero, sgn_one]

lemma sum_zero_of_flip (f : Bits (Fin d) → ℂ) (e : Bits (Fin d)) (h : ∀ c, f (c + e) = - f c) :
    ∑ c, f c = 0 := by
  have h1 : ∑ c, f (c + e) = ∑ c, f c :=
    Fintype.sum_equiv (Equiv.addRight e) (fun c => f (c + e)) f (fun c => rfl)
  have h2 : ∑ c, f (c + e) = - ∑ c, f c := by simp [h]
  have : (2 : ℂ) * ∑ c, f c = 0 := by linear_combination (-1 : ℂ) * h1 + h2
  simpa using this

lemma clause1 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d))
    (h : anchorVec ne nh ns U u' v' (x, b) ≠ 0) :
    b - anchorV nh ne ns U v' ∈ anchorT nh ne U := by
  rw [anchorVec_eq ne nh ns hd] at h
  have hc : (∀ i, (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧ ∀ k, (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k := by
    by_contra hn; rw [if_neg hn] at h; exact h rfl
  unfold anchorT
  rw [mem_colSpan_iff]
  intro i hi
  have : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
  rw [this, Matrix.mulVec_sub, Ui_mulVec_Um]
  rcases blocks_cases nh ne ns hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [i1] at hi; omega
  · simp [i2] at hi; omega
  · simp [blk_i3, hc.2 j]

lemma clause2 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (z : Bits (Fin d))
    (h : (∑ b, hadamard (Fin d) z b * anchorVec ne nh ns U u' v' (x, b)) ≠ 0) :
    z - anchorU nh ne ns U u' ∈ perp (anchorS nh U) := by
  classical
  by_contra hn
  apply h
  unfold anchorS at hn
  rw [mem_perp_colSpan_iff] at hn
  push_neg at hn
  obtain ⟨j, hj, hne⟩ := hn
  have hjk : ∃ k : Fin nh, j = i1 nh ne ns hd k := ⟨⟨j, hj⟩, Fin.ext rfl⟩
  obtain ⟨k, rfl⟩ := hjk
  set g := (Um U)ᵀ *ᵥ z with hg
  have hgk : g (i1 nh ne ns hd k) + u' k = 1 := by
    have : ((Um U)ᵀ *ᵥ (z - anchorU nh ne ns U u')) (i1 nh ne ns hd k) = g (i1 nh ne ns hd k) - u' k := by
      have h0 : anchorU nh ne ns U u' = (Ui U)ᵀ *ᵥ blk (nh := nh) (ne := ne) (ns := ns) u' 0 0 := rfl
      rw [Matrix.mulVec_sub, h0, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Ui_mul]
      simp [blk_i1]
      rfl
    rw [this] at hne
    revert hne; generalize g (i1 nh ne ns hd k) = a; generalize u' k = b
    revert a b; decide
  simp_rw [anchorVec_eq ne nh ns hd]
  rw [← (mulVecEquiv U).sum_comp]
  apply sum_zero_of_flip _ (Pi.single (i1 nh ne ns hd k) 1)
  intro c
  have hdot : ∀ c' : Bits (Fin d), z ⬝ᵥ (Um U *ᵥ c') = g ⬝ᵥ c' := by
    intro c'
    have := dot_transpose_mulVec ((Um U)ᵀ) z c'
    simpa [hg] using this
  set e : Bits (Fin d) := Pi.single (i1 nh ne ns hd k) 1 with he
  have hi1 : ∀ j : Fin nh, (c + e) (i1 nh ne ns hd j) = c (i1 nh ne ns hd j) + if j = k then 1 else 0 := by
    intro j
    simp only [he, Pi.add_apply, Pi.single_apply]
    congr 1
    by_cases hjk : j = k
    · subst hjk; simp
    · have : i1 nh ne ns hd j ≠ i1 nh ne ns hd k := by
        intro h'; apply hjk; apply Fin.ext; simpa [i1] using congrArg Fin.val h'
      simp [this, hjk]
  have hi2 : ∀ i, (c + e) (i2 nh ne ns hd i) = c (i2 nh ne ns hd i) := by
    intro i
    have : i2 nh ne ns hd i ≠ i1 nh ne ns hd k := by
      intro h'; have := congrArg Fin.val h'; simp [i1, i2] at this; omega
    simp [he, Pi.single_apply, this]
  have hi3 : ∀ i, (c + e) (i3 nh ne ns hd i) = c (i3 nh ne ns hd i) := by
    intro i
    have : i3 nh ne ns hd i ≠ i1 nh ne ns hd k := by
      intro h'; have := congrArg Fin.val h'; simp [i1, i3] at this; omega
    simp [he, Pi.single_apply, this]
  have hdotadd : g ⬝ᵥ (c + e) = g ⬝ᵥ c + g (i1 nh ne ns hd k) := by
    rw [dotProduct_add, he, dotProduct_single]; simp
  have hsum : ∑ j, (c + e) (i1 nh ne ns hd j) * u' j = (∑ j, c (i1 nh ne ns hd j) * u' j) + u' k := by
    simp [hi1, add_mul, Finset.sum_add_distrib, ite_mul]
  have hsg : sgn (g (i1 nh ne ns hd k)) * sgn (u' k) = -1 := by
    rw [← sgn_add, hgk, sgn_one]
  simp only [mulVecEquiv, Equiv.coe_fn_mk, Ui_mulVec_Um, hadamard, hdot, hdotadd, hi2, hi3, hsum]
  split_ifs with hc
  · rw [sgn_add, sgn_add]
    have : sgn (g ⬝ᵥ c) * sgn (g (i1 nh ne ns hd k)) * (sgn (∑ j, c (i1 nh ne ns hd j) * u' j) * sgn (u' k))
        = - (sgn (g ⬝ᵥ c) * sgn (∑ j, c (i1 nh ne ns hd j) * u' j)) := by
      linear_combination (sgn (g ⬝ᵥ c) * sgn (∑ j, c (i1 nh ne ns hd j) * u' j)) * hsg
    linear_combination ((Real.sqrt 2 : ℂ) ^ Fintype.card (Fin d))⁻¹ * ((Real.sqrt 2 : ℂ) ^ (ne + nh))⁻¹ * this
  · simp

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- The block reversal permutation of `Fin d`: sends the right-hand block coordinates
`(ns, ne, nh)` to the left-hand `(nh, ne, ns)` coordinates. -/
def piF (nh ne ns : ℕ) (hd : nh + ne + ns = d) : Fin d ≃ Fin d where
  toFun j := ⟨if (j : ℕ) < ns then j + nh + ne else if (j : ℕ) < ns + ne then j - ns + nh else j - ns - ne,
    by have := j.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if (i : ℕ) < nh then i + ns + ne else if (i : ℕ) < nh + ne then i - nh + ns else i - nh - ne,
    by have := i.isLt; split_ifs <;> omega⟩
  left_inv j := by
    apply Fin.ext
    have := j.isLt
    simp only
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    simp only
    split_ifs <;> omega

lemma piF_i1 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin ns) :
    piF nh ne ns hd (i1 ns ne nh hd' j) = i3 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i1, i3]; omega

lemma piF_i2 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin ne) :
    piF nh ne ns hd (i2 ns ne nh hd' j) = i2 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i2]; omega

lemma piF_i3 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin nh) :
    piF nh ne ns hd (i3 ns ne nh hd' j) = i1 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i3, i1]; split_ifs <;> omega

lemma piF_lt (nh ne ns : ℕ) (hd : nh + ne + ns = d) (j : Fin d) :
    ((j : ℕ) < ns + ne ↔ nh ≤ ((piF nh ne ns hd j : Fin d) : ℕ)) := by
  have := j.isLt; simp [piF]; split_ifs <;> omega

lemma piF_lt' (nh ne ns : ℕ) (hd : nh + ne + ns = d) (j : Fin d) :
    ((j : ℕ) < ns ↔ nh + ne ≤ ((piF nh ne ns hd j : Fin d) : ℕ)) := by
  have := j.isLt; simp [piF]; split_ifs <;> omega

/-- the matrix of `U''` -/
def Mm (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => Ui U (π j) i

def Mi (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun j l => Um U l (π j)

lemma Mm_mul_Mi (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Mm U π * Mi U π = 1 := by
  ext i l
  rw [Matrix.mul_apply]
  calc ∑ j, Mm U π i j * Mi U π j l = ∑ j, Ui U (π j) i * Um U l (π j) := rfl
    _ = ∑ k, Ui U k i * Um U l k := π.sum_comp (fun k => Ui U k i * Um U l k)
    _ = ∑ k, Um U l k * Ui U k i := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    _ = (Um U * Ui U) l i := (Matrix.mul_apply).symm
    _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) i l := by
      rw [Um_mul]; simp [Matrix.one_apply, eq_comm]

lemma Mi_mul_Mm (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Mi U π * Mm U π = 1 := by
  ext j j'
  rw [Matrix.mul_apply]
  calc ∑ i, Mi U π j i * Mm U π i j' = ∑ i, Um U i (π j) * Ui U (π j') i := rfl
    _ = ∑ i, Ui U (π j') i * Um U i (π j) := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    _ = (Ui U * Um U) (π j') (π j) := (Matrix.mul_apply).symm
    _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) j j' := by
      rw [Ui_mul]
      by_cases hj : j = j'
      · subst hj; simp
      · have : π j' ≠ π j := fun h' => hj (π.injective h').symm
        simp [Matrix.one_apply, this, hj]

/-- `U''` of the duality -/
def U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : GL (Fin d) (ZMod 2) :=
  ⟨Mm U π, Mi U π, Mm_mul_Mi U π, Mi_mul_Mm U π⟩

lemma Um_U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Um (U2 U π) = Mm U π := rfl
lemma Ui_U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Ui (U2 U π) = Mi U π := rfl

lemma U2_apply_T (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) (z : Bits (Fin d)) (j : Fin d) :
    ((Um (U2 U π))ᵀ *ᵥ z) j = (Ui U *ᵥ z) (π j) := by
  simp [Um_U2, Mm, Matrix.mulVec, dotProduct, mul_comm]

lemma U2_injective (π : Fin d ≃ Fin d) : Function.Injective (fun U : GL (Fin d) (ZMod 2) => U2 U π) := by
  intro U1 U2' h
  have h1 : Mm U1 π = Mm U2' π := congrArg (fun V => Um V) h
  have h2 : Ui U1 = Ui U2' := by
    ext k i
    have := congrFun (congrFun h1 i) (π.symm k)
    simpa [Mm] using this
  have h3 : U1⁻¹ = U2'⁻¹ := Units.ext h2
  exact inv_injective h3

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

lemma T1 (U : GL (Fin d) (ZMod 2)) :
    perp (anchorT ns ne (U2 U (piF nh ne ns hd))) = anchorS nh U := by
  ext z
  unfold anchorT anchorS
  rw [mem_perp_colSpan_iff, mem_colSpan_iff]
  simp only [U2_apply_T]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := (piF nh ne ns hd).surjective i
    exact h j (by rwa [piF_lt nh ne ns hd j])
  · intro h j hj
    exact h _ ((piF_lt nh ne ns hd j).1 hj)

lemma T2 (U : GL (Fin d) (ZMod 2)) :
    perp (anchorS ns (U2 U (piF nh ne ns hd))) = anchorT nh ne U := by
  ext z
  unfold anchorT anchorS
  rw [mem_perp_colSpan_iff, mem_colSpan_iff]
  simp only [U2_apply_T]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := (piF nh ne ns hd).surjective i
    exact h j (by rwa [piF_lt' nh ne ns hd j])
  · intro h j hj
    exact h _ ((piF_lt' nh ne ns hd j).1 hj)

lemma T3 (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) :
    anchorV ns ne nh (U2 U (piF nh ne ns hd)) u' = anchorU nh ne ns U u' := by
  ext i
  have hd' : ns + ne + nh = d := by omega
  have h0 : anchorV ns ne nh (U2 U (piF nh ne ns hd)) u' =
      Um (U2 U (piF nh ne ns hd)) *ᵥ blk (nh := ns) (ne := ne) 0 0 u' := rfl
  have h1 : anchorU nh ne ns U u' = (Ui U)ᵀ *ᵥ blk (nh := nh) (ne := ne) (ns := ns) u' 0 0 := rfl
  rw [h0, h1, Um_U2]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_blocks ns ne nh hd', sum_blocks nh ne ns hd]
  simp only [Mm, blk_i1, blk_i2, blk_i3, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    piF_i3 nh ne ns hd hd', Matrix.transpose_apply]
  simp [mul_comm]

lemma T4 (U : GL (Fin d) (ZMod 2)) (v' : Bits (Fin ns)) :
    anchorU ns ne nh (U2 U (piF nh ne ns hd)) v' = anchorV nh ne ns U v' := by
  ext i
  have hd' : ns + ne + nh = d := by omega
  have h0 : anchorU ns ne nh (U2 U (piF nh ne ns hd)) v' =
      (Ui (U2 U (piF nh ne ns hd)))ᵀ *ᵥ blk (nh := ns) (ne := ne) (ns := nh) v' 0 0 := rfl
  have h1 : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
  rw [h0, h1, Ui_U2]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_blocks ns ne nh hd', sum_blocks nh ne ns hd]
  simp only [Mi, blk_i1, blk_i2, blk_i3, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    piF_i1 nh ne ns hd hd', Matrix.transpose_apply, add_zero]

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma card_bits (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℂ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma char_sum (n : ℕ) (a : Bits (Fin n)) :
    ∑ p : Bits (Fin n), sgn (a ⬝ᵥ p) = if a = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [sgn_zero, card_bits]
  · rw [if_neg ha]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hk1 : a k = 1 := by rcases zmod2_cases (a k) with h | h; exact absurd h hk; exact h
    apply sum_zero_of_flip _ (Pi.single k 1)
    intro p
    rw [dotProduct_add, dotProduct_single, hk1, sgn_add]
    simp [sgn_one]

/-- block vectors as an equivalence -/
def blkEquiv (a b c : ℕ) (hd : a + b + c = d) :
    Bits (Fin a) × Bits (Fin b) × Bits (Fin c) ≃ Bits (Fin d) where
  toFun p := blk (d := d) p.1 p.2.1 p.2.2
  invFun v := (fun j => v (i1 a b c hd j), fun j => v (i2 a b c hd j), fun j => v (i3 a b c hd j))
  left_inv p := by
    obtain ⟨p1, p2, p3⟩ := p
    simp [blk_i1, blk_i2, blk_i3]
  right_inv v := by
    ext i
    rcases blocks_cases a b c hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [blk_i1]
    · simp [blk_i2]
    · simp [blk_i3]


lemma kron_apply (ne : ℕ) (ψ : Bits (Fin ne) × Bits (Fin d) → ℂ) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ ψ) (x, b) =
      ∑ z : Bits (Fin ne), ∑ w : Bits (Fin d), hadamard (Fin ne) x z * hadamard (Fin d) b w * ψ (z, w) := by
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]

lemma T5 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
        anchorVec ne ns nh (U2 U (piF nh ne ns hd)) v' u') (x, b) =
      anchorVec ne nh ns U u' v' (x, b) := by
  classical
  have hd' : ns + ne + nh = d := by omega
  set π := piF nh ne ns hd with hπ
  set U'' := U2 U π with hU''
  set c := Ui U *ᵥ b with hc
  rw [kron_apply, anchorVec_eq ne nh ns hd]
  -- reindex the inner sum
  have step1 : ∀ z : Bits (Fin ne), ∑ w : Bits (Fin d), hadamard (Fin ne) x z * hadamard (Fin d) b w *
      anchorVec ne ns nh U'' v' u' (z, w) =
      ∑ pqr : Bits (Fin ns) × Bits (Fin ne) × Bits (Fin nh),
        hadamard (Fin ne) x z * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) pqr.1 pqr.2.1 pqr.2.2) *
          anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) pqr.1 pqr.2.1 pqr.2.2) := by
    intro z
    exact ((blkEquiv ns ne nh hd').trans (mulVecEquiv U'')).sum_comp
      (fun w => hadamard (Fin ne) x z * hadamard (Fin d) b w * anchorVec ne ns nh U'' v' u' (z, w)) |>.symm
  simp_rw [step1]
  rw [Finset.sum_comm]
  have hψ : ∀ (z : Bits (Fin ne)) (p : Bits (Fin ns)) (q : Bits (Fin ne)) (r : Bits (Fin nh)),
      anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) p q r) =
        if q = z ∧ r = u' then ((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v') else 0 := by
    intro z p q r
    rw [anchorVec_eq ne ns nh hd', Ui_mulVec_Um]
    simp only [blk_i1, blk_i2, blk_i3]
    by_cases h : q = z ∧ r = u'
    · rw [if_pos h, if_pos (by exact ⟨fun i => by rw [h.1], fun k => by rw [h.2]⟩)]; rfl
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h ⟨funext h1, funext h2⟩
  have hz : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)) (r : Bits (Fin nh)),
      ∑ z : Bits (Fin ne), hadamard (Fin ne) x z * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q r) *
          anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) p q r) =
        if r = u' then hadamard (Fin ne) x q * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q r) *
          (((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v')) else 0 := by
    intro p q r
    simp_rw [hψ]
    rw [Finset.sum_eq_single q]
    · by_cases hr : r = u' <;> simp [hr]
    · intro z _ hzq
      have : ¬ (q = z) := fun h => hzq h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ q) h
  simp_rw [hz]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  set cl : Bits (Fin ns) := fun j => c (i3 nh ne ns hd j) with hcl
  set cm : Bits (Fin ne) := fun j => c (i2 nh ne ns hd j) with hcm
  set cf : Bits (Fin nh) := fun j => c (i1 nh ne ns hd j) with hcf
  have hb : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)),
      b ⬝ᵥ (Um U'' *ᵥ blk (d := d) p q u') = cl ⬝ᵥ p + cm ⬝ᵥ q + cf ⬝ᵥ u' := by
    intro p q
    have := dot_transpose_mulVec ((Um U'')ᵀ) b (blk (d := d) p q u')
    rw [Matrix.transpose_transpose] at this
    rw [this]
    simp only [dotProduct]
    rw [sum_blocks ns ne nh hd']
    simp only [U2_apply_T, blk_i1, blk_i2, blk_i3, hU'', hπ, piF_i1 nh ne ns hd hd',
      piF_i2 nh ne ns hd hd', piF_i3 nh ne ns hd hd', hcl, hcm, hcf, hc]
  have hr2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hr0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (Real.sqrt 2) ≠ 0 := by positivity
    exact_mod_cast this
  have hconst : (((Real.sqrt 2 : ℂ)) ^ ne)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ d)⁻¹ *
      (((Real.sqrt 2 : ℂ)) ^ (ne + ns))⁻¹ * (2 : ℂ) ^ ns * (2 : ℂ) ^ ne =
      (((Real.sqrt 2 : ℂ)) ^ (ne + nh))⁻¹ := by
    rw [← hd, ← hr2, ← pow_mul, ← pow_mul]
    field_simp
    ring
  have hterm : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)),
      hadamard (Fin ne) x q * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q u') *
          (((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v')) =
      ((((Real.sqrt 2 : ℂ)) ^ ne)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ d)⁻¹ *
          (((Real.sqrt 2 : ℂ)) ^ (ne + ns))⁻¹ * sgn (cf ⬝ᵥ u')) *
        ((sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v')) * (sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q))) := by
    intro p q
    simp only [hadamard, Fintype.card_fin, hb, sgn_add]
    ring
  simp_rw [hterm]
  have hfac : ∀ (K : ℂ) (A : Bits (Fin ns) → ℂ) (B : Bits (Fin ne) → ℂ),
      ∑ p, ∑ q, K * (A p * B q) = K * ((∑ p, A p) * (∑ q, B q)) := by
    intro K A B
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
  refine (hfac _ (fun p => sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v')) (fun q => sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q))).trans ?_
  have hA : ∑ p : Bits (Fin ns), sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v') = if cl = v' then (2 : ℂ) ^ ns else 0 := by
    have : ∀ p : Bits (Fin ns), sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v') = sgn ((cl + v') ⬝ᵥ p) := by
      intro p
      rw [add_dotProduct, sgn_add, dotProduct_comm p v']
    simp_rw [this]
    rw [char_sum]
    have h2 : cl + v' = 0 ↔ cl = v' := by
      constructor
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).1 (congrFun h j)
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j)
    simp only [h2]
  have hB : ∑ q : Bits (Fin ne), sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q) = if cm = x then (2 : ℂ) ^ ne else 0 := by
    have : ∀ q : Bits (Fin ne), sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q) = sgn ((x + cm) ⬝ᵥ q) := by
      intro q
      rw [add_dotProduct, sgn_add]
    simp_rw [this]
    rw [char_sum]
    have h2 : x + cm = 0 ↔ cm = x := by
      constructor
      · intro h; funext j; exact ((zmod2_add_eq_zero _ _).1 (congrFun h j)).symm
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j).symm
    simp only [h2]
  rw [hA, hB]
  have hcond : ((∀ (i : Fin ne), (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧
      ∀ (k : Fin ns), (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k) ↔ (cm = x ∧ cl = v') := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext h1, funext h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i => congrFun h1 i, fun k => congrFun h2 k⟩
  by_cases h1 : cm = x
  · by_cases h2 : cl = v'
    · rw [if_pos (hcond.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, ← hconst]
      show _ = _ * sgn (cf ⬝ᵥ u')
      ring
    · rw [if_neg (fun h => h2 (hcond.1 h).2), if_neg h2]; simp
  · rw [if_neg (fun h => h1 (hcond.1 h).1), if_neg h1]; simp

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking

open Dev.F45 in
theorem chk_fact_4_5 (ne nh ns d : ℕ) (hd : nh + ne + ns = d) :
    (∀ (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne))
        (b : Bits (Fin d)),
        anchorVec ne nh ns U u' v' (x, b) ≠ 0 → b - anchorV nh ne ns U v' ∈ anchorT nh ne U) ∧
    (∀ (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne))
        (z : Bits (Fin d)),
        (∑ b, hadamard (Fin d) z b * anchorVec ne nh ns U u' v' (x, b)) ≠ 0 →
          z - anchorU nh ne ns U u' ∈ perp (anchorS nh U)) ∧
    (∀ F : Submodule (ZMod 2) (Bits (Fin d)) × Submodule (ZMod 2) (Bits (Fin d)) × Bits (Fin d) ×
        Bits (Fin d) × Matrix (Bits (Fin ne) × Bits (Fin d)) (Bits (Fin ne) × Bits (Fin d)) ℂ → ℝ,
      avg (fun ω : GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns) =>
          F (anchorS nh ω.1, anchorT nh ne ω.1, anchorU nh ne ns ω.1 ω.2.1,
            anchorV nh ne ns ω.1 ω.2.2, proj (anchorVec ne nh ns ω.1 ω.2.1 ω.2.2))) =
        avg (fun ω : GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh) =>
          F (perp (anchorT ns ne ω.1), perp (anchorS ns ω.1), anchorV ns ne nh ω.1 ω.2.2,
            anchorU ns ne nh ω.1 ω.2.1,
            proj (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
              anchorVec ne ns nh ω.1 ω.2.1 ω.2.2)))) := by
  refine ⟨fun U u' v' x b h => clause1 ne nh ns hd U u' v' x b h,
    fun U u' v' x z h => clause2 ne nh ns hd U u' v' x z h, ?_⟩
  intro F
  classical
  let φ : GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns) →
      GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh) :=
    fun ω => (U2 ω.1 (piF nh ne ns hd), ω.2.2, ω.2.1)
  have hinj : Function.Injective φ := by
    rintro ⟨U1, a1, b1⟩ ⟨U2', a2, b2⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := U2_injective (piF nh ne ns hd) h1
    subst this; subst h2; subst h3; rfl
  have hcard : Fintype.card (GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns)) =
      Fintype.card (GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh)) := by
    simp only [Fintype.card_prod]; ring
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩
  unfold avg
  rw [← hcard, ← hbij.sum_comp]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  obtain ⟨U, u', v'⟩ := ω
  have hvec : kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
      anchorVec ne ns nh (U2 U (piF nh ne ns hd)) v' u' = anchorVec ne nh ns U u' v' := by
    funext p; obtain ⟨x, b⟩ := p
    exact T5 ne nh ns hd U u' v' x b
  show F _ = F _
  simp only [φ]
  rw [T1 nh ne ns hd, T2 nh ne ns hd, T3 nh ne ns hd, T4 nh ne ns hd, hvec]

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

end Norm

section Run

variable {β : Type} [Fintype β] {γ : Type}

/-- Apply the matrices `M g` for `g` in the list, first element first. -/
noncomputable def run (M : γ → Matrix β β ℂ) (L : List γ) (ψ : β → ℂ) : β → ℂ :=
  L.foldl (fun v g => M g *ᵥ v) ψ

lemma run_nil (M : γ → Matrix β β ℂ) (ψ : β → ℂ) : run M [] ψ = ψ := rfl

lemma run_cons (M : γ → Matrix β β ℂ) (g : γ) (L : List γ) (ψ : β → ℂ) :
    run M (g :: L) ψ = run M L (M g *ᵥ ψ) := rfl

lemma run_append (M : γ → Matrix β β ℂ) (L L' : List γ) (ψ : β → ℂ) :
    run M (L ++ L') ψ = run M L' (run M L ψ) := by
  simp [run, List.foldl_append]

lemma foldl_mul_mulVec [DecidableEq β] (M : γ → Matrix β β ℂ) (L : List γ)
    (A : Matrix β β ℂ) (ψ : β → ℂ) :
    (L.foldl (fun acc g => M g * acc) A) *ᵥ ψ = run M L (A *ᵥ ψ) := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, ih, run_cons, mulVec_mulVec]

end Run

section Local

variable {ι : Type}

/-- `M` acts only on the wires in `T`. -/
structure Loc (T : ι → Prop) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  supp : ∀ f g, M f g ≠ 0 → ∀ i, ¬ T i → f i = g i
  inv : ∀ f g f' g', (∀ i, ¬ T i → f i = g i) → (∀ i, ¬ T i → f' i = g' i) →
    (∀ i, T i → f' i = f i) → (∀ i, T i → g' i = g i) → M f g = M f' g'

variable [Fintype ι] [DecidableEq ι]

end Local

section Gates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma onWires_loc {k : ℕ} (w : Fin k → ι) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    Loc (fun i => ∃ j, w j = i) (onWires w U) := by
  constructor
  · intro f g h i hi
    unfold onWires at h
    split_ifs at h with hc
    · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · exact absurd rfl h
  · intro f g f' g' h h' hf hg
    have e1 : f' ∘ w = f ∘ w := funext (fun j => hf _ ⟨j, rfl⟩)
    have e2 : g' ∘ w = g ∘ w := funext (fun j => hg _ ⟨j, rfl⟩)
    unfold onWires
    rw [if_pos (fun i hi => h i (fun ⟨j, hj⟩ => hi j hj)),
      if_pos (fun i hi => h' i (fun ⟨j, hj⟩ => hi j hj)), e1, e2]

/-- The basis-state permutation of a query. -/
def tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) : Bits ι :=
  f + fun i => ∑ j, if out j = i then h (f ∘ inp) j else 0

lemma tau_off {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) (i : ι) (hi : ∀ j, out j ≠ i) : tau h inp out f i = f i := by
  simp [tau, hi]

lemma tau_out {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hout : Function.Injective out) (f : Bits ι) (j : Fin c) :
    tau h inp out f (out j) = f (out j) + h (f ∘ inp) j := by
  simp [tau, hout.eq_iff]

lemma tau_inp {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) : tau h inp out f ∘ inp = f ∘ inp := by
  funext j
  refine tau_off h inp out f (inp j) (fun j' hj' => ?_)
  have := @hw (Sum.inr j') (Sum.inl j) hj'
  simp at this

lemma tau_tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) :
    tau h inp out (tau h inp out f) = f := by
  have e := tau_inp h inp out hw f
  funext i
  show tau h inp out f i + (∑ j, if out j = i then h (tau h inp out f ∘ inp) j else 0) = f i
  rw [e]
  show f i + (∑ j, if out j = i then h (f ∘ inp) j else 0) +
    (∑ j, if out j = i then h (f ∘ inp) j else 0) = f i
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma queryMat_mulVec {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (ψ : Bits ι → ℂ) :
    queryMat h inp out *ᵥ ψ = fun f => ψ (tau h inp out f) := by
  classical
  have hout : Function.Injective out := fun x y hxy => by
    have := @hw (Sum.inr x) (Sum.inr y) hxy
    simpa using this
  have char : ∀ f g : Bits ι, ((∀ i, (∀ j, out j ≠ i) → f i = g i) ∧
      (∀ j, f (out j) = g (out j) + h (g ∘ inp) j)) ↔ g = tau h inp out f := by
    intro f g
    constructor
    · rintro ⟨h1, h2⟩
      have : f = tau h inp out g := by
        funext i
        by_cases hi : ∃ j, out j = i
        · obtain ⟨j, rfl⟩ := hi
          rw [tau_out h inp out hout]; exact h2 j
        · have hi' : ∀ j, out j ≠ i := fun j hj => hi ⟨j, hj⟩
          rw [tau_off h inp out g i hi']; exact h1 i hi'
      rw [this, tau_tau h inp out hw]
    · rintro rfl
      refine ⟨fun i hi => (tau_off h inp out f i hi).symm, fun j => ?_⟩
      rw [tau_out h inp out hout, tau_inp h inp out hw, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
  funext f
  simp only [mulVec, dotProduct, queryMat]
  rw [Finset.sum_eq_single (tau h inp out f)]
  · rw [if_pos ((char f _).2 rfl), one_mul]
  · intro g _ hg
    rw [if_neg (fun hc => hg ((char f g).1 hc)), zero_mul]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

end Gates

end QubitTracking.Dev.Q713BCore
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking.Dev.Q713BCore

/-! ## Action of gates on states `φ ⊗ |β⟩` on `(A ⊕ V) ⊕ R` -/

section Gen

variable {A V R : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R]

/-- The "quantum" part (on `A` and `V`) of a basis label. -/
def qp (f : Bits (A ⊕ (V ⊕ R))) : Bits A × Bits V :=
  (fun a => f (Sum.inl a), fun v => f (Sum.inr (Sum.inl v)))

def rp (f : Bits (A ⊕ (V ⊕ R))) : Bits R := fun r => f (Sum.inr (Sum.inr r))

def mk (a : Bits A) (z : Bits V) (β : Bits R) : Bits (A ⊕ (V ⊕ R)) :=
  Sum.elim a (Sum.elim z β)

/-- The state `φ` on `A ⊕ V` with the remaining wires in the basis state `β`. -/
noncomputable def St (φ : Bits A × Bits V → ℂ) (β : Bits R) : Bits (A ⊕ (V ⊕ R)) → ℂ :=
  fun f => φ (qp f) * (if rp f = β then 1 else 0)

abbrev rw' (r : R) : A ⊕ (V ⊕ R) := Sum.inr (Sum.inr r)
abbrev vw (v : V) : A ⊕ (V ⊕ R) := Sum.inr (Sum.inl v)

/-- XOR contribution of an output register `ro` carrying value `e`. -/
def shiftv {k : ℕ} (ro : Fin k → R) (e : Bits (Fin k)) : Bits R :=
  fun r => ∑ j, if ro j = r then e j else 0

omit [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype R] in
lemma shiftv_off {k : ℕ} (ro : Fin k → R) (e : Bits (Fin k)) (r : R) (h : ∀ j, ro j ≠ r) :
    shiftv ro e r = 0 := by
  simp [shiftv, h]

omit [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype R] in
lemma shiftv_on {k : ℕ} (ro : Fin k → R) (hro : Function.Injective ro) (e : Bits (Fin k))
    (j : Fin k) : shiftv ro e (ro j) = e j := by
  simp [shiftv, hro.eq_iff]

omit [Fintype R] [DecidableEq R] in
lemma bits_add_add (a b : Bits R) : a + b + b = a := by
  funext r
  show a r + b r + b r = a r
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma queryMat_St {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c))
    (inp : Fin a → A ⊕ (V ⊕ R)) (ro : Fin c → R) (hro : Function.Injective ro)
    (hinp : Function.Injective inp) (hd : ∀ j k, inp j ≠ rw' (ro k))
    (φ : Bits A × Bits V → ℂ) (β : Bits R) (e : Bits (Fin c))
    (he : ∀ f : Bits (A ⊕ (V ⊕ R)), φ (qp f) ≠ 0 → (∀ r, (∀ k, ro k ≠ r) → rp f r = β r) →
      h (f ∘ inp) = e) :
    queryMat h inp (fun k => rw' (ro k)) *ᵥ St φ β = St φ (β + shiftv ro e) := by
  classical
  have hw : Function.Injective (Sum.elim inp (fun k => (rw' (ro k) : A ⊕ (V ⊕ R)))) := by
    refine Function.Injective.sumElim hinp (fun x y hxy => hro ?_) hd
    simpa [rw'] using hxy
  rw [queryMat_mulVec h _ _ hw]
  funext f
  set o : Fin c → A ⊕ (V ⊕ R) := fun k => rw' (ro k) with ho
  have hq : qp (tau h inp o f) = qp f := by
    unfold qp
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · exact tau_off h inp o f _ (fun j => by simp [ho, rw'])
    · exact tau_off h inp o f _ (fun j => by simp [ho, rw'])
  have hr : rp (tau h inp o f) = rp f + shiftv ro (h (f ∘ inp)) := by
    funext r
    show f (Sum.inr (Sum.inr r)) + (∑ j, if o j = Sum.inr (Sum.inr r) then h (f ∘ inp) j else 0)
      = f (Sum.inr (Sum.inr r)) + shiftv ro (h (f ∘ inp)) r
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [ho, rw']
  unfold St
  rw [hq, hr]
  by_cases h0 : φ (qp f) = 0
  · simp [h0]
  congr 1
  refine if_congr ?_ rfl rfl
  by_cases hoff : ∀ r, (∀ k, ro k ≠ r) → rp f r = β r
  · rw [he f h0 hoff]
    constructor
    · intro hh
      rw [← hh, bits_add_add]
    · intro hh
      rw [hh, bits_add_add]
  · refine iff_of_false (fun hh => hoff (fun r hr' => ?_)) (fun hh => hoff (fun r hr' => ?_))
    · have := congrFun hh r
      simpa [shiftv_off ro _ r hr'] using this
    · have := congrFun hh r
      simpa [shiftv_off ro _ r hr'] using this

/-! ### CNOT -/

lemma if_congr' {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {α : Type*} {a b : α}
    (h : P ↔ Q) : (if P then a else b) = if Q then a else b := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun q => hp (h.2 q))]

/-- The CNOT matrix: control the first, target the second qubit. -/
noncomputable def cnotM : Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ :=
  queryMat (fun q : Bits (Fin 1) => q) (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))

lemma unitary_of_iso {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (h : Mᴴ * M = 1) :
    M ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact h

lemma cnot_wires_inj : Function.Injective
    (Sum.elim (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · rw [Subsingleton.elim x y]
  · simp at h
  · simp at h
  · rw [Subsingleton.elim x y]

lemma cnotM_unitary : cnotM ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ := by
  refine unitary_of_iso _ ?_
  set τ := tau (fun q : Bits (Fin 1) => q) (fun _ : Fin 1 => (0 : Fin 2))
    (fun _ : Fin 1 => (1 : Fin 2)) with hτ
  have hinv : ∀ f, τ (τ f) = f := fun f => tau_tau _ _ _ cnot_wires_inj f
  have hM : ∀ f g, cnotM f g = if g = τ f then 1 else 0 := by
    intro f g
    have := congrFun (queryMat_mulVec (fun q : Bits (Fin 1) => q) (fun _ : Fin 1 => (0 : Fin 2))
      (fun _ : Fin 1 => (1 : Fin 2)) cnot_wires_inj (Pi.single g 1)) f
    rw [mulVec_single_one] at this
    rw [show cnotM f g = (Pi.single g (1 : ℂ) : Bits (Fin 2) → ℂ) (τ f) from this, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  ext g g'
  rw [mul_apply]
  simp only [conjTranspose_apply, hM]
  rw [Finset.sum_eq_single (τ g)]
  · rw [hinv, if_pos rfl, star_one, one_mul, one_apply]
    exact if_congr eq_comm rfl rfl
  · intro f _ hf
    rw [if_neg, star_zero, zero_mul]
    intro hg
    exact hf (by rw [hg, hinv])
  · simp

noncomputable def cnotU : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := ⟨cnotM, cnotM_unitary⟩

lemma onWires_cnot {ι : Type} [Fintype ι] [DecidableEq ι] (c t : ι) (hct : c ≠ t) :
    onWires (pairWires c t) cnotM =
      queryMat (fun q : Bits (Fin 1) => q) (fun _ : Fin 1 => c) (fun _ : Fin 1 => t) := by
  classical
  ext f g
  unfold onWires cnotM queryMat
  have hw : ∀ i : ι, (∀ j, pairWires c t j ≠ i) ↔ i ≠ c ∧ i ≠ t := by
    intro i
    simp [pairWires, Fin.forall_fin_two, eq_comm]
  have h2 : ∀ i : Fin 2, (∀ _j : Fin 1, (1 : Fin 2) ≠ i) ↔ i = 0 := by
    intro i
    fin_cases i <;> simp
  rw [← ite_and]
  refine if_congr' ?_
  simp only [hw, h2]
  constructor
  · rintro ⟨h0, h1, h3⟩
    refine ⟨fun i hi => ?_, fun _ => ?_⟩
    · by_cases hc : i = c
      · subst hc
        exact h1 0 rfl
      · exact h0 i ⟨hc, (hi 0).symm⟩
    · exact h3 0
  · rintro ⟨h0, h1⟩
    refine ⟨fun i hi => h0 i (fun _ => hi.2.symm), fun i hi => ?_, fun _ => ?_⟩
    · subst hi
      exact h0 c (fun _ => hct.symm)
    · exact h1 0

lemma cnot_St (c t : R) (hct : c ≠ t) (φ : Bits A × Bits V → ℂ) (β : Bits R) :
    onWires (pairWires (rw' c : A ⊕ (V ⊕ R)) (rw' t)) cnotM *ᵥ St φ β =
      St φ (β + shiftv (fun _ : Fin 1 => t) (fun _ => β c)) := by
  rw [onWires_cnot _ _ (by simpa [rw'] using hct)]
  refine queryMat_St (fun q : Bits (Fin 1) => q) (fun _ => rw' c) (fun _ => t)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b)
    (fun _ _ h => hct (by simpa [rw'] using h)) φ β (fun _ => β c) ?_
  intro f _ hoff
  funext j
  exact hoff c (fun _ => hct.symm)

/-! ### Controlled Hadamard -/

noncomputable def hk (z a : ZMod 2) : ℂ := ((Real.sqrt 2 : ℂ))⁻¹ * sgn (z * a)

noncomputable def chM : Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ :=
  fun f g => if f 0 = g 0 then
    (if g 0 = 0 then (if f 1 = g 1 then 1 else 0) else hk (f 1) (g 1)) else 0

lemma sqrt2_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (F : ZMod 2 → M) : ∑ a, F a = F 0 + F 1 :=
  Fin.sum_univ_two F

lemma hk_sq (x y : ZMod 2) : ∑ a, hk x a * hk a y = if x = y then 1 else 0 := by
  have key : ∀ a : ZMod 2, hk x a * hk a y = (2 : ℂ)⁻¹ * (sgn (x * a) * sgn (a * y)) := by
    intro a
    unfold hk
    rw [← sqrt2_sq]
    ring
  rw [sum_zmod2, key, key]
  have h0 : sgn 0 = 1 := by simp [sgn]
  have h1 : sgn 1 = -1 := by simp [sgn, ZMod.val_one]
  have e : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases e x with rfl | rfl <;> rcases e y with rfl | rfl <;>
    simp [h0, h1] <;> norm_num

lemma star_hk (x y : ZMod 2) : star (hk x y) = hk y x := by
  unfold hk
  rw [mul_comm x y]
  simp [sgn, Complex.conj_ofReal]

lemma bits2_ext (f g : Bits (Fin 2)) : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := by
  rw [funext_iff, Fin.forall_fin_two]

lemma sum_bits2 {M : Type*} [AddCommMonoid M] (F : Bits (Fin 2) → M) :
    ∑ g, F g = ∑ a : ZMod 2, ∑ b : ZMod 2, F ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod 2)).symm F, Fintype.sum_prod_type]
  rfl

lemma chM_unitary : chM ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ := by
  refine unitary_of_iso _ ?_
  ext g g'
  rw [mul_apply, sum_bits2, one_apply]
  simp only [conjTranspose_apply, chM, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have e : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [sum_zmod2 (fun a : ZMod 2 => ∑ b : ZMod 2, _)]
  rcases e (g 0) with h0 | h0 <;> rcases e (g' 0) with h0' | h0' <;>
    simp only [h0, h0', h10, h10.symm, if_true, if_false, star_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, bits2_ext, false_and, true_and]
  · rw [sum_zmod2]
    rcases e (g 1) with h1 | h1 <;> rcases e (g' 1) with h1' | h1' <;>
      simp [h1, h1', h10, h10.symm]
  · have : ∀ a : ZMod 2, star (hk a (g 1)) * hk a (g' 1) = hk (g 1) a * hk a (g' 1) := by
      intro a; rw [star_hk]
    simp only [this]
    exact hk_sq _ _

noncomputable def chU : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := ⟨chM, chM_unitary⟩

lemma onWires_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (w : Fin k → ι)
    (hw : Function.Injective w) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)
    (ψ : Bits ι → ℂ) (f : Bits ι) :
    (onWires w U *ᵥ ψ) f = ∑ a, U (f ∘ w) a * ψ (Function.extend w a f) := by
  classical
  let ext' : Bits (Fin k) → Bits ι := fun a => Function.extend w a f
  have hext1 : ∀ a, ext' a ∘ w = a := fun a => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ a i, (∀ j, w j ≠ i) → ext' a i = f i := by
    intro a i hi
    exact Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)
  have hinj : Function.Injective ext' := fun a b hab => by
    rw [← hext1 a, ← hext1 b, hab]
  simp only [mulVec, dotProduct]
  have key : ∑ g, onWires w U f g * ψ g = ∑ a, onWires w U f (ext' a) * ψ (ext' a) := by
    rw [← Finset.sum_image (f := fun g => onWires w U f g * ψ g)
      (g := ext') (s := Finset.univ) (fun a _ b _ hab => hinj hab)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => ?_)
    have : onWires w U f g = 0 := by
      by_contra h0
      apply hg
      rw [Finset.mem_image]
      refine ⟨g ∘ w, Finset.mem_univ _, funext (fun i => ?_)⟩
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact hw.extend_apply _ _ j
      · rw [hext2 _ _ (fun j hj => hi ⟨j, hj⟩)]
        exact (onWires_loc w U).supp f g h0 i hi
    rw [this, zero_mul]
  rw [key]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold onWires
  rw [if_pos (fun i hi => (hext2 a i hi).symm), hext1]

/-- Hadamard on the vessel qubit `b`, acting on the quantum part. -/
noncomputable def Hq (b : V) (φ : Bits A × Bits V → ℂ) : Bits A × Bits V → ℂ :=
  fun p => ∑ a : ZMod 2, hk (p.2 b) a * φ (p.1, Function.update p.2 b a)

noncomputable def chq (θ : ZMod 2) (b : V) (φ : Bits A × Bits V → ℂ) : Bits A × Bits V → ℂ :=
  if θ = 0 then φ else Hq b φ

lemma ch_St (c : R) (b : V) (φ : Bits A × Bits V → ℂ) (β : Bits R) :
    onWires (pairWires (rw' c : A ⊕ (V ⊕ R)) (vw b)) chM *ᵥ St φ β = St (chq (β c) b φ) β := by
  classical
  set w : Fin 2 → A ⊕ (V ⊕ R) := pairWires (rw' c) (vw b) with hwdef
  have hw : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [hwdef, pairWires, rw', vw] at h ⊢
  funext f
  rw [onWires_mulVec w hw, sum_bits2]
  have h0 : (f ∘ w) 0 = f (rw' c) := rfl
  have h1 : (f ∘ w) 1 = f (vw b) := rfl
  have e : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have kill : ∀ x y : ZMod 2, x ≠ f (rw' c) → chM (f ∘ w) ![x, y] = 0 := by
    intro x y hx
    unfold chM
    rw [if_neg]
    intro h
    rw [h0] at h
    exact hx h.symm
  have keep : ∀ y : ZMod 2, chM (f ∘ w) ![f (rw' c), y] =
      if f (rw' c) = 0 then (if f (vw b) = y then 1 else 0) else hk (f (vw b)) y := by
    intro y
    unfold chM
    have hc : (f ∘ w) 0 = (![f (rw' c), y] : Bits (Fin 2)) 0 := h0
    rw [if_pos hc]
    show (if f (rw' c) = 0 then (if f (vw b) = y then (1:ℂ) else 0) else hk (f (vw b)) y) = _
    rfl
  have reduce : (∑ x : ZMod 2, ∑ y : ZMod 2,
        chM (f ∘ w) ![x, y] * St φ β (Function.extend w ![x, y] f)) =
      ∑ y : ZMod 2, chM (f ∘ w) ![f (rw' c), y] *
        St φ β (Function.extend w ![f (rw' c), y] f) := by
    refine Fintype.sum_eq_single (f (rw' c)) (fun x hx => ?_)
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [kill x y hx, zero_mul]
  rw [reduce]
  have ext_eq : ∀ y : ZMod 2, Function.extend w ![f (rw' c), y] f = Function.update f (vw b) y := by
    intro y
    funext i
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hw.extend_apply]
      fin_cases j
      · have : w 0 ≠ vw b := fun h => by simp [hwdef, pairWires, rw', vw] at h
        show f (rw' c) = Function.update f (vw b) y (w 0)
        rw [Function.update_of_ne this]
        rfl
      · show y = Function.update f (vw b) y (vw b)
        rw [Function.update_self]
    · rw [Function.extend_apply' _ _ _ hi, Function.update_of_ne]
      rintro rfl
      exact hi ⟨1, rfl⟩
  have St_eq : ∀ y : ZMod 2, St φ β (Function.update f (vw b) y) =
      φ ((qp f).1, Function.update (qp f).2 b y) * (if rp f = β then 1 else 0) := by
    intro y
    have hq : qp (Function.update f (vw b) y) = ((qp f).1, Function.update (qp f).2 b y) := by
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · show Function.update f (vw b) y (Sum.inl x) = f (Sum.inl x)
        rw [Function.update_of_ne (show (Sum.inl x : A ⊕ (V ⊕ R)) ≠ vw b from by simp [vw])]
      · show Function.update f (vw b) y (vw x) = Function.update (fun v => f (vw v)) b y x
        by_cases hx : x = b
        · subst hx; simp
        · rw [Function.update_of_ne hx, Function.update_of_ne]
          simpa [vw] using hx
    have hr : rp (Function.update f (vw b) y) = rp f := by
      funext r
      show Function.update f (vw b) y (Sum.inr (Sum.inr r)) = f (Sum.inr (Sum.inr r))
      rw [Function.update_of_ne
        (show (Sum.inr (Sum.inr r) : A ⊕ (V ⊕ R)) ≠ vw b from by simp [vw])]
    unfold St
    rw [hq, hr]
  simp only [ext_eq, keep, St_eq]
  unfold St chq
  by_cases hr : rp f = β
  · have hc : f (rw' c) = β c := congrFun hr c
    simp only [if_pos hr, mul_one, hc]
    by_cases hβ : β c = 0
    · simp only [if_pos hβ]
      rw [Finset.sum_eq_single (f (vw b))]
      · rw [if_pos rfl, one_mul]
        congr 1
        refine Prod.ext rfl ?_
        exact Function.update_eq_self b (qp f).2
      · intro y _ hy
        rw [if_neg (Ne.symm hy), zero_mul]
      · simp
    · simp only [if_neg hβ]
      rfl
  · simp [if_neg hr]

/-! ### Composing the Hadamards -/

noncomputable def kk (s : Finset V) (v : V) (z w : ZMod 2) : ℂ :=
  if v ∈ s then hk z w else (if z = w then 1 else 0)

noncomputable def Gs (s : Finset V) (φ : Bits A × Bits V → ℂ) : Bits A × Bits V → ℂ :=
  fun p => ∑ w : Bits V, (∏ v, kk s v (p.2 v) (w v)) * φ (p.1, w)

omit [Fintype A] [DecidableEq A] in
lemma Gs_empty (φ : Bits A × Bits V → ℂ) : Gs ∅ φ = φ := by
  funext p
  unfold Gs kk
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro w _ hw
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hw
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [Ne.symm hv]
  · simp

omit [Fintype A] [DecidableEq A] in
lemma Hq_Gs (s : Finset V) (b : V) (hb : b ∉ s) (φ : Bits A × Bits V → ℂ) :
    Hq b (Gs s φ) = Gs (insert b s) φ := by
  funext p
  unfold Hq Gs
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have split : ∀ F : V → ℂ, ∏ v, F v = F b * ∏ v ∈ Finset.univ.erase b, F v :=
    fun F => (Finset.mul_prod_erase _ _ (Finset.mem_univ b)).symm
  have h1 : ∀ a, ∏ v, kk s v (Function.update p.2 b a v) (w v) =
      (if a = w b then 1 else 0) * ∏ v ∈ Finset.univ.erase b, kk s v (p.2 v) (w v) := by
    intro a
    rw [split]
    congr 1
    · simp [kk, hb]
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have h2 : ∏ v, kk (insert b s) v (p.2 v) (w v) =
      hk (p.2 b) (w b) * ∏ v ∈ Finset.univ.erase b, kk s v (p.2 v) (w v) := by
    rw [split]
    congr 1
    · simp [kk]
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      simp [kk, Finset.ne_of_mem_erase hv]
  simp only [h1, h2, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp

omit [Fintype A] [DecidableEq A] in
lemma foldl_Hq (L : List V) (hL : L.Nodup) (φ : Bits A × Bits V → ℂ) (s : Finset V)
    (hs : ∀ b ∈ L, b ∉ s) :
    L.foldl (fun ψ b => Hq b ψ) (Gs s φ) = Gs (s ∪ L.toFinset) φ := by
  induction L generalizing s with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, Hq_Gs s b (hs b (by simp)),
      ih (List.nodup_cons.1 hL).2 (insert b s) ?_]
    · congr 1
      ext v
      simp [or_left_comm]
    · intro c hc
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hs c (List.mem_cons_of_mem _ hc)⟩
      rintro rfl
      exact (List.nodup_cons.1 hL).1 hc

omit [Fintype A] [DecidableEq A] [Fintype V] in
lemma Hq_Hq (b : V) (φ : Bits A × Bits V → ℂ) : Hq b (Hq b φ) = φ := by
  funext p
  unfold Hq
  simp only [Function.update_self, Function.update_idem, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hk_sq]
  rw [Finset.sum_eq_single (p.2 b)]
  · rw [if_pos rfl, one_mul, Function.update_eq_self]
  · intro y _ hy
    rw [if_neg (Ne.symm hy), zero_mul]
  · simp

omit [Fintype A] [DecidableEq A] [Fintype V] in
lemma chq_chq (θ : ZMod 2) (b : V) (φ : Bits A × Bits V → ℂ) : chq θ b (chq θ b φ) = φ := by
  unfold chq
  split_ifs
  · rfl
  · exact Hq_Hq b φ

omit [Fintype A] [DecidableEq A] [Fintype V] in
lemma foldl_chq_reverse (θ : ZMod 2) (L : List V) (φ : Bits A × Bits V → ℂ) :
    L.reverse.foldl (fun ψ b => chq θ b ψ) (L.foldl (fun ψ b => chq θ b ψ) φ) = φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldl_cons, List.reverse_cons, List.foldl_append, ih]
    simp [chq_chq]

lemma normSq_St (φ : Bits A × Bits V → ℂ) (β : Bits R) : normSq (St φ β) = normSq φ := by
  classical
  unfold normSq
  have e : ∑ f : Bits (A ⊕ (V ⊕ R)), Complex.normSq (St φ β f) =
      ∑ t : (Bits A × Bits V) × Bits R, Complex.normSq (St φ β (mk t.1.1 t.1.2 t.2)) := by
    symm
    refine Fintype.sum_bijective (fun t : (Bits A × Bits V) × Bits R => mk t.1.1 t.1.2 t.2)
      ?_ _ _ (fun _ => rfl)
    refine Function.bijective_iff_has_inverse.2 ⟨fun f => (qp f, rp f), fun t => ?_, fun f => ?_⟩
    · rfl
    · funext i
      rcases i with a | v | r <;> rfl
  rw [e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have e2 : ∀ γ : Bits R, St φ β (mk p.1 p.2 γ) = φ p * if γ = β then 1 else 0 := fun _ => rfl
  simp only [e2]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hγ
    simp [hγ]
  · simp

end Gen

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Dev.Q713BCore

/-! ## The anchor state -/

lemma normSq_sgn_one (z : ZMod 2) : Complex.normSq (sgn z) = 1 := by
  simp [sgn, map_pow]

open Classical in
lemma card_colSpan {n : ℕ} (U : GL (Fin (3 * n)) (ZMod 2)) :
    (Finset.univ.filter (fun s : Bits (Fin (3 * n)) => s ∈ anchorS n U)).card = 2 ^ n := by
  classical
  set M : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2) := (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) with hM
  have hle : n ≤ 3 * n := by omega
  let fam : Fin n → Bits (Fin (3 * n)) := fun j i => M i (Fin.castLE hle j)
  have hli : LinearIndependent (ZMod 2) fam := by
    have h := Matrix.linearIndependent_cols_of_isUnit (A := M) U.isUnit
    exact h.comp (Fin.castLE hle) (Fin.castLE_injective hle)
  have hspan : anchorS n U = Submodule.span (ZMod 2) (Set.range fam) := by
    unfold anchorS colSpan
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE hle j, j.2, rfl⟩
  have hrank : Module.finrank (ZMod 2) (anchorS n U) = n := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := anchorS n U)
  rw [hrank, ZMod.card] at hc
  rw [← hc, ← Fintype.card_subtype]

lemma normSq_anchor {n : ℕ} (U : GL (Fin (3 * n)) (ZMod 2)) (u' v' : Bits (Fin n)) :
    normSq (anchorVec n n n U u' v') = 1 := by
  classical
  have key : ∀ x : Bits (Fin n), ∑ b, Complex.normSq (anchorVec n n n U u' v' (x, b)) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + n))⁻¹ := by
    intro x
    set c : Bits (Fin (3 * n)) := (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ
      blk (nh := n) (ns := n) 0 x 0 + anchorV n n n U v' with hc
    have e : ∀ b, Complex.normSq (anchorVec n n n U u' v' (x, b)) =
        if b - c ∈ anchorS n U then ((2 : ℝ) ^ (n + n))⁻¹ else 0 := by
      intro b
      have : b - (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ
          blk (nh := n) (ns := n) 0 x 0 - anchorV n n n U v' = b - c := by
        rw [hc, sub_sub]
      unfold anchorVec
      simp only [this]
      split_ifs
      · rw [map_mul, normSq_sgn_one, mul_one, map_inv₀, map_pow, Complex.normSq_ofReal,
          Real.mul_self_sqrt (by norm_num)]
      · simp
    simp only [e]
    refine (Equiv.sum_comp (Equiv.subRight c)
      (fun s => if s ∈ anchorS n U then ((2 : ℝ) ^ (n + n))⁻¹ else 0)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_colSpan]
    simp
  unfold normSq
  rw [Fintype.sum_prod_type]
  simp only [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, ZMod.card, nsmul_eq_mul,
    pow_add]
  push_cast
  field_simp

/-! ## The honest prover -/

variable (n m lam N : ℕ)

abbrev RR : Type :=
  (Fin (N + 1) × Fin lam) ⊕ (Fin (N + 1) × Fin lam) ⊕ (Fin (N + 1) × Fin (m + 1)) ⊕
    (Fin (N + 1) × Fin (m + 1)) ⊕ Fin (N + 1) ⊕ (Fin (N + 1) × Fin (m + 1))

abbrev HCell : Type := Fin (3 * n) ⊕ RR m lam N

variable {n m lam N}

abbrev vwOr (c : HCell n m lam N) : Fin n ⊕ HCell n m lam N := Sum.inr c

abbrev cL (i : Fin (N + 1)) (j : Fin lam) : RR m lam N := Sum.inl (i, j)
abbrev cR (i : Fin (N + 1)) (j : Fin lam) : RR m lam N := Sum.inr (Sum.inl (i, j))
abbrev aL (i : Fin (N + 1)) (k : Fin (m + 1)) : RR m lam N := Sum.inr (Sum.inr (Sum.inl (i, k)))
abbrev aR (i : Fin (N + 1)) (k : Fin (m + 1)) : RR m lam N :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))
abbrev th (i : Fin (N + 1)) : RR m lam N := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
abbrev yy (i : Fin (N + 1)) (k : Fin (m + 1)) : RR m lam N :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k)))))

abbrev HGate (n m lam N : ℕ) : Type :=
  Gate (HCell n m lam N) Orc95 (inLen95 lam (3 * n)) (outLen95 m)

/-- The input wires `(θ, x, z)` of the main query of round `i`. -/
def inpD (i : Fin (N + 1)) (q : Fin (1 + lam + 3 * n)) : HCell n m lam N :=
  if h0 : q.val < 1 then Sum.inr (th i)
  else if h1 : q.val < 1 + lam then Sum.inr (cL i ⟨q.val - 1, by omega⟩)
  else Sum.inl ⟨q.val - (1 + lam), by omega⟩

lemma inpD_th (i : Fin (N + 1)) (h : 0 < 1 + lam + 3 * n) :
    inpD (n := n) (m := m) (lam := lam) i ⟨0, h⟩ = Sum.inr (th i) := by
  simp [inpD]

lemma inpD_x (i : Fin (N + 1)) (j : Fin lam) (h : 1 + j.val < 1 + lam + 3 * n) :
    inpD (n := n) (m := m) (lam := lam) i ⟨1 + j.val, h⟩ = Sum.inr (cL i j) := by
  unfold inpD
  rw [dif_neg (by simp), dif_pos (show 1 + j.val < 1 + lam by omega)]
  congr 2
  exact Fin.ext (by simp)

lemma inpD_z (i : Fin (N + 1)) (b : Fin (3 * n)) (h : 1 + lam + b.val < 1 + lam + 3 * n) :
    inpD (n := n) (m := m) (lam := lam) i ⟨1 + lam + b.val, h⟩ = Sum.inl b := by
  unfold inpD
  rw [dif_neg (show ¬ 1 + lam + b.val < 1 by omega),
    dif_neg (show ¬ 1 + lam + b.val < 1 + lam by omega)]
  congr 1
  ext
  simp

lemma inpD_inj (i : Fin (N + 1)) : Function.Injective (inpD (n := n) (m := m) (lam := lam) i) := by
  intro p q h
  unfold inpD at h
  have hp := p.2
  have hq := q.2
  apply Fin.ext
  split_ifs at h
  all_goals simp at h
  all_goals omega

noncomputable def gA (i : Fin (N + 1)) : List (HGate n m lam N) :=
  (List.finRange lam).map fun j => .two (Sum.inr (cR i j)) (Sum.inr (cL i j)) cnotU

noncomputable def gB (i : Fin (N + 1)) : List (HGate n m lam N) :=
  [.query .chal (fun j : Fin lam => Sum.inr (cL i j)) (fun _ : Fin 1 => Sum.inr (th i))]

noncomputable def gC (i : Fin (N + 1)) (L : List (Fin (3 * n))) : List (HGate n m lam N) :=
  L.map fun b => .two (Sum.inr (th i)) (Sum.inl b) chU

noncomputable def gD (i : Fin (N + 1)) : List (HGate n m lam N) :=
  [.query .main (fun q : Fin (1 + lam + 3 * n) => inpD i q)
    (fun k : Fin (m + 1) => Sum.inr (yy i k))]

noncomputable def gEL (i : Fin (N + 1)) : List (HGate n m lam N) :=
  (List.finRange (m + 1)).map fun k => .two (Sum.inr (yy i k)) (Sum.inr (aL i k)) cnotU

noncomputable def gER (i : Fin (N + 1)) : List (HGate n m lam N) :=
  (List.finRange (m + 1)).map fun k => .two (Sum.inr (yy i k)) (Sum.inr (aR i k)) cnotU

noncomputable def round (i : Fin (N + 1)) : List (HGate n m lam N) :=
  gA i ++ gB i ++ gC i (List.finRange (3 * n)) ++ gD i ++ gEL i ++ gER i ++ gD i ++
    gC i (List.finRange (3 * n)).reverse ++ gB i ++ gA i

lemma round_length (i : Fin (N + 1)) :
    (round (n := n) (m := m) (lam := lam) i).length = 2 * lam + 6 * n + 2 * (m + 1) + 4 := by
  simp [round, gA, gB, gC, gD, gEL, gER]
  omega

/-! ### Execution -/

variable (ω : Omega95 n m lam N)

noncomputable abbrev Mg (g : HGate n m lam N) :
    Matrix (Bits (Fin n ⊕ HCell n m lam N)) (Bits (Fin n ⊕ HCell n m lam N)) ℂ :=
  (g.map Sum.inr).mat (orc95 ω)

abbrev VS (n : ℕ) : Type := Bits (Fin n) × Bits (Fin (3 * n))

lemma run_cnots {ι : Type} (L : List ι) (cf tf : ι → RR m lam N) (hne : ∀ j j', cf j ≠ tf j')
    (φ : VS n → ℂ) (β : Bits (RR m lam N)) :
    run (Mg ω) (L.map fun j => .two (Sum.inr (cf j)) (Sum.inr (tf j)) cnotU) (St φ β) =
      St φ (β + (L.map fun j => shiftv (fun _ : Fin 1 => tf j) (fun _ => β (cf j))).sum) := by
  induction L generalizing β with
  | nil => simp [run_nil]
  | cons j L ih =>
    rw [List.map_cons, run_cons]
    have h1 : Mg ω (.two (Sum.inr (cf j)) (Sum.inr (tf j)) cnotU) *ᵥ St φ β =
        St φ (β + shiftv (fun _ : Fin 1 => tf j) (fun _ => β (cf j))) :=
      cnot_St (A := Fin n) (V := Fin (3 * n)) (cf j) (tf j) (hne j j) φ β
    rw [h1, ih, List.map_cons, List.sum_cons, ← add_assoc]
    have : ∀ j' : ι, (β + shiftv (fun _ : Fin 1 => tf j) (fun _ => β (cf j))) (cf j') =
        β (cf j') := by
      intro j'
      rw [Pi.add_apply, shiftv_off _ _ _ (fun _ => (hne j' j).symm), add_zero]
    simp only [this]

lemma run_chs (i : Fin (N + 1)) (L : List (Fin (3 * n))) (φ : VS n → ℂ)
    (β : Bits (RR m lam N)) :
    run (Mg ω) (gC i L) (St φ β) = St (L.foldl (fun ψ b => chq (β (th i)) b ψ) φ) β := by
  induction L generalizing φ with
  | nil => rfl
  | cons b L ih =>
    unfold gC at ih ⊢
    rw [List.map_cons, run_cons]
    have h1 : Mg ω (.two (Sum.inr (th i)) (Sum.inl b) chU) *ᵥ St φ β =
        St (chq (β (th i)) b φ) β :=
      ch_St (A := Fin n) (V := Fin (3 * n)) (th i) b φ β
    rw [h1, ih]
    rfl

lemma run_B (i : Fin (N + 1)) (φ : VS n → ℂ) (β : Bits (RR m lam N)) :
    run (Mg ω) (gB i) (St φ β) =
      St φ (β + shiftv (fun _ : Fin 1 => th i)
        (fun _ => ω.2.2.2.1 (fun j => β (cL i j)))) := by
  refine queryMat_St (A := Fin n) (V := Fin (3 * n)) (R := RR m lam N)
    (a := lam) (c := 1) (orc95 ω .chal) (fun j => vwOr (Sum.inr (cL i j))) (fun _ => th i)
    (fun a b _ => Subsingleton.elim a b) ?_ ?_ φ β _ ?_
  · intro a b h
    simpa [vwOr, cL] using h
  · intro j k h
    simp [vwOr, cL, th, rw'] at h
  · intro f _ hoff
    have : ∀ j, f (vwOr (Sum.inr (cL i j))) = β (cL i j) := by
      intro j
      exact hoff (cL i j) (fun _ => by simp [cL, th])
    funext _
    exact congrArg ω.2.2.2.1 (funext this)

/-- The oracle's answer to the honest query of round-challenge `x`. -/
noncomputable def ans (x : Bits (Fin lam)) : Bits (Fin (m + 1)) :=
  encOpt (some (ω.2.2.2.2.1 (ω.2.2.2.1 x) x))

noncomputable def phiθ (θ : ZMod 2) (φ : VS n → ℂ) : VS n → ℂ :=
  (List.finRange (3 * n)).foldl (fun ψ b => chq θ b ψ) φ

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sgn, ZMod.val_one, h2]

lemma sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

lemma Gs_univ (φ : VS n → ℂ) (x : Bits (Fin n)) (z : Bits (Fin (3 * n))) :
    Gs Finset.univ φ (x, z) = ∑ b, hadamard (Fin (3 * n)) z b * φ (x, b) := by
  unfold Gs
  refine Finset.sum_congr rfl (fun w _ => ?_)
  congr 1
  unfold kk hadamard
  simp only [Finset.mem_univ, if_true]
  unfold hk
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow, dotProduct,
    sgn_sum]

lemma foldl_chq_one (L : List (Fin (3 * n))) (φ : VS n → ℂ) :
    L.foldl (fun ψ b => chq 1 b ψ) φ = L.foldl (fun ψ b => Hq b ψ) φ := by
  have : (fun (ψ : VS n → ℂ) (b : Fin (3 * n)) => chq 1 b ψ) = fun ψ b => Hq b ψ := by
    funext ψ b
    simp [chq]
  rw [this]

lemma phi_support (x : Bits (Fin lam)) (p : VS n)
    (h : phiθ (ω.2.2.2.1 x) (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) p ≠ 0) :
    encOpt ((pp95 ω).2 (ω.2.2.2.1 x) x p.2) = ans ω x := by
  have F := QubitTracking.chk_fact_4_5 n n n (3 * n) (by omega)
  have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  unfold ans
  congr 1
  show oracleO ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.2.1 (ω.2.2.2.1 x) x p.2 = _
  unfold oracleO
  rw [if_pos]
  rcases e (ω.2.2.2.1 x) with hθ | hθ
  · refine Or.inl ⟨hθ, ?_⟩
    rw [hθ] at h
    have h0 : phiθ 0 (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) =
        anchorVec n n n ω.1 ω.2.1 ω.2.2.1 := by
      unfold phiθ
      generalize List.finRange (3 * n) = L
      induction L with
      | nil => rfl
      | cons b L ih => simpa [chq] using ih
    rw [h0] at h
    exact F.1 _ _ _ p.1 p.2 h
  · refine Or.inr ⟨hθ, ?_⟩
    rw [hθ] at h
    unfold phiθ at h
    have := foldl_Hq (A := Fin n) (List.finRange (3 * n)) (List.nodup_finRange _)
      (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) ∅ (by simp)
    rw [Gs_empty, Finset.empty_union, List.toFinset_finRange] at this
    rw [foldl_chq_one, this] at h
    obtain ⟨a, z⟩ := p
    rw [Gs_univ] at h
    exact F.2.1 _ _ _ a z h

lemma run_D (i : Fin (N + 1)) (β : Bits (RR m lam N)) (x : Bits (Fin lam))
    (hx : ∀ j, β (cL i j) = x j) (hθ : β (th i) = ω.2.2.2.1 x) :
    run (Mg ω) (gD i)
        (St (phiθ (ω.2.2.2.1 x) (anchorVec n n n ω.1 ω.2.1 ω.2.2.1)) β) =
      St (phiθ (ω.2.2.2.1 x) (anchorVec n n n ω.1 ω.2.1 ω.2.2.1))
        (β + shiftv (yy i) (ans ω x)) := by
  refine queryMat_St (A := Fin n) (V := Fin (3 * n)) (R := RR m lam N)
    (a := 1 + lam + 3 * n) (c := m + 1) (orc95 ω .main) (fun q => vwOr (inpD i q)) (yy i)
    ?_ ?_ ?_ _ β _ ?_
  · intro a b h
    simpa [yy] using h
  · intro a b h
    exact inpD_inj i (Sum.inr_injective h)
  · intro j k h
    have h' : inpD (n := n) (m := m) (lam := lam) i j = Sum.inr (yy i k) := Sum.inr_injective h
    unfold inpD at h'
    split_ifs at h' <;> simp [cL, th, yy] at h'
  · intro f hf hoff
    have hin : ∀ r : RR m lam N, (∀ k, yy i k ≠ r) → f (Sum.inr (Sum.inr r)) = β r := hoff
    have hlt0 : 0 < 1 + lam + 3 * n := by omega
    have e0 : f (vwOr (inpD i ⟨0, hlt0⟩)) = ω.2.2.2.1 x := by
      rw [inpD_th, ← hθ]
      exact hin (th i) (fun _ => by simp [th, yy])
    have e1 : (fun j : Fin lam => f (vwOr (inpD (n := n) (m := m) i
        ⟨1 + j.val, by omega⟩))) = x := by
      funext j
      rw [inpD_x, ← hx j]
      exact hin (cL i j) (fun _ => by simp [cL, yy])
    have e2 : (fun b : Fin (3 * n) => f (vwOr (inpD (m := m) (lam := lam) i
        ⟨1 + lam + b.val, by omega⟩))) = (qp f).2 := by
      funext b
      rw [inpD_z]
      rfl
    show encOpt ((pp95 ω).2 (f (vwOr (inpD i ⟨0, hlt0⟩)))
      (fun j : Fin lam => f (vwOr (inpD i ⟨1 + j.val, by omega⟩)))
      (fun b : Fin (3 * n) => f (vwOr (inpD i ⟨1 + lam + b.val, by omega⟩)))) = ans ω x
    rw [e0, e1, e2]
    exact phi_support ω x (qp f) hf

lemma list_sum_apply {ι : Type} (L : List ι) (F : ι → Bits (RR m lam N)) (r : RR m lam N) :
    (L.map F).sum r = (L.map fun j => F j r).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

lemma sum_finRange_map {k : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin k → M) :
    ((List.finRange k).map F).sum = ∑ j, F j := by
  rw [Fin.sum_univ_def]

/-- XOR contribution of a family of CNOTs, in `Finset` form. -/
lemma cnots_sum {k : ℕ} (tf : Fin k → RR m lam N) (v : Fin k → ZMod 2) :
    ((List.finRange k).map fun j => shiftv (fun _ : Fin 1 => tf j) (fun _ => v j)).sum =
      shiftv tf v := by
  funext r
  rw [list_sum_apply, sum_finRange_map]
  unfold shiftv
  simp

/-- The answers of round `i` written into both response registers. -/
noncomputable def wr (i : Fin (N + 1)) (e : Bits (Fin (m + 1))) : Bits (RR m lam N) :=
  shiftv (aL i) e + shiftv (aR i) e

lemma run_round (i : Fin (N + 1)) (β : Bits (RR m lam N)) (x : Bits (Fin lam))
    (hx : (fun j => β (cL i j) + β (cR i j)) = x) (hθ : β (th i) = 0) (hy : ∀ k, β (yy i k) = 0) :
    run (Mg ω) (round i) (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) β) =
      St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (β + wr i (ans ω x)) := by
  set φ := anchorVec n n n ω.1 ω.2.1 ω.2.2.1 with hφ
  set θ := ω.2.2.2.1 x with hθdef
  set e := ans ω x with he
  set dA : Bits (RR m lam N) := shiftv (cL i) (fun j => β (cR i j)) with hdA
  set dB : Bits (RR m lam N) := shiftv (fun _ : Fin 1 => th i) (fun _ => θ) with hdB
  set dD : Bits (RR m lam N) := shiftv (yy i) e with hdD
  have injcL : Function.Injective (cL (m := m) (lam := lam) i) := fun a b h => by
    simpa [cL] using h
  have injyy : Function.Injective (yy (m := m) (lam := lam) i) := fun a b h => by
    simpa [yy] using h
  -- values of the shifts
  have dA_cL : ∀ j, dA (cL i j) = β (cR i j) := fun j => shiftv_on _ injcL _ j
  have dA_off : ∀ r : RR m lam N, (∀ j, cL i j ≠ r) → dA r = 0 := fun r h => shiftv_off _ _ r h
  have dB_off : ∀ r : RR m lam N, th i ≠ r → dB r = 0 := fun r h => shiftv_off _ _ r (fun _ => h)
  have dB_th : dB (th i) = θ := by simp [hdB, shiftv]
  have dD_off : ∀ r : RR m lam N, (∀ k, yy i k ≠ r) → dD r = 0 := fun r h => shiftv_off _ _ r h
  have dD_on : ∀ k, dD (yy i k) = e k := fun k => shiftv_on _ injyy _ k
  have hA : ∀ β' : Bits (RR m lam N), (∀ j, β' (cR i j) = β (cR i j)) →
      run (Mg ω) (gA i) (St φ β') = St φ (β' + dA) := by
    intro β' h
    unfold gA
    rw [run_cnots ω _ (cR i) (cL i) (fun _ _ => by simp [cL, cR]), cnots_sum]
    simp only [h, ← hdA]
  have hC : ∀ (L : List (Fin (3 * n))) (ψ : VS n → ℂ) (β' : Bits (RR m lam N)), β' (th i) = θ →
      run (Mg ω) (gC i L) (St ψ β') = St (L.foldl (fun χ b => chq θ b χ) ψ) β' := by
    intro L ψ β' h
    rw [run_chs, h]
  -- state after each block
  set β1 := β + dA with hβ1
  set β2 := β1 + dB with hβ2
  set β3 := β2 + dD with hβ3
  set β4 := β3 + shiftv (aL i) e with hβ4
  set β5 := β4 + shiftv (aR i) e with hβ5
  set β6 := β5 + dD with hβ6
  set β7 := β6 + dB with hβ7
  have aL_off : ∀ r : RR m lam N, (∀ k, aL i k ≠ r) → shiftv (aL i) e r = 0 :=
    fun r h => shiftv_off _ _ r h
  have aR_off : ∀ r : RR m lam N, (∀ k, aR i k ≠ r) → shiftv (aR i) e r = 0 :=
    fun r h => shiftv_off _ _ r h
  have v_cL : ∀ j, β1 (cL i j) = x j := by
    intro j
    rw [hβ1, Pi.add_apply, dA_cL, ← hx]
  have v_cL2 : ∀ j, β2 (cL i j) = x j := by
    intro j
    rw [hβ2, Pi.add_apply, v_cL, dB_off _ (by simp [cL, th]), add_zero]
  have v_th2 : β2 (th i) = θ := by
    rw [hβ2, hβ1, Pi.add_apply, Pi.add_apply, hθ, dA_off _ (fun _ => by simp [cL, th]), dB_th]
    simp
  have v_y3 : ∀ k, β3 (yy i k) = e k := by
    intro k
    rw [hβ3, hβ2, hβ1]
    simp only [Pi.add_apply]
    rw [hy, dA_off _ (fun _ => by simp [cL, yy]), dB_off _ (by simp [th, yy]), dD_on]
    simp
  have v_y4 : ∀ k, β4 (yy i k) = e k := by
    intro k
    rw [hβ4, Pi.add_apply, v_y3, aL_off _ (fun _ => by simp [aL, yy]), add_zero]
  have v5 : ∀ r : RR m lam N, (∀ k, aL i k ≠ r) → (∀ k, aR i k ≠ r) → (∀ k, yy i k ≠ r) → β5 r = β2 r := by
    intro r h1 h2 h3
    rw [hβ5, hβ4, hβ3]
    simp only [Pi.add_apply]
    rw [aL_off r h1, aR_off r h2, dD_off r h3]
    simp
  have v_cL5 : ∀ j, β5 (cL i j) = x j := fun j => by
    rw [v5 _ (fun _ => by simp [aL, cL]) (fun _ => by simp [aR, cL])
      (fun _ => by simp [yy, cL]), v_cL2]
  have v_th5 : β5 (th i) = θ := by
    rw [v5 _ (fun _ => by simp [aL, th]) (fun _ => by simp [aR, th])
      (fun _ => by simp [yy, th]), v_th2]
  have v_th6 : β6 (th i) = θ := by
    rw [hβ6, Pi.add_apply, v_th5, dD_off _ (fun _ => by simp [yy, th]), add_zero]
  have v_cL6 : ∀ j, β6 (cL i j) = x j := fun j => by
    rw [hβ6, Pi.add_apply, v_cL5, dD_off _ (fun _ => by simp [yy, cL]), add_zero]
  have v_cR7 : ∀ j, β7 (cR i j) = β (cR i j) := by
    intro j
    rw [hβ7, hβ6, hβ5, hβ4, hβ3, hβ2, hβ1]
    simp only [Pi.add_apply]
    rw [dA_off _ (fun _ => by simp [cL, cR]), dB_off _ (by simp [th, cR]),
      dD_off _ (fun _ => by simp [yy, cR]), aL_off _ (fun _ => by simp [aL, cR]),
      aR_off _ (fun _ => by simp [aR, cR])]
    simp
  -- the blocks
  have s1 : run (Mg ω) (gA i) (St φ β) = St φ β1 := hA β (fun _ => rfl)
  have s2 : run (Mg ω) (gB i) (St φ β1) = St φ β2 := by
    rw [run_B]
    simp only [v_cL, ← hθdef, ← hdB, ← hβ2]
  have s3 : run (Mg ω) (gC i (List.finRange (3 * n))) (St φ β2) = St (phiθ θ φ) β2 :=
    hC _ _ _ v_th2
  have s4 : run (Mg ω) (gD i) (St (phiθ θ φ) β2) = St (phiθ θ φ) β3 :=
    run_D ω i β2 x v_cL2 v_th2
  have s5 : run (Mg ω) (gEL i) (St (phiθ θ φ) β3) = St (phiθ θ φ) β4 := by
    unfold gEL
    rw [run_cnots ω _ (yy i) (aL i) (fun _ _ => by simp [aL, yy]), cnots_sum]
    simp only [v_y3, ← hβ4]
  have s6 : run (Mg ω) (gER i) (St (phiθ θ φ) β4) = St (phiθ θ φ) β5 := by
    unfold gER
    rw [run_cnots ω _ (yy i) (aR i) (fun _ _ => by simp [aR, yy]), cnots_sum]
    simp only [v_y4, ← hβ5]
  have s7 : run (Mg ω) (gD i) (St (phiθ θ φ) β5) = St (phiθ θ φ) β6 :=
    run_D ω i β5 x v_cL5 v_th5
  have s8 : run (Mg ω) (gC i (List.finRange (3 * n)).reverse) (St (phiθ θ φ) β6) =
      St φ β6 := by
    rw [hC _ _ _ v_th6]
    unfold phiθ
    rw [foldl_chq_reverse]
  have s9 : run (Mg ω) (gB i) (St φ β6) = St φ β7 := by
    rw [run_B]
    simp only [v_cL6, ← hθdef, ← hdB, ← hβ7]
  have s10 : run (Mg ω) (gA i) (St φ β7) = St φ (β7 + dA) := hA β7 v_cR7
  unfold round
  simp only [run_append]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  congr 1
  funext r
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [hβ7, hβ6, hβ5, hβ4, hβ3, hβ2, hβ1]
  unfold wr
  simp only [Pi.add_apply]
  linear_combination (dA r + dB r + dD r) * h2

/-! ### All rounds -/

/-- The basis state of the non-vessel wires after the first `k` rounds. -/
noncomputable def Bk (k : ℕ) : Bits (RR m lam N) :=
  Sum.elim (fun p => ω.2.2.2.2.2.1 p.1 p.2) <| Sum.elim (fun p => ω.2.2.2.2.2.2 p.1 p.2) <|
    Sum.elim (fun p => if p.1.val < k then
        ans ω (ω.2.2.2.2.2.1 p.1 + ω.2.2.2.2.2.2 p.1) p.2 else 0) <|
    Sum.elim (fun p => if p.1.val < k then
        ans ω (ω.2.2.2.2.2.1 p.1 + ω.2.2.2.2.2.2 p.1) p.2 else 0) <|
    Sum.elim (fun _ => 0) (fun _ => 0)

lemma Bk_step (i : Fin (N + 1)) :
    Bk ω i.val + wr i (ans ω (ω.2.2.2.2.2.1 i + ω.2.2.2.2.2.2 i)) = Bk ω (i.val + 1) := by
  have hlt : ∀ i' : Fin (N + 1), i' ≠ i → (i'.val < i.val + 1 ↔ i'.val < i.val) := by
    intro i' h
    have : i'.val ≠ i.val := fun hh => h (Fin.ext hh)
    omega
  have h0 : ∀ (g : Fin (m + 1) → RR m lam N) (e : Bits (Fin (m + 1))) (r : RR m lam N),
      (∀ k, g k ≠ r) → shiftv g e r = 0 := fun g e r h => shiftv_off g e r h
  funext r
  unfold wr
  simp only [Pi.add_apply]
  rcases r with p | p | ⟨i', k⟩ | ⟨i', k⟩ | p | p
  · rw [h0 _ _ _ (fun _ => by simp [aL]), h0 _ _ _ (fun _ => by simp [aR])]
    simp [Bk]
  · rw [h0 _ _ _ (fun _ => by simp [aL]), h0 _ _ _ (fun _ => by simp [aR])]
    simp [Bk]
  · rw [h0 (aR i) _ _ (fun _ => by simp [aR]), add_zero]
    by_cases h : i' = i
    · subst h
      have hon := shiftv_on (R := RR m lam N) (aL i') (fun a b h => by simpa [aL] using h)
        (ans ω (ω.2.2.2.2.2.1 i' + ω.2.2.2.2.2.2 i')) k
      rw [hon]
      simp [Bk]
    · rw [h0 (aL i) _ _ (fun _ => by simp [aL, Ne.symm h]), add_zero]
      simp only [Bk, Sum.elim_inr, Sum.elim_inl, hlt i' h]
  · rw [h0 (aL i) _ _ (fun _ => by simp [aL]), zero_add]
    by_cases h : i' = i
    · subst h
      have hon := shiftv_on (R := RR m lam N) (aR i') (fun a b h => by simpa [aR] using h)
        (ans ω (ω.2.2.2.2.2.1 i' + ω.2.2.2.2.2.2 i')) k
      rw [hon]
      simp [Bk]
    · rw [h0 (aR i) _ _ (fun _ => by simp [aR, Ne.symm h]), add_zero]
      simp only [Bk, Sum.elim_inr, Sum.elim_inl, hlt i' h]
  · rw [h0 _ _ _ (fun _ => by simp [aL]), h0 _ _ _ (fun _ => by simp [aR])]
    simp [Bk]
  · rw [h0 _ _ _ (fun _ => by simp [aL]), h0 _ _ _ (fun _ => by simp [aR])]
    simp [Bk]

noncomputable def allGates : List (HGate n m lam N) := (List.finRange (N + 1)).flatMap round

lemma run_all :
    run (Mg ω) allGates (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω 0)) =
      St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (N + 1)) := by
  have key : ∀ k, k ≤ N + 1 →
      run (Mg ω) (((List.finRange (N + 1)).take k).flatMap round)
          (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω 0)) =
        St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω k) := by
    intro k
    induction k with
    | zero => intro _; simp [run_nil]
    | succ k ih =>
      intro hk
      have hk' : k < (List.finRange (N + 1)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hk', List.flatMap_append, run_append,
        ih (by omega)]
      have hg : (List.finRange (N + 1))[k] = (⟨k, by omega⟩ : Fin (N + 1)) := by simp
      rw [hg]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [run_round ω ⟨k, by omega⟩ (Bk ω k)
        (ω.2.2.2.2.2.1 ⟨k, by omega⟩ + ω.2.2.2.2.2.2 ⟨k, by omega⟩)
        rfl rfl (fun _ => rfl)]
      exact congrArg _ (Bk_step ω ⟨k, by omega⟩)
  have := key (N + 1) le_rfl
  rwa [List.take_of_length_le (by simp)] at this

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Dev.Q713BCore

/-! ## The honest prover in spacetime -/

/-- A schedule served by a single party following `pos`, handling round `i` at time `T i`. -/
structure Served (σ : Sched) (pos : ℝ → ℝ) (T : Fin (σ.N + 1) → ℝ) : Prop where
  mem : ∀ s, pos s ∈ Set.Icc (-1 : ℝ) 1
  lip : LipschitzWith 1 pos
  mono : Monotone T
  sendL : ∀ i, σ.sendL i = T i - (pos (T i) + 1)
  sendR : ∀ i, σ.sendR i = T i - (1 - pos (T i))
  deadL : ∀ i, σ.deadL i = T i + (pos (T i) + 1)
  deadR : ∀ i, σ.deadR i = T i + (1 - pos (T i))

lemma glue_lip (f g : ℝ → ℝ) (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (T : ℝ)
    (h : f T = g T) : LipschitzWith 1 (fun s => if s ≤ T then f s else g s) := by
  refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
  have hf' : ∀ x y, |f x - f y| ≤ |x - y| := fun x y => by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hg' : ∀ x y, |g x - g y| ≤ |x - y| := fun x y => by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  have cross : ∀ x y, x ≤ T → T < y → |f x - g y| ≤ |x - y| := by
    intro x y hx hy
    have h1 := hf' x T
    have h2 := hg' T y
    rw [← h] at h2
    have h3 := abs_sub_le (f x) (f T) (g y)
    rw [abs_of_nonpos (show x - T ≤ 0 by linarith)] at h1
    rw [abs_of_nonpos (show T - y ≤ 0 by linarith)] at h2
    rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]
    linarith
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  split_ifs with ha hb hb
  · exact hf' a b
  · exact cross a b ha (not_le.1 hb)
  · rw [abs_sub_comm, abs_sub_comm a]
    exact cross b a hb (not_le.1 ha)
  · exact hg' a b

lemma lip_of_abs (f : ℝ → ℝ) (h : ∀ a b, |f a - f b| = |a - b|) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul (fun a b => by simp [Real.dist_eq, h])

lemma lip_const_sub (c d : ℝ) : LipschitzWith 1 (fun s : ℝ => c - (s - d)) :=
  lip_of_abs _ (fun a b => by
    rw [show c - (a - d) - (c - (b - d)) = -(a - b) by ring, abs_neg])

lemma lip_const_add (c d : ℝ) : LipschitzWith 1 (fun s : ℝ => c + (s - d)) :=
  LipschitzWith.of_dist_le_mul (fun a b => by simp [Real.dist_eq])

lemma lightL_lip (s₀ : ℝ) : LipschitzWith 1 (lightL s₀) :=
  ((lip_const_add (-1) s₀).const_min 1).const_max (-1)

lemma lightR_lip (s₀ : ℝ) : LipschitzWith 1 (lightR s₀) := by
  exact ((lip_const_sub 1 s₀).const_min 1).const_max (-1)

lemma clamp_mem (x : ℝ) : max (-1) (min 1 x) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma finalState_run {σ : Sched} {lam inLen respLen : ℕ} {κ : Type} {inL outL : κ → ℕ}
    (P : Prover σ lam inLen respLen κ inL outL) {A : Type} [Fintype A] [DecidableEq A]
    (orcAt : ℝ → ℝ → OracleAssign κ inL outL) (ψ : Bits (A ⊕ P.Cell) → ℂ) :
    P.finalState A orcAt ψ = run (P.lgMat A orcAt) P.gates ψ := by
  unfold Prover.finalState
  rw [foldl_mul_mulVec, one_mulVec]

section Prover

variable {n m lam : ℕ} {σ : Sched} {pos : ℝ → ℝ} {T : Fin (σ.N + 1) → ℝ}

variable (σ pos T) in
noncomputable def htraj : HCell n m lam σ.N → ℝ → ℝ :=
  Sum.elim (fun _ => pos) <|
    Sum.elim (fun p => lightL (σ.sendL p.1)) <|
    Sum.elim (fun p => lightR (σ.sendR p.1)) <|
    Sum.elim (fun p s => if s ≤ T p.1 then pos s else max (-1) (pos (T p.1) - (s - T p.1))) <|
    Sum.elim (fun p s => if s ≤ T p.1 then pos s else min 1 (pos (T p.1) + (s - T p.1))) <|
    Sum.elim (fun _ => pos) (fun _ => pos)

variable (σ pos T) in
noncomputable def hgates :
    List (LocatedGate (HCell n m lam σ.N) Orc95 (inLen95 lam (3 * n)) (outLen95 m)) :=
  (List.finRange (σ.N + 1)).flatMap fun i =>
    (round i).map fun g => ⟨pos (T i), T i, g⟩

variable (n m lam σ pos T) in
noncomputable def hp : Prover95 n m lam σ where
  Cell := HCell n m lam σ.N
  traj := htraj σ pos T
  input := Sum.inl
  chalL i j := Sum.inr (cL i j)
  chalR i j := Sum.inr (cR i j)
  respL i k := Sum.inr (aL i k)
  respR i k := Sum.inr (aR i k)
  gates := hgates σ pos T

def ridx {N : ℕ} : RR m lam N → Fin (N + 1) :=
  Sum.elim Prod.fst <| Sum.elim Prod.fst <| Sum.elim Prod.fst <| Sum.elim Prod.fst <|
    Sum.elim id Prod.fst

lemma round_cases {N : ℕ} (i : Fin (N + 1)) (Q : HGate n m lam N → Prop)
    (hA : ∀ j, Q (.two (Sum.inr (cR i j)) (Sum.inr (cL i j)) cnotU))
    (hB : Q (.query .chal (fun j : Fin lam => Sum.inr (cL i j)) (fun _ : Fin 1 => Sum.inr (th i))))
    (hC : ∀ b, Q (.two (Sum.inr (th i)) (Sum.inl b) chU))
    (hD : Q (.query .main (fun q : Fin (1 + lam + 3 * n) => inpD i q)
      (fun k : Fin (m + 1) => Sum.inr (yy i k))))
    (hEL : ∀ k, Q (.two (Sum.inr (yy i k)) (Sum.inr (aL i k)) cnotU))
    (hER : ∀ k, Q (.two (Sum.inr (yy i k)) (Sum.inr (aR i k)) cnotU)) :
    ∀ g ∈ round i, Q g := by
  intro g hg
  simp only [round, List.mem_append, or_assoc] at hg
  have A : g ∈ gA i → Q g := fun h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact hA j
  have B : g ∈ gB i → Q g := fun h => by
    rw [List.mem_singleton.1 h]; exact hB
  have C : ∀ L, g ∈ gC i L → Q g := fun L h => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 h; exact hC b
  have D : g ∈ gD i → Q g := fun h => by
    rw [List.mem_singleton.1 h]; exact hD
  have EL : g ∈ gEL i → Q g := fun h => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact hEL k
  have ER : g ∈ gER i → Q g := fun h => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact hER k
  rcases hg with h | h | h | h | h | h | h | h | h | h
  exacts [A h, B h, C _ h, D h, EL h, ER h, D h, C _ h, B h, A h]

lemma round_touches {N : ℕ} (i : Fin (N + 1)) :
    ∀ g ∈ round (n := n) (m := m) (lam := lam) i, ∀ r : RR m lam N,
      g.Touches (Sum.inr r) → ridx r = i := by
  refine round_cases i _ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro j r (h | h) <;> (cases Sum.inr_injective h; rfl)
  · rintro r (⟨j, h⟩ | ⟨j, h⟩) <;> (cases Sum.inr_injective h; rfl)
  · rintro b r (h | h)
    · cases Sum.inr_injective h; rfl
    · exact absurd h (by simp)
  · rintro r (⟨q, h⟩ | ⟨k, h⟩)
    · change inpD i q = Sum.inr r at h
      unfold inpD at h
      split_ifs at h
      · cases Sum.inr_injective h; rfl
      · cases Sum.inr_injective h; rfl
    · cases Sum.inr_injective h; rfl
  · rintro k r (h | h) <;> (cases Sum.inr_injective h; rfl)
  · rintro k r (h | h) <;> (cases Sum.inr_injective h; rfl)

lemma round_wf {N : ℕ} (i : Fin (N + 1)) :
    ∀ g ∈ round (n := n) (m := m) (lam := lam) i, g.WellFormed := by
  refine round_cases i _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    show (Sum.inr (cR i j) : HCell n m lam N) ≠ Sum.inr (cL i j)
    simp [cL, cR]
  · refine Function.Injective.sumElim (fun a b h => ?_) (fun a b _ => Subsingleton.elim (α := Fin 1) a b)
      (fun a b => ?_)
    · have h' : cL i a = cL i b := Sum.inr_injective h
      exact (Prod.mk.inj (Sum.inl.inj h')).2
    · simp [cL, th]
  · intro b
    show (Sum.inr (th i) : HCell n m lam N) ≠ Sum.inl b
    simp
  · refine Function.Injective.sumElim (inpD_inj i) (fun a b h => ?_) (fun a b h => ?_)
    · have h' : yy i a = yy i b := Sum.inr_injective h
      exact congrArg Prod.snd (show (i, a) = (i, b) from Sum.inr_injective
        (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h')))))
    · unfold inpD at h
      split_ifs at h <;> simp [cL, th, yy] at h
  · intro k
    show (Sum.inr (yy i k) : HCell n m lam N) ≠ Sum.inr (aL i k)
    simp [yy, aL]
  · intro k
    show (Sum.inr (yy i k) : HCell n m lam N) ≠ Sum.inr (aR i k)
    simp [yy, aR]

lemma mem_hgates {g : LocatedGate (HCell n m lam σ.N) Orc95 (inLen95 lam (3 * n)) (outLen95 m)}
    (hg : g ∈ hgates σ pos T) :
    ∃ i, g.pos = pos (T i) ∧ g.time = T i ∧ g.gate ∈ round i := by
  unfold hgates at hg
  obtain ⟨i, _, h⟩ := List.mem_flatMap.1 hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 h
  exact ⟨i, rfl, rfl, hg'⟩

lemma hp_valid (S : Served σ pos T) : (hp n m lam σ pos T).Valid := by
  have hmem := S.mem
  have hb : ∀ s, -1 ≤ pos s ∧ pos s ≤ 1 := fun s => ⟨(hmem s).1, (hmem s).2⟩
  constructor
  · intro c s
    change htraj σ pos T c s ∈ Set.Icc (-1 : ℝ) 1
    rcases c with v | p | p | p | p | p | p
    · exact hmem s
    · exact clamp_mem _
    · exact clamp_mem _
    · simp only [htraj, Sum.elim_inr, Sum.elim_inl]
      split_ifs with h
      · exact hmem s
      · refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
        have := (hb (T p.1)).2
        linarith [not_le.1 h]
    · simp only [htraj, Sum.elim_inr, Sum.elim_inl]
      split_ifs with h
      · exact hmem s
      · refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
        have := (hb (T p.1)).1
        linarith [not_le.1 h]
    · exact hmem s
    · exact hmem s
  · intro c
    change LipschitzWith 1 (htraj σ pos T c)
    rcases c with v | p | p | p | p | p | p
    · exact S.lip
    · exact lightL_lip _
    · exact lightR_lip _
    · refine glue_lip pos _ S.lip ?_ (T p.1) ?_
      · exact (lip_const_sub _ _).const_max (-1)
      · rw [sub_self, sub_zero, max_eq_right (hb _).1]
    · refine glue_lip pos _ S.lip ((lip_const_add _ _).const_min 1) (T p.1) ?_
      rw [sub_self, add_zero, min_eq_right (hb _).2]
    · exact S.lip
    · exact S.lip
  · intro a b h
    unfold Prover.desig at h
    change (Sum.elim (Sum.inl : Fin (3 * n) → HCell n m lam σ.N) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin lam => Sum.inr (cL p.1 p.2)) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin lam => Sum.inr (cR p.1 p.2)) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin (m + 1) => Sum.inr (aL p.1 p.2))
        (fun p : Fin (σ.N + 1) × Fin (m + 1) => Sum.inr (aR p.1 p.2))) a =
      (Sum.elim (Sum.inl : Fin (3 * n) → HCell n m lam σ.N) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin lam => Sum.inr (cL p.1 p.2)) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin lam => Sum.inr (cR p.1 p.2)) <|
      Sum.elim (fun p : Fin (σ.N + 1) × Fin (m + 1) => Sum.inr (aL p.1 p.2))
        (fun p : Fin (σ.N + 1) × Fin (m + 1) => Sum.inr (aR p.1 p.2))) b at h
    rcases a with a | a | a | a | a <;> rcases b with b | b | b | b | b <;>
      simp [cL, cR, aL, aR, Prod.ext_iff] at h ⊢ <;> first | exact h | exact Prod.ext h.1 h.2
  · intro i j s
    rfl
  · intro i j s
    rfl
  · intro i j
    change (if σ.deadL i ≤ T i then pos (σ.deadL i)
      else max (-1) (pos (T i) - (σ.deadL i - T i))) = -1
    rw [S.deadL]
    split_ifs with h
    · have h1 := (hb (T i)).1
      have h2 : pos (T i) = -1 := by linarith
      have h3 : T i + (pos (T i) + 1) = T i := by rw [h2]; ring
      rw [h3, h2]
    · exact max_eq_left (by linarith)
  · intro i j
    change (if σ.deadR i ≤ T i then pos (σ.deadR i)
      else min 1 (pos (T i) + (σ.deadR i - T i))) = 1
    rw [S.deadR]
    split_ifs with h
    · have h1 := (hb (T i)).2
      have h2 : pos (T i) = 1 := by linarith
      have h3 : T i + (1 - pos (T i)) = T i := by rw [h2]; ring
      rw [h3, h2]
    · exact min_eq_left (by linarith)
  · change (hgates σ pos T).Pairwise (fun g h => g.time ≤ h.time)
    unfold hgates
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall (fun _ _ => le_rfl)
    · refine (List.pairwise_lt_finRange _).imp (fun {a b} hab x hx y hy => ?_)
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact S.mono hab.le
  · intro g hg
    obtain ⟨i, _, _, h⟩ := mem_hgates hg
    exact round_wf i _ h
  · intro g hg c hc
    obtain ⟨i, hpos, htime, h⟩ := mem_hgates hg
    change htraj σ pos T c g.time = g.pos
    rw [hpos, htime]
    have key : ∀ r, c = Sum.inr r → ridx r = i := fun r hr => by
      subst hr
      exact round_touches i _ h r hc
    rcases c with v | p | p | p | p | p | p
    · rfl
    · have : p.1 = i := key _ rfl
      change lightL (σ.sendL p.1) (T i) = pos (T i)
      rw [this, S.sendL]
      unfold lightL
      rw [show -1 + (T i - (T i - (pos (T i) + 1))) = pos (T i) by ring,
        min_eq_right (hb _).2, max_eq_right (hb _).1]
    · have : p.1 = i := key _ rfl
      change lightR (σ.sendR p.1) (T i) = pos (T i)
      rw [this, S.sendR]
      unfold lightR
      rw [show 1 - (T i - (T i - (1 - pos (T i)))) = pos (T i) by ring,
        min_eq_right (hb _).2, max_eq_right (hb _).1]
    · have : p.1 = i := key _ rfl
      change (if T i ≤ T p.1 then pos (T i) else _) = pos (T i)
      rw [this, if_pos le_rfl]
    · have : p.1 = i := key _ rfl
      change (if T i ≤ T p.1 then pos (T i) else _) = pos (T i)
      rw [this, if_pos le_rfl]
    · rfl
    · rfl
  · intro g hg i' j hc
    obtain ⟨i, _, htime, h⟩ := mem_hgates hg
    have : i' = i := round_touches i _ h (cL i' j) hc
    subst this
    rw [htime, S.sendL]
    linarith [(hb (T i')).1]
  · intro g hg i' j hc
    obtain ⟨i, _, htime, h⟩ := mem_hgates hg
    have : i' = i := round_touches i _ h (cR i' j) hc
    subst this
    rw [htime, S.sendR]
    linarith [(hb (T i')).2]
  · intro g hg i' j hc
    obtain ⟨i, _, htime, h⟩ := mem_hgates hg
    have : i' = i := round_touches i _ h (aL i' j) hc
    subst this
    rw [htime, S.deadL]
    linarith [(hb (T i')).1]
  · intro g hg i' j hc
    obtain ⟨i, _, htime, h⟩ := mem_hgates hg
    have : i' = i := round_touches i _ h (aR i' j) hc
    subst this
    rw [htime, S.deadR]
    linarith [(hb (T i')).2]

lemma hp_length : (hp n m lam σ pos T).gates.length =
    (σ.N + 1) * (2 * lam + 6 * n + 2 * (m + 1) + 4) := by
  change (hgates σ pos T).length = _
  unfold hgates
  rw [List.length_flatMap]
  simp [round_length]

lemma hp_pos (S : Served σ pos T) : ∀ g ∈ (hp n m lam σ pos T).gates, g.pos = pos g.time := by
  intro g hg
  obtain ⟨i, h1, h2, _⟩ := mem_hgates (σ := σ) (pos := pos) (T := T) hg
  rw [h1, h2]

/-! ### Acceptance -/

lemma hp_init (ω : Omega95 n m lam σ.N) :
    initState95 (hp n m lam σ pos T) ω =
      (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω 0) :
        Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) := by
  classical
  funext f
  change anchorVec n n n ω.1 ω.2.1 ω.2.2.1
      (fun j => f (Sum.inl j), fun j => f (Sum.inr (Sum.inl j))) * _ =
    anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (qp f) * (if rp f = Bk ω 0 then 1 else 0)
  congr 1
  refine if_congr' ?_
  change ((∀ i j, f (Sum.inr (Sum.inr (cL i j))) = ω.2.2.2.2.2.1 i j) ∧
    (∀ i j, f (Sum.inr (Sum.inr (cR i j))) = ω.2.2.2.2.2.2 i j) ∧
    (∀ c : HCell n m lam σ.N, (∀ j, Sum.inl j ≠ c) → (∀ i j, Sum.inr (cL i j) ≠ c) →
      (∀ i j, Sum.inr (cR i j) ≠ c) → f (Sum.inr c) = 0)) ↔ rp f = Bk ω 0
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext r
    rcases r with p | p | p | p | p | p
    · exact h1 p.1 p.2
    · exact h2 p.1 p.2
    all_goals
      refine (h3 (Sum.inr _) (fun _ => by simp) (fun _ _ => by simp [cL])
        (fun _ _ => by simp [cR])).trans ?_
      simp [Bk]
  · intro h
    refine ⟨fun i j => congrFun h (cL i j), fun i j => congrFun h (cR i j), ?_⟩
    intro c h1 h2 h3
    rcases c with v | r
    · exact absurd rfl (h1 v)
    · refine (congrFun h r).trans ?_
      rcases r with p | p | p | p | p | p
      · exact absurd rfl (h2 p.1 p.2)
      · exact absurd rfl (h3 p.1 p.2)
      all_goals simp [Bk]

lemma hp_final (ω : Omega95 n m lam σ.N) :
    (hp n m lam σ pos T).finalState (Fin n) (fun _ _ => orc95 ω)
        (initState95 (hp n m lam σ pos T) ω) =
      (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1)) :
        Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) := by
  have hmap : (hgates (n := n) (m := m) (lam := lam) σ pos T).map (fun g => g.gate) =
      allGates := by
    unfold hgates allGates
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    exact List.map_id _
  rw [hp_init]
  refine (finalState_run _ _ _).trans ?_
  change run (fun g => Mg ω g.gate) (hgates σ pos T)
    (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω 0) :
      Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) =
    (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1)) :
      Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ)
  have : ∀ ψ : Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ,
      run (fun g => Mg ω g.gate) (hgates σ pos T) ψ =
      run (Mg ω) ((hgates σ pos T).map (fun g => g.gate)) ψ := by
    intro ψ
    unfold run
    rw [List.foldl_map]
  rw [this, hmap]
  exact run_all ω

lemma hp_acc : accProb95 (hp n m lam σ pos T) = 1 := by
  classical
  unfold accProb95
  have key : ∀ ω : Omega95 n m lam σ.N,
      (∑ f : Bits (Fin n ⊕ (hp n m lam σ pos T).Cell),
        if Accepts95 (hp n m lam σ pos T) ω f then
          Complex.normSq ((hp n m lam σ pos T).finalState (Fin n) (fun _ _ => orc95 ω)
            (initState95 (hp n m lam σ pos T) ω) f)
        else 0) = 1 := by
    intro ω
    rw [← normSq_anchor ω.1 ω.2.1 ω.2.2.1,
      ← normSq_St (A := Fin n) (V := Fin (3 * n)) (R := RR m lam σ.N)
        (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1))]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [hp_final]
    by_cases h0 : (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1)) :
        Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) f = 0
    · change (if _ then Complex.normSq ((St _ _ : Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) f)
        else 0) = Complex.normSq ((St _ _ : Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) f)
      rw [h0]
      simp
    refine if_pos ?_
    have hr : rp (A := Fin n) (V := Fin (3 * n)) (R := RR m lam σ.N) f = Bk ω (σ.N + 1) := by
      by_contra hne
      apply h0
      unfold St
      rw [if_neg hne, mul_zero]
    intro i
    simp only
    set x : Bits (Fin lam) := ω.2.2.2.2.2.1 i + ω.2.2.2.2.2.2 i with hx
    have he : encOpt ((pp95 ω).2 (ω.2.2.2.1 x) x
        (if ω.2.2.2.1 x = 0 then anchorV n n n ω.1 ω.2.2.1 else anchorU n n n ω.1 ω.2.1)) =
        ans ω x := by
      unfold ans
      congr 1
      change oracleO ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.2.1 _ _ _ = _
      unfold oracleO
      refine if_pos ?_
      have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases e (ω.2.2.2.1 x) with h | h
      · refine Or.inl ⟨h, ?_⟩
        rw [if_pos h, sub_self]
        exact zero_mem _
      · refine Or.inr ⟨h, ?_⟩
        rw [if_neg (by rw [h]; decide), sub_self]
        exact zero_mem _
    rw [he]
    constructor
    · funext k
      refine (congrFun hr (aL i k)).trans ?_
      show (if i.val < σ.N + 1 then ans ω x k else 0) = ans ω x k
      rw [if_pos i.2]
    · funext k
      refine (congrFun hr (aR i k)).trans ?_
      show (if i.val < σ.N + 1 then ans ω x k else 0) = ans ω x k
      rw [if_pos i.2]
  unfold avg
  rw [Finset.sum_congr rfl (fun ω _ => key ω), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : Nonempty (Omega95 n m lam σ.N) :=
    ⟨(1, 0, 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0)⟩
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Prover

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Dev.Q713BCore
open PPADSIS.SubexpSIS (PolyBounded Negligible)

/-! ## Polynomial bounds -/

lemma pb_const (k : ℕ) : PolyBounded (fun _ => k) :=
  ⟨k, fun l => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)⟩

lemma pb_id : PolyBounded (fun l => l) := ⟨1, fun l => by simp⟩

lemma pb_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun l => ?_⟩
  have h1 : (l + 2) ^ a ≤ (l + 2) ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (l + 2) ^ b ≤ (l + 2) ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * (l + 2) ^ max a b ≤ (l + 2) * (l + 2) ^ max a b :=
    Nat.mul_le_mul_right _ (by omega)
  have := ha l
  have := hb l
  change f l + g l ≤ (l + 2) ^ (max a b + 1)
  rw [pow_succ']
  omega

lemma pb_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun l => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha l) (hb l)

lemma pb_gates {n m N : ℕ → ℕ} (hn : PolyBounded n) (hm : PolyBounded m)
    (hN : PolyBounded N) :
    PolyBounded (fun l => (N l + 1) * (2 * l + 6 * n l + 2 * (m l + 1) + 4)) :=
  pb_mul (pb_add hN (pb_const 1))
    (pb_add (pb_add (pb_add (pb_mul (pb_const 2) pb_id) (pb_mul (pb_const 6) hn))
      (pb_mul (pb_const 2) (pb_add hm (pb_const 1)))) (pb_const 4))

/-! ## The honest family -/

/-! ## The acceptance probability is at most one -/

/-! ## The "in particular" clause -/

/-! ## Theorem 9.6 -/

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Supplement QubitTracking.Dev.Q713BCore
open PPADSIS.SubexpSIS (PolyBounded Negligible)

/-! ## Non-destructiveness -/

lemma TD_self {β : Type} [Fintype β] [DecidableEq β] (ρ : Matrix β β ℂ) : TD ρ ρ = 0 := by
  unfold TD WildeQIT.traceDist WildeQIT.traceNorm
  rw [sub_self, Matrix.mul_zero, CFC.sqrt_zero]
  simp

open Classical in
lemma inputState_of {σ : Sched} {lam inLen respLen : ℕ} {κ : Type} {inL outL : κ → ℕ}
    (P : Prover σ lam inLen respLen κ inL outL) {A : Type} [Fintype A] [DecidableEq A]
    (ψ : Bits (A ⊕ P.Cell) → ℂ) (φ : Bits A × Bits (Fin inLen) → ℂ)
    (e0 : Bits {c // ¬ ∃ j, P.input j = c})
    (key : ∀ (p : Bits A × Bits (Fin inLen)) (e : Bits {c // ¬ ∃ j, P.input j = c}),
      ψ (Sum.elim p.1 (fun c => if h : ∃ j, P.input j = c then p.2 h.choose else e ⟨c, h⟩)) =
        φ p * (if e = e0 then 1 else 0)) :
    inputState P ψ = proj φ := by
  funext p q
  unfold inputState proj
  simp only [key]
  rw [Finset.sum_eq_single e0]
  · simp
  · intro e _ he
    simp [he]
  · simp

lemma hp_key {n m lam : ℕ} {σ : Sched} (ω : Omega95 n m lam σ.N)
    (p : Bits (Fin n) × Bits (Fin (3 * n))) (g : HCell n m lam σ.N → ZMod 2)
    (h1 : ∀ v, g (Sum.inl v) = p.2 v) (e : Bits (RR m lam σ.N))
    (h2 : ∀ r, g (Sum.inr r) = e r) :
    (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1)) :
        Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) (Sum.elim p.1 g) =
      anchorVec n n n ω.1 ω.2.1 ω.2.2.1 p * (if e = Bk ω (σ.N + 1) then 1 else 0) := by
  unfold St
  have hq : qp (A := Fin n) (V := Fin (3 * n)) (R := RR m lam σ.N) (Sum.elim p.1 g) = p :=
    Prod.ext rfl (funext h1)
  have hr : rp (A := Fin n) (V := Fin (3 * n)) (R := RR m lam σ.N) (Sum.elim p.1 g) = e :=
    funext h2
  rw [hq, hr]

lemma hp_inputState {n m lam : ℕ} {σ : Sched} {pos : ℝ → ℝ} {T : Fin (σ.N + 1) → ℝ}
    (ω : Omega95 n m lam σ.N) :
    inputState (hp n m lam σ pos T) (A := Fin n)
        (St (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Bk ω (σ.N + 1)) :
          Bits (Fin n ⊕ HCell n m lam σ.N) → ℂ) =
      proj (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) := by
  classical
  have hr : ∀ r : RR m lam σ.N, ¬ ∃ j : Fin (3 * n),
      (hp n m lam σ pos T).input j = Sum.inr r :=
    fun r ⟨j, h⟩ => nomatch (h : (Sum.inl j : HCell n m lam σ.N) = Sum.inr r)
  let e0 : Bits {c : (hp n m lam σ pos T).Cell //
      ¬ ∃ j : Fin (3 * n), (hp n m lam σ pos T).input j = c} :=
    fun c => Sum.elim (α := Fin (3 * n)) (β := RR m lam σ.N) (fun _ => 0) (Bk ω (σ.N + 1)) c.1
  refine inputState_of _ _ _ e0 (fun p e => ?_)
  refine (hp_key ω p _ (fun v => ?_) (fun r => e ⟨Sum.inr r, hr r⟩) (fun r => ?_)).trans ?_
  · have hv : ∃ j : Fin (3 * n), (hp n m lam σ pos T).input j = Sum.inl v := ⟨v, rfl⟩
    refine (dif_pos hv).trans ?_
    exact congrArg p.2 (Sum.inl_injective (α := Fin (3 * n)) (β := RR m lam σ.N) hv.choose_spec)
  · exact dif_neg (hr r)
  · congr 1
    refine if_congr' ⟨fun h => ?_, fun h => ?_⟩
    · funext c
      obtain ⟨c, hc⟩ := c
      change HCell n m lam σ.N at c
      rcases c with v | r
      · exact absurd ⟨v, rfl⟩ hc
      · exact congrFun h r
    · subst h
      rfl

lemma hp_nd {n m lam : ℕ} {σ : Sched} {pos : ℝ → ℝ} {T : Fin (σ.N + 1) → ℝ} :
    ndDist95 (hp n m lam σ pos T) = 0 := by
  unfold ndDist95 avg
  rw [Finset.sum_eq_zero, mul_zero]
  intro ω _
  rw [hp_final]
  erw [hp_inputState]
  exact TD_self _

lemma negl_zero : Negligible (fun _ => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun c _ => ⟨0, fun l _ => Real.rpow_nonneg (Nat.cast_nonneg l) _⟩⟩

lemma family_nd (n m : ℕ → ℕ) (σ : ℕ → Sched) (L : ℝ) (T : (l : ℕ) → Fin ((σ l).N + 1) → ℝ)
    (S : ∀ l, Served (σ l) (fun _ => L) (T l)) (hn : PolyBounded n) (hm : PolyBounded m)
    (hN : PolyBounded (fun l => (σ l).N)) :
    ∃ P : (l : ℕ) → Prover95 (n l) (m l) l (σ l),
      IsQPT P ∧ (∀ l, IsAtPoint (P l) L) ∧ (∀ l, accProb95 (P l) = 1) ∧
        ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l, ndDist95 (P l) ≤ ν l :=
  ⟨fun l => hp (n l) (m l) l (σ l) (fun _ => L) (T l),
    ⟨_, pb_gates hn hm hN, fun l => ⟨hp_valid (S l), le_of_eq hp_length⟩⟩,
    fun l => ⟨hp_pos (S l), fun _ _ => rfl⟩, fun _ => hp_acc,
    fun _ => 0, negl_zero, fun _ => le_of_eq hp_nd⟩

lemma lip_const (L : ℝ) : LipschitzWith 1 (fun _ : ℝ => L) :=
  (LipschitzWith.const L).weaken zero_le_one

lemma served92 (L t Δ : ℝ) (γ : ℕ) (hL : L ∈ Set.Icc (-1 : ℝ) 1) (hΔ : 0 < Δ) :
    Served (sched92 L t Δ γ) (fun _ => L) (fun i => t + (i : ℝ) * (Δ / ((γ : ℝ) + 2))) := by
  constructor
  · exact fun _ => hL
  · exact lip_const L
  · intro i j hij
    have h : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))
  all_goals exact fun _ => rfl

/-! ## Theorem 8.4 -/

/-! ## Theorem 9.3 -/

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713M

open QubitTracking

/-! ## The basis change that the public parameters cannot see -/

section Key

variable {n : ℕ} (hn : 2 ≤ n)

/-- The transposition of the first two anchor positions. -/
def swA : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- The transposition of the first two positions of the middle block of `Fin (3 n)`. -/
def swV : Equiv.Perm (Fin (3 * n)) := Equiv.swap ⟨n, by omega⟩ ⟨n + 1, by omega⟩

/-- The permutation matrix of `swV`. -/
def Dm : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2) := (swV hn).permMatrix (ZMod 2)

lemma Dm_mulVec (x : Fin (3 * n) → ZMod 2) : Dm hn *ᵥ x = x ∘ swV hn := by
  unfold Dm
  exact Matrix.permMatrix_mulVec _

lemma Dm_mul_Dm : Dm hn * Dm hn = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  rw [← Matrix.mulVec_mulVec, Dm_mulVec, Dm_mulVec, Matrix.one_mulVec]
  funext i
  simp [swV]

lemma Dm_transpose : (Dm hn)ᵀ = Dm hn := by
  unfold Dm
  rw [Matrix.transpose_permMatrix]
  have : (swV hn)⁻¹ = swV hn := by simp [swV, Equiv.Perm.inv_def]
  rw [this]

def Dg : GL (Fin (3 * n)) (ZMod 2) := ⟨Dm hn, Dm hn, Dm_mul_Dm hn, Dm_mul_Dm hn⟩

lemma Dg_mul_Dg : Dg hn * Dg hn = 1 := Units.ext (Dm_mul_Dm hn)

lemma swV_val (i : Fin (3 * n)) :
    (swV hn i : ℕ) = if (i : ℕ) = n then n + 1 else if (i : ℕ) = n + 1 then n else (i : ℕ) := by
  unfold swV
  rw [Equiv.swap_apply_def]
  by_cases h1 : (i : ℕ) = n
  · rw [if_pos (Fin.ext h1), if_pos h1]
  · rw [if_neg (fun h => h1 (congrArg Fin.val h)), if_neg h1]
    by_cases h2 : (i : ℕ) = n + 1
    · rw [if_pos (Fin.ext h2), if_pos h2]
    · rw [if_neg (fun h => h2 (congrArg Fin.val h)), if_neg h2]

lemma swA_val (i : Fin n) :
    (swA hn i : ℕ) = if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 0 else (i : ℕ) := by
  unfold swA
  rw [Equiv.swap_apply_def]
  by_cases h1 : (i : ℕ) = 0
  · rw [if_pos (Fin.ext h1), if_pos h1]
  · rw [if_neg (fun h => h1 (congrArg Fin.val h)), if_neg h1]
    by_cases h2 : (i : ℕ) = 1
    · rw [if_pos (Fin.ext h2), if_pos h2]
    · rw [if_neg (fun h => h2 (congrArg Fin.val h)), if_neg h2]

lemma colSpan_mul (U : GL (Fin (3 * n)) (ZMod 2)) (k : ℕ)
    (hk : ∀ j : Fin (3 * n), (j : ℕ) < k → (swV hn j : ℕ) < k) :
    colSpan (U * Dg hn) k = colSpan U k := by
  have col : ∀ j i, ((U * Dg hn : GL (Fin (3 * n)) (ZMod 2)) :
      Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) i j =
      (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) i (swV hn j) := by
    intro j i
    change ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) * Dm hn) i j = _
    unfold Dm
    rw [PEquiv.mul_toMatrix_toPEquiv]
    simp [swV, Equiv.symm_swap]
  unfold colSpan
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨swV hn j, hk j hj, funext fun i => col j i⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨swV hn j, hk j hj, funext fun i => ?_⟩
    rw [col]
    simp [swV]

lemma anchorS_mul (U : GL (Fin (3 * n)) (ZMod 2)) : anchorS n (U * Dg hn) = anchorS n U := by
  refine colSpan_mul hn U n fun j hj => ?_
  rw [swV_val, if_neg (by omega), if_neg (by omega)]
  exact hj

lemma anchorT_mul (U : GL (Fin (3 * n)) (ZMod 2)) : anchorT n n (U * Dg hn) = anchorT n n U := by
  refine colSpan_mul hn U (n + n) fun j hj => ?_
  rw [swV_val]
  split_ifs <;> omega

lemma blk_left (u' : Bits (Fin n)) :
    (blk (ne := n) (ns := n) u' 0 0 : Bits (Fin (3 * n))) ∘ swV hn = blk (ne := n) (ns := n) u' 0 0 := by
  funext i
  simp only [Function.comp, blk, swV_val, Pi.zero_apply]
  by_cases h1 : (i : ℕ) = n
  · simp [h1]
  · by_cases h2 : (i : ℕ) = n + 1
    · simp [h2]
    · simp [h1, h2]

lemma blk_right (v' : Bits (Fin n)) :
    (blk (nh := n) (ne := n) 0 0 v' : Bits (Fin (3 * n))) ∘ swV hn = blk (nh := n) (ne := n) 0 0 v' := by
  funext i
  simp only [Function.comp, blk, swV_val, Pi.zero_apply]
  by_cases h1 : (i : ℕ) = n
  · have a : ¬ n + 1 < n := by omega
    have b : n + 1 < n + n := by omega
    have c : n < n + n := by omega
    simp [h1, a, b, c]
  · by_cases h2 : (i : ℕ) = n + 1
    · have a : ¬ n + 1 < n := by omega
      have b : n + 1 < n + n := by omega
      have c : n < n + n := by omega
      simp [h2, a, b, c]
    · simp [h1, h2]

lemma blk_mid (x : Bits (Fin n)) :
    (blk (nh := n) (ns := n) 0 x 0 : Bits (Fin (3 * n))) ∘ swV hn =
      blk (nh := n) (ns := n) 0 (x ∘ swA hn) 0 := by
  funext i
  simp only [Function.comp, blk, swV_val, Pi.zero_apply]
  by_cases h1 : (i : ℕ) = n
  · have a : ¬ n + 1 < n := by omega
    have b : n + 1 < n + n := by omega
    have c : n < n + n := by omega
    have d : ¬ n < n := by omega
    simp only [h1, if_true, a, b, c, d, dif_neg, dif_pos, not_false_eq_true]
    congr 1
    apply Fin.ext
    rw [swA_val]
    simp
  · by_cases h2 : (i : ℕ) = n + 1
    · have a : ¬ n + 1 < n := by omega
      have b : n + 1 < n + n := by omega
      have c : n < n + n := by omega
      have d : ¬ n < n := by omega
      have e : n + 1 ≠ n := by omega
      simp only [h2, if_true, if_neg e, a, b, c, d, dif_neg, dif_pos, not_false_eq_true]
      congr 1
      apply Fin.ext
      rw [swA_val]
      simp
    · simp only [if_neg h1, if_neg h2]
      by_cases h3 : (i : ℕ) < n
      · simp [h3]
      · by_cases h4 : (i : ℕ) < n + n
        · simp only [dif_neg h3, dif_pos h4]
          congr 1
          apply Fin.ext
          rw [swA_val]
          simp only
          rw [if_neg (by omega), if_neg (by omega)]
        · simp [h3, h4]

lemma anchorV_mul (U : GL (Fin (3 * n)) (ZMod 2)) (v' : Bits (Fin n)) :
    anchorV n n n (U * Dg hn) v' = anchorV n n n U v' := by
  unfold anchorV
  change ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) * Dm hn) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, Dm_mulVec, blk_right]

lemma anchorU_mul (U : GL (Fin (3 * n)) (ZMod 2)) (u' : Bits (Fin n)) :
    anchorU n n n (U * Dg hn) u' = anchorU n n n U u' := by
  unfold anchorU
  have h : (U * Dg hn)⁻¹ = Dg hn * U⁻¹ := by
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (Dg_mul_Dg hn)]
  rw [h]
  change (Dm hn * ((U⁻¹ : GL (Fin (3 * n)) (ZMod 2)) :
    Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)))ᵀ *ᵥ _ = _
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Dm_transpose, Dm_mulVec, blk_left]

lemma anchorVec_mul (U : GL (Fin (3 * n)) (ZMod 2)) (u' v' : Bits (Fin n))
    (x : Bits (Fin n)) (b : Bits (Fin (3 * n))) :
    anchorVec n n n (U * Dg hn) u' v' (x, b) = anchorVec n n n U u' v' (x ∘ swA hn, b) := by
  have hm : ((U * Dg hn : GL (Fin (3 * n)) (ZMod 2)) :
      Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0 =
      (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) 0 (x ∘ swA hn) 0 := by
    change ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) * Dm hn) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, Dm_mulVec, blk_mid]
  simp only [anchorVec]
  rw [hm, anchorV_mul, anchorS_mul, anchorU_mul]

lemma oracleO_mul {m lam : ℕ} (U : GL (Fin (3 * n)) (ZMod 2)) (u' v' : Bits (Fin n))
    (O : ZMod 2 → Bits (Fin lam) → Bits (Fin m)) :
    oracleO (U * Dg hn) u' v' O = oracleO U u' v' O := by
  funext θ x z
  unfold oracleO
  rw [anchorV_mul, anchorT_mul, anchorU_mul, anchorS_mul]

end Key

/-! ## Gates away from a set of wires commute with relabelling it -/

section Wires

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Relabelling of basis labels along a permutation of the wires. -/
def rl (e : ι ≃ ι) : Bits ι ≃ Bits ι where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

def Inv (e : ι ≃ ι) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop :=
  M.submatrix (rl e) (rl e) = M

lemma inv_one (e : ι ≃ ι) : Inv e (1 : Matrix (Bits ι) (Bits ι) ℂ) :=
  Matrix.submatrix_one_equiv _

lemma inv_mul {e : ι ≃ ι} {M N : Matrix (Bits ι) (Bits ι) ℂ} (hM : Inv e M) (hN : Inv e N) :
    Inv e (M * N) := by
  unfold Inv at *
  rw [← Matrix.submatrix_mul_equiv M N _ (rl e) _, hM, hN]

lemma inv_mulVec {e : ι ≃ ι} {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : Inv e M)
    (ψ : Bits ι → ℂ) : M *ᵥ (ψ ∘ rl e) = (M *ᵥ ψ) ∘ rl e := by
  conv_lhs => rw [← hM]
  rw [Matrix.submatrix_mulVec_equiv]
  congr 2
  funext x
  simp

lemma agree_iff {k : ℕ} (e : ι ≃ ι) (w : Fin k → ι) (hw : ∀ j, e (w j) = w j) (f g : Bits ι) :
    (∀ i, (∀ j, w j ≠ i) → f (e i) = g (e i)) ↔ (∀ i, (∀ j, w j ≠ i) → f i = g i) := by
  have key : ∀ i, (∀ j, w j ≠ e i) ↔ (∀ j, w j ≠ i) := by
    intro i
    refine forall_congr' fun j => not_congr ?_
    constructor
    · intro h; exact e.injective ((hw j).trans h)
    · intro h; rw [← h, hw]
  constructor
  · intro h i hi
    have := h (e.symm i) ((key _).1 (by simpa using hi))
    simpa using this
  · intro h i hi
    exact h (e i) ((key i).2 hi)

lemma inv_onWires {k : ℕ} (e : ι ≃ ι) (w : Fin k → ι) (hw : ∀ j, e (w j) = w j)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) : Inv e (onWires w U) := by
  funext f g
  have h1 : ∀ f : Bits ι, (rl e f) ∘ w = f ∘ w := fun f => funext fun j => by
    change f (e (w j)) = f (w j)
    rw [hw]
  simp only [Matrix.submatrix_apply, onWires, h1]
  exact if_congr (agree_iff e w hw f g) rfl rfl

lemma inv_queryMat {a c : ℕ} (e : ι ≃ ι) (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hi : ∀ j, e (inp j) = inp j) (ho : ∀ j, e (out j) = out j) :
    Inv e (queryMat h inp out) := by
  funext f g
  have h1 : (rl e g) ∘ inp = g ∘ inp := funext fun j => by
    change g (e (inp j)) = g (inp j)
    rw [hi]
  have h2 : ∀ (f : Bits ι) j, rl e f (out j) = f (out j) := fun f j => by
    change f (e (out j)) = f (out j)
    rw [ho]
  simp only [Matrix.submatrix_apply, queryMat, h1, h2]
  exact if_congr (and_congr (agree_iff e out ho f g) Iff.rfl) rfl rfl

end Wires

section State

variable {σ : Sched} {lam inLen respLen : ℕ} {κ : Type} {inL outL : κ → ℕ}
  (P : Prover σ lam inLen respLen κ inL outL) {A : Type} [Fintype A] [DecidableEq A]

lemma inv_lgMat (s : A ≃ A) (orcAt : ℝ → ℝ → OracleAssign κ inL outL)
    (g : LocatedGate P.Cell κ inL outL) :
    Inv (Equiv.sumCongr s (Equiv.refl P.Cell)) (P.lgMat A orcAt g) := by
  unfold Prover.lgMat
  cases g.gate with
  | one c U => exact inv_onWires _ _ (fun _ => rfl) _
  | two c₁ c₂ U =>
    refine inv_onWires _ _ (fun j => ?_) _
    fin_cases j <;> rfl
  | query k inp out => exact inv_queryMat _ _ _ _ (fun _ => rfl) (fun _ => rfl)

lemma stateAt_rl (s : A ≃ A) (orcAt : ℝ → ℝ → OracleAssign κ inL outL)
    (ψ : Bits (A ⊕ P.Cell) → ℂ) (t : ℝ) :
    P.stateAt A orcAt (ψ ∘ rl (Equiv.sumCongr s (Equiv.refl P.Cell))) t =
      P.stateAt A orcAt ψ t ∘ rl (Equiv.sumCongr s (Equiv.refl P.Cell)) := by
  unfold Prover.stateAt
  refine inv_mulVec ?_ _
  have : ∀ (l : List (LocatedGate P.Cell κ inL outL)) (M : Matrix (Bits (A ⊕ P.Cell))
      (Bits (A ⊕ P.Cell)) ℂ), Inv (Equiv.sumCongr s (Equiv.refl P.Cell)) M →
      Inv (Equiv.sumCongr s (Equiv.refl P.Cell))
        (l.foldl (fun acc g => P.lgMat A orcAt g * acc) M) := by
    intro l
    induction l with
    | nil => exact fun M h => h
    | cons g l ih => exact fun M h => ih _ (inv_mul (inv_lgMat P s orcAt g) h)
  exact this _ _ (inv_one _)

lemma elim_comp (s : A ≃ A) (a : Bits A) (h : Bits P.Cell) :
    rl (Equiv.sumCongr s (Equiv.refl P.Cell)) (Sum.elim a h) = Sum.elim (a ∘ s) h := by
  funext x
  cases x <;> rfl

lemma regState_rl (s : A ≃ A) (R : P.Cell → Prop) (ψ : Bits (A ⊕ P.Cell) → ℂ)
    (p q : Bits A × Bits {c // R c}) :
    regState P R (ψ ∘ rl (Equiv.sumCongr s (Equiv.refl P.Cell))) p q =
      regState P R ψ (p.1 ∘ s, p.2) (q.1 ∘ s, q.2) := by
  unfold regState
  simp only [Function.comp_apply, elim_comp]

end State

/-! ## Invariance of the extracted state -/

lemma avgMat_apply' {Ω κ : Type*} [Fintype Ω] (f : Ω → Matrix κ κ ℂ) (p q : κ) :
    avgMat f p q = ((Fintype.card Ω : ℂ)⁻¹) * ∑ ω, f ω p q := by
  unfold avgMat
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

lemma avgMat_eq_of {Ω κ : Type*} [Fintype Ω] (e : Ω ≃ Ω) (f : Ω → Matrix κ κ ℂ)
    (p q p' q' : κ) (h : ∀ ω, f (e ω) p q = f ω p' q') : avgMat f p q = avgMat f p' q' := by
  rw [avgMat_apply', avgMat_apply', ← Equiv.sum_comp e (fun ω => f ω p q)]
  simp only [h]

section Rho

variable {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ) (hn : 2 ≤ n)

/-- The sample with the change of basis composed with `Dg`. -/
def twist : Omega95 n m lam σ.N ≃ Omega95 n m lam σ.N where
  toFun ω := (ω.1 * Dg hn, ω.2)
  invFun ω := (ω.1 * Dg hn, ω.2)
  left_inv ω := by
    refine Prod.ext ?_ rfl
    change ω.1 * Dg hn * Dg hn = ω.1
    rw [mul_assoc, Dg_mul_Dg, mul_one]
  right_inv ω := by
    refine Prod.ext ?_ rfl
    change ω.1 * Dg hn * Dg hn = ω.1
    rw [mul_assoc, Dg_mul_Dg, mul_one]

lemma pp95_twist (ω : Omega95 n m lam σ.N) : pp95 (twist hn ω) = pp95 ω := by
  refine Prod.ext rfl ?_
  exact oracleO_mul hn _ _ _ _

lemma orc95_twist (ω : Omega95 n m lam σ.N) : orc95 (twist hn ω) = orc95 ω := by
  funext k
  cases k
  · rfl
  · simp only [orc95]
    rw [pp95_twist]

lemma init_twist (ω : Omega95 n m lam σ.N) :
    initState95 P (twist hn ω) =
      initState95 P ω ∘ rl (Equiv.sumCongr (swA hn) (Equiv.refl P.Cell)) := by
  funext f
  have h := anchorVec_mul hn ω.1 ω.2.1 ω.2.2.1 (fun j => f (Sum.inl j))
    (fun j => f (Sum.inr (P.input j)))
  exact congrArg (fun z => z * _) h

open Classical in
noncomputable def term (L : ℝ → ℝ) (Δ t : ℝ)
    (E : Extractor95 n m lam P (regionMem P t (L t - Δ) (L t + Δ))) (ω : Omega95 n m lam σ.N) :
    Matrix (Bits (Fin n) × Bits (Fin n)) (Bits (Fin n) × Bits (Fin n)) ℂ :=
  krausRight
    (E.K (pp95 ω) (heardTranscript (HeardL σ t (L t - Δ)) ω.2.2.2.2.2.1)
      (heardTranscript (HeardR σ t (L t + Δ)) ω.2.2.2.2.2.2))
    (regState P (regionMem P t (L t - Δ) (L t + Δ))
      (P.stateAt (Fin n) (fun _ _ => orc95 ω) (initState95 P ω) t))

open Classical in
lemma rhoHat_eq (L : ℝ → ℝ) (Δ t : ℝ)
    (E : Extractor95 n m lam P (regionMem P t (L t - Δ) (L t + Δ))) :
    rhoHat95 P L Δ t E = avgMat (term P L Δ t E) := rfl

open Classical in
lemma term_twist (L : ℝ → ℝ) (Δ t : ℝ)
    (E : Extractor95 n m lam P (regionMem P t (L t - Δ) (L t + Δ)))
    (ω : Omega95 n m lam σ.N) (a a' y y' : Bits (Fin n)) :
    term P L Δ t E (twist hn ω) (a, y) (a', y') =
      term P L Δ t E ω (a ∘ swA hn, y) (a' ∘ swA hn, y') := by
  have hs : P.stateAt (Fin n) (fun _ _ => orc95 (twist hn ω)) (initState95 P (twist hn ω)) t =
      P.stateAt (Fin n) (fun _ _ => orc95 ω) (initState95 P ω) t ∘
        rl (Equiv.sumCongr (swA hn) (Equiv.refl P.Cell)) := by
    rw [orc95_twist, init_twist]
    exact stateAt_rl P (swA hn) _ _ t
  have e2 : (twist hn ω).2 = ω.2 := rfl
  unfold term
  rw [hs, pp95_twist, e2]
  simp only [krausRight, regState_rl]

open Classical in
lemma rhoHat_inv (L : ℝ → ℝ) (Δ t : ℝ)
    (E : Extractor95 n m lam P (regionMem P t (L t - Δ) (L t + Δ)))
    (a a' y y' : Bits (Fin n)) :
    rhoHat95 P L Δ t E (a ∘ swA hn, y) (a' ∘ swA hn, y') = rhoHat95 P L Δ t E (a, y) (a', y') := by
  rw [rhoHat_eq]
  refine (avgMat_eq_of (twist hn) (term P L Δ t E) (a, y) (a', y') _ _ fun ω => ?_).symm
  exact term_twist P hn L Δ t E ω a a' y y'

end Rho

/-! ## The fidelity bound -/

section Bound

variable {β : Type} [Fintype β]

lemma two_vec (a b r : β → ℂ) (ha : ∑ x, Complex.normSq (a x) = 1)
    (hb : ∑ x, Complex.normSq (b x) = 1) (s : ℝ) (hs : 0 ≤ s)
    (hab : ∑ x, star (a x) * b x = (s : ℂ)) :
    Complex.normSq (∑ x, star (a x) * r x) + Complex.normSq (∑ x, star (b x) * r x) ≤
      (1 + s) * ∑ x, Complex.normSq (r x) := by
  set α := ∑ x, star (a x) * r x with hα
  set γ := ∑ x, star (b x) * r x with hγ
  let v : EuclideanSpace ℂ β := WithLp.toLp 2 (fun x => α * a x + γ * b x)
  let w : EuclideanSpace ℂ β := WithLp.toLp 2 r
  have hinner : inner ℂ v w = ((Complex.normSq α + Complex.normSq γ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have h : ∀ x, inner ℂ (v x) (w x) =
        star α * (star (a x) * r x) + star γ * (star (b x) * r x) := by
      intro x
      rw [RCLike.inner_apply]
      change r x * (starRingEnd ℂ) (α * a x + γ * b x) = _
      rw [map_add, map_mul, map_mul]
      simp only [starRingEnd_apply]
      ring
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hα, ← hγ]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    rfl
  have hw : ‖w‖ ^ 2 = ∑ x, Complex.normSq (r x) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq _).symm
  have hv : ‖v‖ ^ 2 = Complex.normSq α + Complex.normSq γ + 2 * s * (star α * γ).re := by
    rw [EuclideanSpace.norm_sq_eq]
    have h : ∀ x, ‖v x‖ ^ 2 = Complex.normSq α * Complex.normSq (a x) +
        Complex.normSq γ * Complex.normSq (b x) +
        2 * (star α * γ * (star (a x) * b x)).re := by
      intro x
      rw [← Complex.normSq_eq_norm_sq]
      change Complex.normSq (α * a x + γ * b x) = _
      rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul]
      congr 2
      have : α * a x * (starRingEnd ℂ) (γ * b x) =
          (starRingEnd ℂ) (star α * γ * (star (a x) * b x)) := by
        simp only [map_mul, starRingEnd_apply, star_star]
        ring
      rw [this, Complex.conj_re]
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ha, hb, hab, Complex.re_mul_ofReal]
    ring
  have hcross : 2 * (star α * γ).re ≤ Complex.normSq α + Complex.normSq γ := by
    have h1 : (star α * γ).re ≤ ‖α‖ * ‖γ‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖α‖ - ‖γ‖)]
  have hv' : ‖v‖ ^ 2 ≤ (1 + s) * (Complex.normSq α + Complex.normSq γ) := by
    rw [hv]
    nlinarith [mul_le_mul_of_nonneg_left hcross hs]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) v w
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))] at hcs
  have hS : 0 ≤ Complex.normSq α + Complex.normSq γ :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hW : 0 ≤ ∑ x, Complex.normSq (r x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsq : (Complex.normSq α + Complex.normSq γ) ^ 2 ≤
      ((1 + s) * (Complex.normSq α + Complex.normSq γ)) * ∑ x, Complex.normSq (r x) := by
    have h2 := pow_le_pow_left₀ hS hcs 2
    rw [mul_pow, hw] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hv' hW)
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by linarith) hW
  · nlinarith

end Bound

section Fid

variable {β I : Type} [Fintype β] [Fintype I]

/-- For `ρ = c ∑ |w_i⟩⟨w_i|`, the quadratic form at `a`. -/
lemma quad_of_decomp (ρ : Matrix β β ℂ) (c : ℝ) (w : I → β → ℂ)
    (hρ : ∀ p q, ρ p q = (c : ℂ) * ∑ i, w i p * star (w i q)) (a : β → ℂ) :
    (∑ p, star (a p) * (ρ *ᵥ a) p) =
      (c : ℂ) * ∑ i, (Complex.normSq (∑ p, star (a p) * w i p) : ℂ) := by
  have h : ∀ i, (Complex.normSq (∑ p, star (a p) * w i p) : ℂ) =
      ∑ p, ∑ q, star (a p) * w i p * (a q * star (w i q)) := by
    intro i
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    simp only [starRingEnd_apply, star_star]
  simp only [h, Matrix.mulVec, dotProduct, hρ, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma trace_of_decomp (ρ : Matrix β β ℂ) (c : ℝ) (w : I → β → ℂ)
    (hρ : ∀ p q, ρ p q = (c : ℂ) * ∑ i, w i p * star (w i q)) :
    ρ.trace.re = c * ∑ i, ∑ p, Complex.normSq (w i p) := by
  have h : ρ.trace = ((c * ∑ i, ∑ p, Complex.normSq (w i p) : ℝ) : ℂ) := by
    unfold Matrix.trace Matrix.diag
    simp only [hρ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    exact Complex.mul_conj _
  rw [h, Complex.ofReal_re]

end Fid

section Epr

variable {n : ℕ} (hn : 2 ≤ n)

/-- The EPR vector with the anchor relabelled. -/
noncomputable def phi : Bits (Fin n) × Bits (Fin n) → ℂ :=
  fun p => eprVec n (p.1 ∘ swA hn, p.2)

def pe : Bits (Fin n) × Bits (Fin n) ≃ Bits (Fin n) × Bits (Fin n) :=
  Equiv.prodCongr (rl (swA hn)) (Equiv.refl _)

lemma sqrt_inv_sq (n : ℕ) :
    star (((Real.sqrt 2 : ℂ) ^ n)⁻¹) * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
  have h : star (((Real.sqrt 2 : ℂ) ^ n)⁻¹) = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ := by
    rw [star_inv₀, star_pow]
    congr 2
    exact Complex.conj_ofReal _
  rw [h, ← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

lemma card_bits : (Fintype.card (Bits (Fin n)) : ℝ) = 2 ^ n := by
  simp [Bits, ZMod.card]

lemma epr_norm : ∑ p : Bits (Fin n) × Bits (Fin n), Complex.normSq (eprVec n p) = 1 := by
  have h : ∀ x y : Bits (Fin n), Complex.normSq (eprVec n (x, y)) =
      if x = y then ((2 : ℝ) ^ n)⁻¹ else 0 := by
    intro x y
    unfold eprVec
    dsimp only
    split_ifs
    · have := sqrt_inv_sq n
      rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self] at this
      exact_mod_cast this
    · exact map_zero _
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [card_bits]
  exact mul_inv_cancel₀ (by positivity)

lemma phi_norm : ∑ p : Bits (Fin n) × Bits (Fin n), Complex.normSq (phi hn p) = 1 := by
  rw [← epr_norm (n := n)]
  exact Fintype.sum_equiv (pe hn) _ _ fun p => rfl

lemma fix_card : 2 * (Finset.univ.filter (fun x : Bits (Fin n) => x ∘ swA hn = x)).card ≤ 2 ^ n := by
  set F := Finset.univ.filter (fun x : Bits (Fin n) => x ∘ swA hn = x) with hF
  let d : Bits (Fin n) := Pi.single ⟨0, by omega⟩ 1
  have hinj : Function.Injective (fun x : Bits (Fin n) => x + d) := add_left_injective d
  have hdis : Disjoint F (F.image (fun x => x + d)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
    rw [hF, Finset.mem_filter] at hx hy
    have h1 := congrFun hx.2 ⟨0, by omega⟩
    have h2 := congrFun hy.2 ⟨0, by omega⟩
    have hs : swA hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
    simp only [Function.comp_apply, hs] at h1 h2
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    rw [← hyx] at h1
    simp only [Pi.add_apply, d, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at h1
    rw [h2] at h1
    have h3 : ∀ z : ZMod 2, z + 1 = z → False := by decide
    exact h3 _ h1.symm
  have h := Finset.card_le_univ (F ∪ F.image (fun x => x + d))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hinj] at h
  have hc : Fintype.card (Bits (Fin n)) = 2 ^ n := by simp [Bits, ZMod.card]
  omega

lemma epr_phi : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧
    ∑ p : Bits (Fin n) × Bits (Fin n), star (eprVec n p) * phi hn p = (s : ℂ) := by
  set F := Finset.univ.filter (fun x : Bits (Fin n) => x ∘ swA hn = x) with hF
  refine ⟨F.card * ((2 : ℝ) ^ n)⁻¹, by positivity, ?_, ?_⟩
  · have h : (2 : ℝ) * F.card ≤ 2 ^ n := by exact_mod_cast fix_card hn
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  · have h : ∀ x y : Bits (Fin n), star (eprVec n (x, y)) * phi hn (x, y) =
        if x = y then (if x ∘ swA hn = x then ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) else 0) else 0 := by
      intro x y
      unfold phi eprVec
      dsimp only
      by_cases hxy : x = y
      · subst hxy
        by_cases hs : x ∘ swA hn = x
        · simp only [if_true, if_pos hs]
          exact sqrt_inv_sq n
        · simp only [if_neg hs, mul_zero, if_true]
      · rw [if_neg hxy, if_neg hxy, star_zero, zero_mul]
    rw [Fintype.sum_prod_type]
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_filter, ← hF, Finset.sum_const, nsmul_eq_mul]
    push_cast
    rfl

end Epr

/-! ## No extractor can have fidelity above `3/4` -/

theorem extract_bound {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ) (hn : 2 ≤ n)
    (L : ℝ → ℝ) (Δ t : ℝ) (E : Extractor95 n m lam P (regionMem P t (L t - Δ) (L t + Δ))) :
    fidPure (eprVec n) (rhoHat95 P L Δ t E) ≤ 3 / 4 * (rhoHat95 P L Δ t E).trace.re := by
  classical
  set ρ := rhoHat95 P L Δ t E with hρdef
  let R := regionMem P t (L t - Δ) (L t + Δ)
  let ψ : Omega95 n m lam σ.N → Bits (Fin n ⊕ P.Cell) → ℂ := fun ω =>
    P.stateAt (Fin n) (fun _ _ => orc95 ω) (initState95 P ω) t
  let K : Omega95 n m lam σ.N → Fin E.r → Matrix (Bits (Fin n)) (Bits {c // R c}) ℂ := fun ω =>
    E.K (pp95 ω) (heardTranscript (HeardL σ t (L t - Δ)) ω.2.2.2.2.2.1)
      (heardTranscript (HeardR σ t (L t + Δ)) ω.2.2.2.2.2.2)
  let w : Omega95 n m lam σ.N × Fin E.r × Bits {c // ¬ R c} →
      Bits (Fin n) × Bits (Fin n) → ℂ := fun i p =>
    ∑ b, K i.1 i.2.1 p.2 b *
      ψ i.1 (Sum.elim p.1 (fun c => if h : R c then b ⟨c, h⟩ else i.2.2 ⟨c, h⟩))
  have hdec : ∀ p q, ρ p q =
      ((((Fintype.card (Omega95 n m lam σ.N) : ℝ)⁻¹ : ℝ)) : ℂ) * ∑ i, w i p * star (w i q) := by
    intro p q
    rw [hρdef, rhoHat_eq, avgMat_apply', Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    change krausRight (K ω) (regState P R (ψ ω)) p q = _
    unfold krausRight
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, regState, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  have hc : (0 : ℝ) ≤ (Fintype.card (Omega95 n m lam σ.N) : ℝ)⁻¹ := by positivity
  have hq := quad_of_decomp ρ _ w hdec
  have hinv : (∑ p, star (phi hn p) * (ρ *ᵥ phi hn) p) =
      ∑ p, star (eprVec n p) * (ρ *ᵥ eprVec n) p := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Fintype.sum_equiv (pe hn) _ _ fun p => ?_
    refine Fintype.sum_equiv (pe hn) _ _ fun q => ?_
    have h : ρ (pe hn p) (pe hn q) = ρ p q := rhoHat_inv P hn L Δ t E p.1 q.1 p.2 q.2
    rw [h]
    rfl
  obtain ⟨s, hs0, hs, hs'⟩ := epr_phi hn
  have hsum : ∑ i, (Complex.normSq (∑ p, star (eprVec n p) * w i p) +
      Complex.normSq (∑ p, star (phi hn p) * w i p)) ≤
      (1 + s) * ∑ i, ∑ p, Complex.normSq (w i p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      two_vec _ _ (w i) epr_norm (phi_norm hn) s hs0 hs'
  have hF : ∀ a : Bits (Fin n) × Bits (Fin n) → ℂ,
      (∑ p, star (a p) * (ρ *ᵥ a) p).re = (Fintype.card (Omega95 n m lam σ.N) : ℝ)⁻¹ *
        ∑ i, Complex.normSq (∑ p, star (a p) * w i p) := by
    intro a
    rw [hq a, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : fidPure (eprVec n) ρ = (Fintype.card (Omega95 n m lam σ.N) : ℝ)⁻¹ *
      ∑ i, Complex.normSq (∑ p, star (eprVec n p) * w i p) := by
    unfold fidPure inner'
    exact hF _
  have h2 : fidPure (eprVec n) ρ = (Fintype.card (Omega95 n m lam σ.N) : ℝ)⁻¹ *
      ∑ i, Complex.normSq (∑ p, star (phi hn p) * w i p) := by
    unfold fidPure inner'
    rw [← hF (phi hn), hinv]
  have htr := trace_of_decomp ρ _ w hdec
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  rw [Finset.sum_add_distrib, mul_add, ← h1, ← h2, mul_left_comm, ← htr] at hmul
  have htr0 : 0 ≤ ρ.trace.re := by
    rw [htr]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hs htr0]

/-- Consequence: a successful extraction with probability `1` has fidelity at most `3/4`. -/
theorem beta_le {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ) (hn : 2 ≤ n)
    (L : ℝ → ℝ) (Δ t β : ℝ) (h : ExtractsAt95 P L Δ t 1 β) : β ≤ 3 / 4 := by
  obtain ⟨E, h1, h2⟩ := h
  have h3 := h2.trans (extract_bound P hn L Δ t E)
  by_contra hc
  have := mul_lt_mul_of_pos_right (not_le.1 hc) (lt_of_lt_of_le one_pos h1)
  linarith

end QubitTracking.Dev.Q713M
end

section
set_option autoImplicit false

namespace QubitTracking.Supplement

open QubitTracking
open PPADSIS.SubexpSIS (PolyBounded Negligible)

end QubitTracking.Supplement
end

section
set_option autoImplicit false

namespace QubitTracking.Supplement

open QubitTracking
open PPADSIS.SubexpSIS (PolyBounded Negligible)

lemma false_of_beta (ν : ℕ → ℝ) (hν : Negligible ν) (h : ∀ l ≥ 8, 1 - ν l ≤ 3 / 4) : False := by
  obtain ⟨l₀, h0⟩ := hν.2 1 one_pos
  set l := max l₀ 8 with hl
  have hl8 : 8 ≤ l := le_max_right _ _
  have hνl : ν l ≤ 1 / 8 := by
    refine (h0 l (le_max_left _ _)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hl8)
  have := h l hl8
  linarith

theorem chk_theorem_9_3_extraction_disproof : ¬ (
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
            ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
              (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
                ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                  ∀ l, ExtractsAt95 (P l) (fun _ => L) (Δ l) t (accProb95 (P l))
                    (1 - C * (Real.log (1 / accProb95 (P l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                      - ν l)) := by
  rintro ⟨C, _, H⟩
  have hid : PolyBounded (fun l => l) := ⟨1, fun l => by simp⟩
  have hL : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1p : PolyBounded (fun _ => 1) := QubitTracking.Dev.Q713E.pb_const 1
  have hpar : Params92 (fun l => l) (fun l => l) (fun _ => 1) (fun _ => 1) :=
    ⟨hid, hid, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨one_pos, le_rfl⟩, fun _ => le_rfl, h1p⟩
  obtain ⟨P, hP, _, hacc, _⟩ := QubitTracking.Dev.Q713E.family_nd (fun l => l) (fun l => l)
    (fun _ => sched92 0 0 1 1) 0 (fun _ i => 0 + (i : ℝ) * (1 / (((1 : ℕ) : ℝ) + 2)))
    (fun _ => QubitTracking.Dev.Q713E.served92 0 0 1 1 hL one_pos) hid hid h1p
  obtain ⟨ν, hν, hext⟩ := H _ _ _ _ hpar 0 hL 0 P hP (fun _ => 1) h1p
    (fun l => by rw [hacc l]; norm_num)
  refine false_of_beta ν hν fun l hl => ?_
  have h := QubitTracking.Dev.Q713M.beta_le (P l) (by omega) (fun _ => 0) 1 0
    (1 - C * (Real.log (1 / accProb95 (P l)) / ((1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - ν l)
    (by have := hext l; rwa [hacc l] at this ⊢)
  rw [hacc l, div_one, Real.log_one, zero_div, Real.zero_rpow (by norm_num), mul_zero,
    sub_zero] at h
  exact h

theorem chk_theorem_9_3_disproof : ¬ (
    (∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
      ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
        ∃ P : (l : ℕ) → Prover95 (n l) (m l) l (sched92 L t (Δ l) (γ l)),
          IsQPT P ∧ (∀ l, IsAtPoint (P l) L) ∧ (∀ l, accProb95 (P l) = 1) ∧
            ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧ ∀ l, ndDist95 (P l) ≤ ν l) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
            ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
              (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
                ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                  ∀ l, ExtractsAt95 (P l) (fun _ => L) (Δ l) t (accProb95 (P l))
                    (1 - C * (Real.log (1 / accProb95 (P l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                      - ν l)) ∧
    (∀ q : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded q → (∀ l, 1 ≤ q l) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ),
          Params92 n m Δ (fun l => max 1 ⌈c * (l : ℝ) * (q l : ℝ) ^ 4⌉₊) →
          ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            ∀ P : (l : ℕ) → Prover95 (n l) (m l) l
                (sched92 L t (Δ l) (max 1 ⌈c * (l : ℝ) * (q l : ℝ) ^ 4⌉₊)), IsQPT P →
              ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
                (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
                  ∃ l₀ : ℕ, ∀ l ≥ l₀,
                    ExtractsAt95 (P l) (fun _ => L) (Δ l) t (accProb95 (P l))
                      (1 - 1 / (q l : ℝ)))) :=
  fun h => chk_theorem_9_3_extraction_disproof h.2.1

end QubitTracking.Supplement

namespace QubitTracking

open PPADSIS.SubexpSIS (PolyBounded Negligible)

end QubitTracking
end

theorem solution : type_of% @QubitTracking.Supplement.chk_theorem_9_3_disproof := @QubitTracking.Supplement.chk_theorem_9_3_disproof
