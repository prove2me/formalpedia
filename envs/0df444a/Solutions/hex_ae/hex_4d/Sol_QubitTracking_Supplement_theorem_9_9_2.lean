-- Prove2me | solution 2 for QubitTracking.Supplement.theorem_9_9
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:42:11.665166+00:00
-- url     : https://prove2.me/submissions/8d18e6f8-4b78-4391-aeff-a84bca0e6052

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_d3.hex_be.Def_QubitTracking_sched95
import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92
import Definitions.hex_37.hex_fb.Def_QubitTracking_Supplement_ndDist95
import Definitions.hex_92.hex_c9.Def_QubitTracking_Supplement_zeta98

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

variable [Fintype ι] [DecidableEq ι]

end Local

section Gates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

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

/-! ### CNOT -/

/-! ### Controlled Hadamard -/

/-! ### Composing the Hadamards -/

end Gen

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Dev.Q713BCore

/-! ## The anchor state -/

/-! ## The honest prover -/

variable (n m lam N : ℕ)

variable {n m lam N}

/-! ### Execution -/

variable (ω : Omega95 n m lam N)

/-! ### All rounds -/

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713E

open QubitTracking QubitTracking.Dev.Q713BCore

/-! ## The honest prover in spacetime -/

section Prover

variable {n m lam : ℕ} {σ : Sched} {pos : ℝ → ℝ} {T : Fin (σ.N + 1) → ℝ}

/-! ### Acceptance -/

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

end Wires

section State

variable {σ : Sched} {lam inLen respLen : ℕ} {κ : Type} {inL outL : κ → ℕ}
  (P : Prover σ lam inLen respLen κ inL outL) {A : Type} [Fintype A] [DecidableEq A]

end State

/-! ## Invariance of the extracted state -/

section Rho

variable {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ) (hn : 2 ≤ n)

end Rho

/-! ## The fidelity bound -/

section Bound

variable {β : Type} [Fintype β]

end Bound

section Fid

variable {β I : Type} [Fintype β] [Fintype I]

end Fid

section Epr

variable {n : ℕ} (hn : 2 ≤ n)

end Epr

/-! ## No extractor can have fidelity above `3/4` -/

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

end QubitTracking.Supplement

namespace QubitTracking

open PPADSIS.SubexpSIS (PolyBounded Negligible)

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

open QubitTracking

/-! ### Matrices: locality, unitarity -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The split of a bit assignment into the wires of `w` and the others. -/
noncomputable def splitE {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) :
    Bits ι ≃ Bits (Fin k) × ({i : ι // ∀ j, w j ≠ i} → ZMod 2) := by
  classical
  refine
    { toFun := fun f => (f ∘ w, fun i => f i.1)
      invFun := fun p i => if h : ∀ j, w j ≠ i then p.2 ⟨i, h⟩
        else Function.extend w p.1 (fun _ => 0) i
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    funext i
    by_cases h : ∀ j, w j ≠ i
    · simp [h]
    · simp only [dif_neg h]
      push Not at h
      obtain ⟨j, rfl⟩ := h
      rw [hw.extend_apply]
      rfl
  · intro p
    refine Prod.ext ?_ ?_
    · funext j
      have h : ¬ ∀ j', w j' ≠ w j := fun h => h j rfl
      simp only [Function.comp_apply, dif_neg h, hw.extend_apply]
    · funext i
      simp only [dif_pos i.2, Subtype.coe_eta]

lemma splitE_apply {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (f : Bits ι) :
    splitE w hw f = (f ∘ w, fun i => f i.1) := rfl

open Kronecker in
lemma onWires_eq_kron {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    [DecidableEq ({i : ι // ∀ j, w j ≠ i} → ZMod 2)]
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = (U ⊗ₖ (1 : Matrix ({i : ι // ∀ j, w j ≠ i} → ZMod 2)
      ({i : ι // ∀ j, w j ≠ i} → ZMod 2) ℂ)).submatrix (splitE w hw) (splitE w hw) := by
  ext f g
  rw [Matrix.submatrix_apply, splitE_apply, splitE_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  unfold onWires
  have h : (∀ i, (∀ j, w j ≠ i) → f i = g i) ↔
      (fun i : {i : ι // ∀ j, w j ≠ i} => f i.1) = (fun i => g i.1) := by
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  by_cases hc : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos hc, if_pos (h.1 hc), mul_one]
  · rw [if_neg hc, if_neg (fun e => hc (h.2 e)), mul_zero]

open Kronecker in
lemma onWires_unitary {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', onWires_eq_kron w hw, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    mul_one]
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The permutation matrix of `τ` (`|g⟩ ↦ |τ g⟩`). -/
def permM {α : Type*} [DecidableEq α] (τ : α → α) : Matrix α α ℂ :=
  fun f g => if f = τ g then 1 else 0

lemma permM_unitary {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) : permM τ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (τ a)]
  · simp [hτ.eq_iff]
  · intro c _ hc
    simp [hc]
  · simp

lemma permM_mulVec {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) (ψ : α → ℂ) (h : α) : (permM τ *ᵥ ψ) (τ h) = ψ h := by
  unfold Matrix.mulVec dotProduct permM
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc
    dsimp only
    rw [if_neg (fun e => hc (hτ e).symm), zero_mul]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma queryMat_eq_permM {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ τ : Bits ι → Bits ι, Function.Involutive τ ∧ queryMat h inp out = permM τ ∧
      (∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → τ g i = g i) := by
  classical
  have hout : Function.Injective out := fun x y e =>
    Sum.inr_injective (hw (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hio : ∀ i j, out j ≠ inp i := fun i j e => by
    have := hw (a₁ := Sum.inr j) (a₂ := Sum.inl i) e
    cases this
  set τ : Bits ι → Bits ι := fun g i => g i + Function.extend out (h (g ∘ inp)) 0 i with hτ
  have h1 : ∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j := fun g j => by
    simp only [hτ, hout.extend_apply]
  have h2 : ∀ g i, (∀ j, out j ≠ i) → τ g i = g i := fun g i hi => by
    simp only [hτ]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hi j e)]
    simp
  have hinp : ∀ g, τ g ∘ inp = g ∘ inp := fun g => by
    funext i
    exact h2 g (inp i) (hio i)
  refine ⟨τ, ?_, ?_, h1, h2⟩
  · intro g
    funext i
    have e : τ (τ g) i = τ g i + Function.extend out (h (g ∘ inp)) 0 i := by
      show τ g i + Function.extend out (h (τ g ∘ inp)) 0 i = _
      rw [hinp]
    rw [e]
    show g i + Function.extend out (h (g ∘ inp)) 0 i + Function.extend out (h (g ∘ inp)) 0 i = g i
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · ext f g
    unfold queryMat permM
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hoff, hon⟩
      funext i
      by_cases hi : ∀ j, out j ≠ i
      · rw [h2 g i hi, hoff i hi]
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        rw [h1, hon]
    · rintro rfl
      exact ⟨fun i hi => h2 g i hi, h1 g⟩

lemma gate_mat_unitary (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : g.mat orc ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  cases g with
  | one c U => exact onWires_unitary _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    refine onWires_unitary _ ?_ U
    intro a b e
    have hne : c₁ ≠ c₂ := hg
    fin_cases a <;> fin_cases b <;> simp [pairWires] at e ⊢
    · exact hne e
    · exact hne e.symm
  | query k inp out =>
    obtain ⟨τ, hτ, e, _⟩ := queryMat_eq_permM (orc k) inp out hg
    show queryMat (orc k) inp out ∈ _
    rw [e]
    exact permM_unitary τ hτ.injective

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

lemma foldl_mul_acc {β α : Type*} [Monoid β] (F : α → β) (l : List α) (acc : β) :
    l.foldl (fun acc x => F x * acc) acc = l.foldl (fun acc x => F x * acc) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (F a * acc), ih (F a), mul_assoc]

lemma circMat_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  unfold circMat
  rw [List.foldl_cons, mul_one, foldl_mul_acc (fun g : Gate ι κ inLen outLen => g.mat orc)]

/-! ### Circuits that act as permutations of the basis -/

/-- `M` sends the amplitude at `h` to `Φ h`. -/
def Acts {α : Type*} [Fintype α] (M : Matrix α α ℂ) (Φ : α ≃ α) : Prop :=
  ∀ (ψ : α → ℂ) (h : α), (M *ᵥ ψ) (Φ h) = ψ h

lemma acts_nil (orc : OracleAssign κ inLen outLen) :
    Acts (circMat (ι := ι) orc []) (Equiv.refl _) := by
  intro ψ h
  simp [circMat]

lemma acts_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) (σ Φ : Bits ι ≃ Bits ι) (hg : Acts (g.mat orc) σ)
    (hgs : Acts (circMat orc gs) Φ) : Acts (circMat orc (g :: gs)) (σ.trans Φ) := by
  intro ψ h
  rw [circMat_cons, ← Matrix.mulVec_mulVec, Equiv.trans_apply, hgs, hg]

/-- The permutation unitary of an involution on `k` qubits. -/
def permU {k : ℕ} (σ : Bits (Fin k) → Bits (Fin k)) (hσ : Function.Involutive σ) :
    Matrix.unitaryGroup (Bits (Fin k)) ℂ :=
  ⟨permM σ, permM_unitary σ hσ.injective⟩

def cnotF (v : Bits (Fin 2)) : Bits (Fin 2) := ![v 0, v 1 + v 0]

lemma cnotF_inv : Function.Involutive cnotF := fun v => by
  funext i
  fin_cases i <;> simp [cnotF, add_assoc, CharTwo.add_self_eq_zero]

def cnotG (c t : ι) : Gate ι κ inLen outLen := .two c t (permU cnotF cnotF_inv)

lemma cnot_mat (orc : OracleAssign κ inLen outLen) (c t : ι) (hct : c ≠ t) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((cnotG c t : Gate ι κ inLen outLen).mat orc) σ ∧
      ∀ g, σ g = Function.update g t (g t + g c) := by
  have hinv : Function.Involutive (fun g : Bits ι => Function.update g t (g t + g c)) := by
    intro g
    simp [Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
  refine ⟨hinv.toPerm _, ?_, fun g => rfl⟩
  have e : (cnotG c t : Gate ι κ inLen outLen).mat orc =
      permM (fun g : Bits ι => Function.update g t (g t + g c)) := by
    ext f g
    show onWires (pairWires c t) (permM cnotF) f g = _
    unfold onWires permM
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      dsimp only
      by_cases hit : i = t
      · subst hit
        rw [Function.update_self]
        have := congrFun h2 1
        simpa [cnotF, pairWires] using this
      · rw [Function.update_of_ne hit]
        by_cases hic : i = c
        · subst hic
          have := congrFun h2 0
          simpa [cnotF, pairWires] using this
        · refine h1 i (fun j e => ?_)
          fin_cases j <;> simp [pairWires] at e
          · exact hic e.symm
          · exact hit e.symm
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      all_goals dsimp only
      · have : i ≠ t := fun e => hi 1 (by simp [pairWires, e])
        rw [Function.update_of_ne this]
      · funext j
        fin_cases j <;> simp [cnotF, pairWires, Function.update_of_ne hct]
  intro ψ h
  rw [e]
  exact permM_mulVec _ hinv.injective ψ h

/-- A list of CNOTs with distinct targets, none of which is a control. -/
lemma cnots_acts (orc : OracleAssign κ inLen outLen) {J : Type} (c t : J → ι)
    (hct : ∀ i j, c i ≠ t j) (ht : Function.Injective t) (l : List J) (hl : l.Nodup) :
    ∃ Φ : Bits ι ≃ Bits ι,
      Acts (circMat orc (l.map fun j => (cnotG (c j) (t j) : Gate ι κ inLen outLen))) Φ ∧
      (∀ g j, j ∈ l → Φ g (t j) = g (t j) + g (c j)) ∧
      (∀ g i, (∀ j ∈ l, t j ≠ i) → Φ g i = g i) := by
  induction l with
  | nil =>
    exact ⟨Equiv.refl _, acts_nil orc, fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨Φ, hΦ, h1, h2⟩ := ih hl'
    obtain ⟨σ, hσ, hσ'⟩ := cnot_mat orc (c a) (t a) (hct a a)
    refine ⟨σ.trans Φ, acts_cons orc _ _ σ Φ hσ hΦ, ?_, ?_⟩
    · intro g j hj
      rw [Equiv.trans_apply]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [h2 _ _ (fun k hk e => ha (by rw [← ht e]; exact hk)), hσ', Function.update_self]
      · have hne : t j ≠ t a := fun e => ha (by rw [← ht e]; exact hj)
        rw [h1 _ _ hj, hσ', Function.update_of_ne hne, Function.update_of_ne (hct j a)]
    · intro g i hi
      rw [Equiv.trans_apply, h2 _ _ (fun j hj => hi j (List.mem_cons_of_mem _ hj)), hσ',
        Function.update_of_ne (hi a List.mem_cons_self).symm]

lemma query_acts (orc : OracleAssign κ inLen outLen) (k : κ) (inp : Fin (inLen k) → ι)
    (out : Fin (outLen k) → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((Gate.query k inp out).mat orc) σ ∧
      (∀ g j, σ g (out j) = g (out j) + orc k (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → σ g i = g i) := by
  obtain ⟨τ, hτ, e, h1, h2⟩ := queryMat_eq_permM (orc k) inp out hw
  refine ⟨hτ.toPerm _, ?_, h1, h2⟩
  intro ψ h
  show (queryMat (orc k) inp out *ᵥ ψ) (τ h) = ψ h
  rw [e]
  exact permM_mulVec _ hτ.injective ψ h

end Generic

/-! ### Column spans -/

/-- `S ≤ T`-type facts: `U y` lies in the span of the first `k` columns if `y` vanishes beyond. -/
lemma mulVec_mem_colSpan {d : ℕ} (U : GL (Fin d) (ZMod 2)) (k : ℕ) (y : Bits (Fin d))
    (hy : ∀ j : Fin d, k ≤ (j : ℕ) → y j = 0) :
    (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y ∈ colSpan U k := by
  have e : (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y =
      ∑ j, y j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases h : (j : ℕ) < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)
  · rw [hy j (not_lt.1 h), zero_smul]
    exact Submodule.zero_mem _

lemma inv_mulVec_mulVec {d : ℕ} (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) :
    (↑U⁻¹ : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ ((U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y) =
      y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

lemma inv_mulVec_colSpan {d : ℕ} (U : GL (Fin d) (ZMod 2)) (k : ℕ) (s : Bits (Fin d))
    (hs : s ∈ colSpan U k) (i : Fin d) (hi : k ≤ (i : ℕ)) :
    ((↑U⁻¹ : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ s) i = 0 := by
  unfold colSpan at hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have e : (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) =
        (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [e, inv_mulVec_mulVec, Pi.single_eq_of_ne]
    intro h
    subst h
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]


end QubitTracking.Dev.Q713F
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

open QubitTracking QubitTracking.Supplement
open QubitTracking.Dev.Q713BCore (run run_nil run_cons run_append foldl_mul_mulVec)

/-! ### States with a fixed classical part -/

section Emb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (wV : Fin d → ι)

/-- `f` agrees with `g` off the wires of `wV`. -/
def OffEq (f g : Bits ι) : Prop := ∀ c, (∀ j, wV j ≠ c) → f c = g c

open Classical in
noncomputable def emb (φ : Bits (Fin d) → ℂ) (g : Bits ι) : Bits ι → ℂ :=
  fun f => if OffEq wV f g then φ (f ∘ wV) else 0

lemma act_emb (M : Matrix (Bits ι) (Bits ι) ℂ) (σ : Bits ι ≃ Bits ι) (hA : Acts M σ)
    (φ : Bits (Fin d) → ℂ) (g g' : Bits ι) (hV : ∀ f, σ f ∘ wV = f ∘ wV)
    (hiff : ∀ f, φ (f ∘ wV) ≠ 0 → (OffEq wV (σ f) g' ↔ OffEq wV f g)) :
    M *ᵥ emb wV φ g = emb wV φ g' := by
  classical
  funext f'
  obtain ⟨f, rfl⟩ := σ.surjective f'
  rw [hA]
  unfold emb
  rw [hV]
  by_cases h : φ (f ∘ wV) = 0
  · simp [h]
  · exact if_congr (hiff f h).symm rfl rfl

lemma normSq_emb (hw : Function.Injective wV) (φ : Bits (Fin d) → ℂ) (g : Bits ι) :
    QubitTracking.normSq (emb wV φ g) = QubitTracking.normSq φ := by
  classical
  unfold QubitTracking.normSq
  have hext1 : ∀ v : Bits (Fin d), Function.extend wV v g ∘ wV = v :=
    fun v => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ v : Bits (Fin d), OffEq wV (Function.extend wV v g) g := fun v c hc =>
    Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hc j hj)
  have hinj : Function.Injective (fun v : Bits (Fin d) => Function.extend wV v g) :=
    fun a b hab => by
      rw [← hext1 a, ← hext1 b]
      exact congrArg (· ∘ wV) hab
  symm
  refine Finset.sum_bij_ne_zero (fun v _ _ => Function.extend wV v g) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => hinj h) ?_ ?_
  · intro f _ hf
    have hoff : OffEq wV f g := by
      by_contra h
      apply hf
      simp [emb, h]
    have e : Function.extend wV (f ∘ wV) g = f := by
      funext c
      by_cases hc : ∃ j, wV j = c
      · obtain ⟨j, rfl⟩ := hc
        exact hw.extend_apply _ _ j
      · rw [Function.extend_apply' _ _ _ hc, hoff c (fun j hj => hc ⟨j, hj⟩)]
    refine ⟨f ∘ wV, Finset.mem_univ _, ?_, e⟩
    simpa [emb, if_pos hoff] using hf
  · intro v _ _
    simp [emb, if_pos (hext2 v), hext1]

variable {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)

lemma circ_run (gs : List (Gate ι κ inLen outLen)) (ψ : Bits ι → ℂ) :
    circMat orc gs *ᵥ ψ = run (fun G : Gate ι κ inLen outLen => G.mat orc) gs ψ := by
  unfold circMat
  rw [foldl_mul_mulVec (fun G : Gate ι κ inLen outLen => G.mat orc), one_mulVec]

lemma cnots_emb {J : Type} [Fintype J] (c t : J → ι) (hct : ∀ i j, c i ≠ t j)
    (ht : Function.Injective t) (htV : ∀ i j, wV i ≠ t j) (hcV : ∀ i j, wV i ≠ c j)
    (l : List J) (hl : l.Nodup) (hall : ∀ j, j ∈ l) (φ : Bits (Fin d) → ℂ) (g : Bits ι) :
    run (fun G : Gate ι κ inLen outLen => G.mat orc)
        (l.map fun j => (cnotG (c j) (t j) : Gate ι κ inLen outLen)) (emb wV φ g) =
      emb wV φ (fun i => g i + Function.extend t (g ∘ c) 0 i) := by
  obtain ⟨Φ, hΦ, h1, h2⟩ := cnots_acts (κ := κ) (inLen := inLen) (outLen := outLen) orc c t hct ht l hl
  rw [← circ_run]
  have h1' : ∀ f j, Φ f (t j) = f (t j) + f (c j) := fun f j => h1 f j (hall j)
  have h2' : ∀ (f : Bits ι) (i : ι), (∀ j, t j ≠ i) → Φ f i = f i :=
    fun f i hi => h2 f i (fun j _ => hi j)
  have hg1 : ∀ j, (fun i => g i + Function.extend t (g ∘ c) 0 i) (t j) = g (t j) + g (c j) :=
    fun j => by simp [ht.extend_apply]
  have hg2 : ∀ i, (∀ j, t j ≠ i) → (fun i => g i + Function.extend t (g ∘ c) 0 i) i = g i := by
    intro i hi
    show g i + Function.extend t (g ∘ c) 0 i = g i
    rw [Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hi j e), Pi.zero_apply, add_zero]
  refine act_emb wV _ Φ hΦ φ g _ (fun f => funext fun i => h2' f _ (fun j e => htV i j e.symm))
    (fun f _ => ⟨fun h => ?_, fun h => ?_⟩)
  · have hn : ∀ a, (∀ j, wV j ≠ a) → (∀ j, t j ≠ a) → f a = g a := by
      intro a ha hat
      have := h a ha
      rwa [h2' f a hat, hg2 a hat] at this
    intro a ha
    by_cases hat : ∃ j, t j = a
    · obtain ⟨j, rfl⟩ := hat
      have := h (t j) ha
      rw [h1', hg1, hn (c j) (fun i => hcV i j) (fun i e => hct j i e.symm)] at this
      exact add_right_cancel this
    · exact hn a ha (fun j e => hat ⟨j, e⟩)
  · intro a ha
    by_cases hat : ∃ j, t j = a
    · obtain ⟨j, rfl⟩ := hat
      rw [h1', hg1, h (t j) ha, h (c j) (fun i => hcV i j)]
    · have hat' : ∀ j, t j ≠ a := fun j e => hat ⟨j, e⟩
      rw [h2' f a hat', hg2 a hat', h a ha]

lemma query_emb (k : κ) (inp : Fin (inLen k) → ι) (out : Fin (outLen k) → ι)
    (hw : Function.Injective (Sum.elim inp out)) (houtV : ∀ i j, wV i ≠ out j)
    (y : Bits (Fin (outLen k))) (φ : Bits (Fin d) → ℂ) (g : Bits ι)
    (hy : ∀ f : Bits ι, φ (f ∘ wV) ≠ 0 →
      (∀ i, (∀ j, out j ≠ i) → (∀ j, wV j ≠ i) → f i = g i) → orc k (f ∘ inp) = y) :
    (Gate.query k inp out).mat orc *ᵥ emb wV φ g =
      emb wV φ (fun i => g i + Function.extend out y 0 i) := by
  have hout : Function.Injective out := fun x y e =>
    Sum.inr_injective (hw (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hio : ∀ i j, out j ≠ inp i := fun i j e => by
    have := hw (a₁ := Sum.inr j) (a₂ := Sum.inl i) e
    cases this
  obtain ⟨σ, hσ, h1, h2⟩ := query_acts orc k inp out hw
  have hg1 : ∀ j, (fun i => g i + Function.extend out y 0 i) (out j) = g (out j) + y j :=
    fun j => by simp [hout.extend_apply]
  have hg2 : ∀ i, (∀ j, out j ≠ i) → (fun i => g i + Function.extend out y 0 i) i = g i := by
    intro i hi
    show g i + Function.extend out y 0 i = g i
    rw [Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hi j e), Pi.zero_apply, add_zero]
  have hinp : ∀ f, σ f ∘ inp = f ∘ inp := fun f => funext fun i => h2 f (inp i) (hio i)
  refine act_emb wV _ σ hσ φ g _ (fun f => funext fun i => h2 f _ (fun j e => houtV i j e.symm))
    (fun f hf => ⟨fun h => ?_, fun h => ?_⟩)
  · have hn : ∀ i, (∀ j, out j ≠ i) → (∀ j, wV j ≠ i) → f i = g i := by
      intro i hi hiV
      have := h i hiV
      rwa [h2 f i hi, hg2 i hi] at this
    have hq := hy f hf hn
    intro a ha
    by_cases hat : ∃ j, out j = a
    · obtain ⟨j, rfl⟩ := hat
      have := h (out j) ha
      rw [h1, hg1, hq] at this
      exact add_right_cancel this
    · exact hn a (fun j e => hat ⟨j, e⟩) ha
  · have hq := hy f hf (fun i _ hi => h i hi)
    intro a ha
    by_cases hat : ∃ j, out j = a
    · obtain ⟨j, rfl⟩ := hat
      rw [h1, hg1, h (out j) ha, hq]
    · have hat' : ∀ j, out j ≠ a := fun j e => hat ⟨j, e⟩
      rw [h2 f a hat', hg2 a hat', h a ha]

end Emb

/-! ### The controlled Hadamard gate -/

noncomputable def h1 (a b : ZMod 2) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * sgn (a * b)

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by
  have : (1 : ZMod 2).val = 1 := by decide
  simp [sgn, this]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, h]

lemma sgn_sum {J : Type*} (s : Finset J) (f : J → ZMod 2) : sgn (∑ j ∈ s, f j) = ∏ j ∈ s, sgn (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

lemma inv_sqrt_two : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma h1_orth (a c : ZMod 2) : ∑ b, h1 a b * h1 b c = if a = c then 1 else 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have e : ∀ x y : ZMod 2, h1 a x * h1 y c =
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (sgn (a * x) * sgn (y * c)) := by
    intro x y
    unfold h1
    ring
  rw [sum_zmod2, e, e, inv_sqrt_two]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp [sgn_zero, sgn_one, h10] <;> norm_num

/-- Controlled Hadamard: control qubit `0`, target qubit `1`. -/
noncomputable def CHm : Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ :=
  fun p q => if p 0 = q 0 then
    (if p 0 = 0 then (if p 1 = q 1 then 1 else 0) else h1 (p 1) (q 1)) else 0

lemma sum_bits2 {M : Type*} [AddCommMonoid M] (F : Bits (Fin 2) → M) :
    ∑ a, F a = ∑ x : ZMod 2, ∑ y : ZMod 2, F ![x, y] := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp F, Fintype.sum_prod_type]
  rfl

lemma CHm_mul_self : CHm * CHm = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  ext p q
  rw [Matrix.mul_apply, sum_bits2, Matrix.one_apply]
  have hpq : (p = q) ↔ (p 0 = q 0 ∧ p 1 = q 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩
      funext i
      fin_cases i
      exacts [a, b]
  simp only [hpq]
  have e1 : ∀ x y : ZMod 2, CHm p ![x, y] =
      if p 0 = x then (if p 0 = 0 then (if p 1 = y then 1 else 0) else h1 (p 1) y) else 0 :=
    fun x y => rfl
  have e2 : ∀ x y : ZMod 2, CHm ![x, y] q =
      if x = q 0 then (if x = 0 then (if y = q 1 then 1 else 0) else h1 y (q 1)) else 0 :=
    fun x y => rfl
  have key : ∀ x : ZMod 2, ∑ y : ZMod 2, CHm p ![x, y] * CHm ![x, y] q =
      if p 0 = x then (if x = q 0 then (if p 1 = q 1 then 1 else 0) else 0) else 0 := by
    intro x
    simp only [e1, e2]
    by_cases hx : p 0 = x
    · subst hx
      simp only [if_true]
      by_cases hq : p 0 = q 0
      · simp only [if_pos hq]
        by_cases h0 : p 0 = 0
        · simp only [if_pos h0]
          rw [sum_zmod2]
          rcases zmod2_cases (p 1) with a | a <;> rcases zmod2_cases (q 1) with b | b <;>
            simp [a, b, h10]
        · simp only [if_neg h0]
          exact h1_orth _ _
      · simp [if_neg hq]
    · simp [if_neg hx]
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [ite_and]

lemma CHm_herm : CHmᴴ = CHm := by
  ext p q
  have hs : ∀ a b : ZMod 2, star (h1 a b) = h1 b a := by
    intro a b
    unfold h1 sgn
    rw [mul_comm b a, star_mul', star_inv₀, star_pow, star_neg, star_one]
    congr 2
    exact Complex.conj_ofReal _
  rw [Matrix.conjTranspose_apply]
  unfold CHm
  by_cases h : p 0 = q 0
  · rw [if_pos h.symm, if_pos h, h]
    split_ifs with h0 h1' h2
    · simp
    · exact absurd h1'.symm h2
    · exact absurd (‹p 1 = q 1›).symm h1'
    · simp
    · exact hs _ _
  · rw [if_neg (fun e => h e.symm), if_neg h, star_zero]

noncomputable def CHu : Matrix.unitaryGroup (Bits (Fin 2)) ℂ :=
  ⟨CHm, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, CHm_herm, CHm_mul_self]⟩

/-- Hadamard on qubit `k` of a `d`-qubit state. -/
noncomputable def H1op {d : ℕ} (k : Fin d) (φ : Bits (Fin d) → ℂ) : Bits (Fin d) → ℂ :=
  fun v => ∑ b : ZMod 2, h1 (v k) b * φ (Function.update v k b)

lemma H1op_H1op {d : ℕ} (k : Fin d) (φ : Bits (Fin d) → ℂ) : H1op k (H1op k φ) = φ := by
  funext v
  unfold H1op
  simp only [Function.update_self, Function.update_idem, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, h1_orth, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

lemma foldl_H1_reverse {d : ℕ} (l : List (Fin d)) (φ : Bits (Fin d) → ℂ) :
    l.reverse.foldl (fun χ k => H1op k χ) (l.foldl (fun χ k => H1op k χ) φ) = φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, H1op_H1op]

noncomputable def Hs {d : ℕ} (s : Finset (Fin d)) : Matrix (Bits (Fin d)) (Bits (Fin d)) ℂ :=
  fun x y => ∏ k, if k ∈ s then h1 (x k) (y k) else if x k = y k then 1 else 0

lemma Hs_empty {d : ℕ} : Hs (∅ : Finset (Fin d)) = 1 := by
  ext x y
  unfold Hs
  simp only [Finset.notMem_empty, if_false]
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma H1op_Hs {d : ℕ} (a : Fin d) (s : Finset (Fin d)) (ha : a ∉ s) (φ : Bits (Fin d) → ℂ) :
    H1op a (Hs s *ᵥ φ) = Hs (insert a s) *ᵥ φ := by
  funext x
  unfold H1op
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  set P : ℂ := ∏ k ∈ Finset.univ.erase a,
    (if k ∈ s then h1 (x k) (y k) else if x k = y k then 1 else 0) with hP
  have e1 : ∀ b, Hs s (Function.update x a b) y = (if b = y a then 1 else 0) * P := by
    intro b
    unfold Hs
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), if_neg ha, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have e2 : Hs (insert a s) x y = h1 (x a) (y a) * P := by
    unfold Hs
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), if_pos (Finset.mem_insert_self _ _)]
    congr 1
    refine Finset.prod_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hk, false_or]
  simp only [e1, e2, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma foldl_H1_Hs {d : ℕ} (l : List (Fin d)) (hl : l.Nodup) (s : Finset (Fin d))
    (hs : ∀ a ∈ l, a ∉ s) (φ : Bits (Fin d) → ℂ) :
    l.foldl (fun χ k => H1op k χ) (Hs s *ᵥ φ) = Hs (s ∪ l.toFinset) *ᵥ φ := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rw [List.foldl_cons, H1op_Hs a s (hs a List.mem_cons_self), ih hl']
    · congr 2
      ext k
      simp [or_left_comm]
    · intro b hb h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact ha hb
      · exact hs b (List.mem_cons_of_mem _ hb) h

lemma foldl_H1_all (d : ℕ) (φ : Bits (Fin d) → ℂ) :
    (List.finRange d).foldl (fun χ k => H1op k χ) φ = hadamard (Fin d) *ᵥ φ := by
  have h := foldl_H1_Hs (List.finRange d) (List.nodup_finRange d) ∅ (by simp) φ
  rw [Hs_empty, one_mulVec] at h
  rw [h]
  congr 1
  ext x y
  have e : (∅ : Finset (Fin d)) ∪ (List.finRange d).toFinset = Finset.univ := by
    ext k; simp
  rw [e]
  unfold Hs hadamard h1 dotProduct
  simp only [Finset.mem_univ, if_true]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, sgn_sum, inv_pow]

section CH

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma onWires_mulVec {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) (ψ : Bits ι → ℂ) (f : Bits ι) :
    (onWires w U *ᵥ ψ) f = ∑ a, U (f ∘ w) a * ψ (Function.extend w a f) := by
  classical
  have hext1 : ∀ a : Bits (Fin k), Function.extend w a f ∘ w = a :=
    fun a => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ (a : Bits (Fin k)) i, (∀ j, w j ≠ i) → Function.extend w a f i = f i :=
    fun a i hi => Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)
  have hinj : Function.Injective (fun a : Bits (Fin k) => Function.extend w a f) :=
    fun a b hab => by
      rw [← hext1 a, ← hext1 b]
      exact congrArg (· ∘ w) hab
  unfold Matrix.mulVec dotProduct
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => Function.extend w a f) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => hinj h) ?_ ?_
  · intro g _ hg
    have hoff : ∀ i, (∀ j, w j ≠ i) → f i = g i := by
      by_contra h
      apply hg
      show onWires w U f g * ψ g = 0
      unfold onWires
      rw [if_neg h, zero_mul]
    have e : Function.extend w (g ∘ w) f = g := by
      funext c
      by_cases hc : ∃ j, w j = c
      · obtain ⟨j, rfl⟩ := hc
        exact hw.extend_apply _ _ j
      · rw [Function.extend_apply' _ _ _ hc, hoff c (fun j hj => hc ⟨j, hj⟩)]
    refine ⟨g ∘ w, Finset.mem_univ _, ?_, e⟩
    have hg' : onWires w U f g * ψ g ≠ 0 := hg
    unfold onWires at hg'
    rw [if_pos hoff] at hg'
    rwa [e]
  · intro a _ _
    unfold onWires
    dsimp only
    rw [if_pos (fun i hi => (hext2 a i hi).symm), hext1]

lemma extend_pair {x y : ι} (hxy : x ≠ y) (a : Bits (Fin 2)) (f : Bits ι) :
    Function.extend (pairWires x y) a f = Function.update (Function.update f x (a 0)) y (a 1) := by
  have hinj : Function.Injective (pairWires x y) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [pairWires] at e ⊢
    · exact hxy e
    · exact hxy e.symm
  funext c
  by_cases hy : c = y
  · subst hy
    rw [Function.update_self]
    exact hinj.extend_apply a f 1
  · rw [Function.update_of_ne hy]
    by_cases hx : c = x
    · subst hx
      rw [Function.update_self]
      exact hinj.extend_apply a f 0
    · rw [Function.update_of_ne hx, Function.extend_apply']
      rintro ⟨j, e⟩
      fin_cases j
      · exact hx e.symm
      · exact hy e.symm

variable {d : ℕ} (wV : Fin d → ι) {κ : Type} {inLen outLen : κ → ℕ}
  (orc : OracleAssign κ inLen outLen)

lemma CH_emb (hw : Function.Injective wV) (ctrl : ι) (hc : ∀ j, wV j ≠ ctrl) (k : Fin d)
    (φ : Bits (Fin d) → ℂ) (g : Bits ι) :
    (Gate.two ctrl (wV k) CHu : Gate ι κ inLen outLen).mat orc *ᵥ emb wV φ g =
      emb wV (if g ctrl = 0 then φ else H1op k φ) g := by
  classical
  have hne : ctrl ≠ wV k := fun e => hc k e.symm
  have hinj : Function.Injective (pairWires ctrl (wV k)) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [pairWires] at e ⊢
    · exact hne e
    · exact hne e.symm
  funext f
  show (onWires (pairWires ctrl (wV k)) CHm *ᵥ emb wV φ g) f = _
  rw [onWires_mulVec _ hinj, sum_bits2]
  have h0 : (f ∘ pairWires ctrl (wV k)) 0 = f ctrl := rfl
  have h1' : (f ∘ pairWires ctrl (wV k)) 1 = f (wV k) := rfl
  have key : ∀ x y : ZMod 2,
      CHm (f ∘ pairWires ctrl (wV k)) ![x, y] *
        emb wV φ g (Function.extend (pairWires ctrl (wV k)) ![x, y] f) =
      if f ctrl = x then
        (if f ctrl = 0 then (if f (wV k) = y then 1 else 0) else h1 (f (wV k)) y) *
          (if OffEq wV f g then φ (Function.update (f ∘ wV) k y) else 0)
      else 0 := by
    intro x y
    have e : CHm (f ∘ pairWires ctrl (wV k)) ![x, y] =
        if f ctrl = x then (if f ctrl = 0 then (if f (wV k) = y then 1 else 0)
          else h1 (f (wV k)) y) else 0 := rfl
    have e' : Function.extend (pairWires ctrl (wV k)) ![x, y] f =
        Function.update (Function.update f ctrl x) (wV k) y := extend_pair hne _ _
    rw [e, e']
    by_cases hx : f ctrl = x
    · subst hx
      simp only [if_true, Function.update_eq_self]
      congr 1
      unfold emb
      have hoff : OffEq wV (Function.update f (wV k) y) g ↔ OffEq wV f g := by
        constructor
        · intro h c hcV
          have := h c hcV
          rwa [Function.update_of_ne (fun e => hcV k e.symm)] at this
        · intro h c hcV
          rw [Function.update_of_ne (fun e => hcV k e.symm)]
          exact h c hcV
      rw [Function.update_comp_eq_of_injective f hw k y]
      exact if_congr hoff rfl rfl
    · simp only [if_neg hx, zero_mul]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold emb
  by_cases hoff : OffEq wV f g
  · simp only [if_pos hoff]
    rw [hoff ctrl hc]
    by_cases h0g : g ctrl = 0
    · simp only [if_pos h0g, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      rw [show f (wV k) = (f ∘ wV) k from rfl, Function.update_eq_self]
    · simp only [if_neg h0g]
      rfl
  · simp only [if_neg hoff, mul_zero, Finset.sum_const_zero]

lemma CHs_emb (hw : Function.Injective wV) (ctrl : ι) (hc : ∀ j, wV j ≠ ctrl)
    (l : List (Fin d)) (φ : Bits (Fin d) → ℂ) (g : Bits ι) :
    run (fun G : Gate ι κ inLen outLen => G.mat orc)
        (l.map fun k => (Gate.two ctrl (wV k) CHu : Gate ι κ inLen outLen)) (emb wV φ g) =
      emb wV (if g ctrl = 0 then φ else l.foldl (fun χ k => H1op k χ) φ) g := by
  induction l generalizing φ with
  | nil => simp [run_nil]
  | cons a l ih =>
    rw [List.map_cons, run_cons, CH_emb wV orc hw ctrl hc, ih]
    by_cases h : g ctrl = 0
    · simp [h]
    · simp [h]

end CH

end QubitTracking.Dev.Q713F
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

open QubitTracking QubitTracking.Supplement
open QubitTracking.Dev.Q713BCore (run run_nil run_cons run_append foldl_mul_mulVec)

/-! ### The anchor encoding -/

section Anchor

variable {n : ℕ} (U : GL (Fin (3 * n)) (ZMod 2)) (u' v' : Bits (Fin n))

noncomputable def cvec (x : Bits (Fin n)) : Bits (Fin (3 * n)) :=
  (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
    + anchorV n n n U v'

noncomputable def amp : ℂ := ((Real.sqrt 2 : ℂ) ^ n)⁻¹

open Classical in
lemma encMat_eq (b : Bits (Fin (3 * n))) (x : Bits (Fin n)) :
    encMat n U u' v' b x =
      if b - cvec U v' x ∈ anchorS n U then
        amp (n := n) * sgn ((b - cvec U v' x) ⬝ᵥ anchorU n n n U u') else 0 := by
  have e : b - (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
      - anchorV n n n U v' = b - cvec U v' x := by
    unfold cvec; abel
  unfold encMat amp
  dsimp only
  rw [e]

lemma encMat_anchor (b : Bits (Fin (3 * n))) (x : Bits (Fin n)) :
    encMat n U u' v' b x = (Real.sqrt 2 : ℂ) ^ n * anchorVec n n n U u' v' (x, b) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  have e : (Real.sqrt 2 : ℂ) ^ n * ((Real.sqrt 2 : ℂ) ^ (n + n))⁻¹ = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h2), one_mul]
  unfold encMat anchorVec
  dsimp only
  split_ifs
  · rw [← mul_assoc, e]
  · rw [mul_zero]

lemma blk_mid_val (x : Bits (Fin n)) (i : Fin n) (h : n + (i : ℕ) < 3 * n) :
    blk (nh := n) (ns := n) (d := 3 * n) 0 x 0 ⟨n + i, h⟩ = x i := by
  unfold blk
  have hi := i.2
  rw [dif_neg (by simp), dif_pos (by simp)]
  congr 1
  ext
  simp

lemma blk_low_val (y : Bits (Fin n)) (i : Fin n) (h : (i : ℕ) < 3 * n) :
    blk (ne := n) (ns := n) (d := 3 * n) y 0 0 ⟨i, h⟩ = y i := by
  unfold blk
  rw [dif_pos i.2]

lemma blk_low_inj : Function.Injective
    (fun y : Bits (Fin n) => (blk (ne := n) (ns := n) y 0 0 : Bits (Fin (3 * n)))) := by
  intro y z h
  funext i
  have hi : (i : ℕ) < 3 * n := by have := i.2; omega
  have := congrFun h ⟨i, hi⟩
  simpa only [blk_low_val] using this

/-- The coset index is determined by the vessel value. -/
lemma enc_support (b : Bits (Fin (3 * n))) (x x' : Bits (Fin n))
    (h : b - cvec U v' x ∈ anchorS n U) (h' : b - cvec U v' x' ∈ anchorS n U) : x = x' := by
  have key : ∀ y : Bits (Fin n), b - cvec U v' y ∈ anchorS n U → ∀ i : Fin n,
      y i = ((↑U⁻¹ : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ (b - anchorV n n n U v'))
        ⟨n + i, by have := i.2; omega⟩ := by
    intro y hy i
    have h0 := inv_mulVec_colSpan U n _ hy ⟨n + i, by have := i.2; omega⟩ (by simp)
    have e : b - cvec U v' y = (b - anchorV n n n U v') -
        (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 y 0 := by
      unfold cvec; abel
    rw [e, Matrix.mulVec_sub, inv_mulVec_mulVec, Pi.sub_apply, blk_mid_val, sub_eq_zero] at h0
    exact h0.symm
  funext i
  rw [key x h i, key x' h' i]

open Classical in
lemma card_anchorS :
    (Finset.univ.filter (fun s : Bits (Fin (3 * n)) => s ∈ anchorS n U)).card = 2 ^ n := by
  have e : Finset.univ.filter (fun s : Bits (Fin (3 * n)) => s ∈ anchorS n U) =
      Finset.univ.image (fun y : Bits (Fin n) =>
        (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (ne := n) (ns := n) y 0 0) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs
      refine ⟨fun i => ((↑U⁻¹ : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ s)
        ⟨i, by have := i.2; omega⟩, ?_⟩
      have hb : blk (ne := n) (ns := n) (d := 3 * n)
          (fun i : Fin n => ((↑U⁻¹ : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ s)
            ⟨i, by have := i.2; omega⟩) 0 0 =
          (↑U⁻¹ : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ s := by
        funext j
        by_cases hj : (j : ℕ) < n
        · unfold blk
          rw [dif_pos hj]
        · rw [inv_mulVec_colSpan U n s hs j (not_lt.1 hj)]
          unfold blk
          rw [dif_neg hj]
          split_ifs <;> rfl
      rw [hb, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    · rintro ⟨y, rfl⟩
      refine mulVec_mem_colSpan U n _ (fun j hj => ?_)
      unfold blk
      rw [dif_neg (by omega)]
      split_ifs <;> rfl
  rw [e, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · intro y z h
    refine blk_low_inj (n := n) ?_
    have := congrArg (fun w => (↑U⁻¹ : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ w) h
    simpa only [inv_mulVec_mulVec] using this

lemma star_amp_mul : star (amp (n := n)) * amp (n := n) = ((2 : ℂ) ^ n)⁻¹ := by
  unfold amp
  have h : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [star_inv₀, star_pow, h, ← mul_inv, ← mul_pow, h2]

lemma enc_isometry : (encMat n U u' v')ᴴ * encMat n U u' v' = 1 := by
  classical
  ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  split_ifs with hx
  · subst hx
    have e : ∀ b, star (encMat n U u' v' b x) * encMat n U u' v' b x =
        if b - cvec U v' x ∈ anchorS n U then ((2 : ℂ) ^ n)⁻¹ else 0 := by
      intro b
      rw [encMat_eq]
      split_ifs
      · have hs : ∀ z : ZMod 2, star (sgn z) * sgn z = 1 := by
          intro z
          unfold sgn
          rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
        rw [star_mul', mul_mul_mul_comm, hs, mul_one, star_amp_mul]
      · simp
    simp_rw [e]
    have e2 := Equiv.sum_comp (Equiv.subRight (cvec U v' x))
      (fun s => if s ∈ anchorS n U then ((2 : ℂ) ^ n)⁻¹ else 0)
    simp only [Equiv.subRight_apply] at e2
    rw [e2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_anchorS,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [encMat_eq, encMat_eq]
    split_ifs with h1 h2
    · exact absurd (enc_support U v' b x x' h1 h2) hx
    all_goals simp

end Anchor

lemma normSq_dot {β : Type*} [Fintype β] (ψ : β → ℂ) :
    (QubitTracking.normSq ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp [QubitTracking.normSq, dotProduct, Complex.normSq_eq_conj_mul_self]

lemma normSq_isometry {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] (M : Matrix γ β ℂ)
    (h : Mᴴ * M = 1) (ψ : β → ℂ) : QubitTracking.normSq (M *ᵥ ψ) = QubitTracking.normSq ψ := by
  apply Complex.ofReal_injective
  rw [normSq_dot, normSq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma psiFam_normSq {n k : ℕ} (F : StateFam n k) (i : Fin k × Bits (Fin n)) :
    QubitTracking.normSq (psiFam F i) = 1 := by
  have h : ((F i.1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ))ᴴ *
      (F i.1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self (F i.1)
  have e : psiFam F i = (F i.1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) *ᵥ Pi.single i.2 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [e, normSq_isometry _ h]
  unfold QubitTracking.normSq
  rw [Finset.sum_eq_single i.2]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-! ### One round of the honest prover -/

section Round

variable {ι : Type} {d lam m : ℕ}
  (wV : Fin d → ι) (wL wR : Fin (lam + 1) → ι) (wrL wrR wA : Fin (m + 1) → ι)

abbrev QG (ι : Type) (d lam m : ℕ) : Type := Gate ι Unit (fun _ => 1 + lam + d) (fun _ => m + 1)

def inpW : Fin (1 + lam + d) → ι :=
  fun q => if h : (q : ℕ) < lam + 1 then wL ⟨q, h⟩ else wV ⟨(q : ℕ) - (lam + 1), by omega⟩

def inpVal (a : Fin (lam + 1) → ZMod 2) (v : Bits (Fin d)) : Bits (Fin (1 + lam + d)) :=
  fun q => if h : (q : ℕ) < lam + 1 then a ⟨q, h⟩ else v ⟨(q : ℕ) - (lam + 1), by omega⟩

noncomputable def xorG : List (QG ι d lam m) :=
  (List.finRange lam).map fun j => cnotG (wR j.succ) (wL j.succ)

noncomputable def chG (l : List (Fin d)) : List (QG ι d lam m) :=
  l.map fun k => Gate.two (wL 0) (wV k) CHu

def qG : QG ι d lam m := Gate.query () (inpW wV wL) wA

noncomputable def cpG (w : Fin (m + 1) → ι) : List (QG ι d lam m) :=
  (List.finRange (m + 1)).map fun k => cnotG (wA k) (w k)

noncomputable def roundG : List (QG ι d lam m) :=
  xorG wL wR ++ (chG wV wL (List.finRange d) ++ ([qG wV wL wA] ++ (cpG wA wrL ++ (cpG wA wrR ++
    ([qG wV wL wA] ++ chG wV wL (List.finRange d).reverse)))))

lemma roundG_length : (roundG wV wL wR wrL wrR wA).length = lam + 2 * d + 2 * m + 4 := by
  simp [roundG, xorG, chG, cpG]
  omega

lemma roundG_map {ι' : Type} (e : ι → ι') :
    (roundG wV wL wR wrL wrR wA).map (Gate.map e) =
      roundG (e ∘ wV) (e ∘ wL) (e ∘ wR) (e ∘ wrL) (e ∘ wrR) (e ∘ wA) := by
  have h1 : Gate.map e (qG wV wL wA : QG ι d lam m) =
      (qG (e ∘ wV) (e ∘ wL) (e ∘ wA) : QG ι' d lam m) := by
    show (Gate.query () (e ∘ inpW wV wL) (e ∘ wA) : QG ι' d lam m) =
      Gate.query () (inpW (e ∘ wV) (e ∘ wL)) (e ∘ wA)
    have : e ∘ inpW wV wL = (inpW (e ∘ wV) (e ∘ wL) : Fin (1 + lam + d) → ι') := by
      funext q
      unfold inpW
      simp only [Function.comp_apply]
      split_ifs <;> rfl
    rw [this]
  simp only [roundG, List.map_append, List.map_cons, List.map_nil, h1]
  simp [xorG, chG, cpG, Function.comp_def, Gate.map, cnotG]

/-- All wires of a round. -/
def allW : Fin d ⊕ Fin (lam + 1) ⊕ Fin (lam + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1) → ι :=
  Sum.elim wV <| Sum.elim wL <| Sum.elim wR <| Sum.elim wrL <| Sum.elim wrR wA

variable (hW : Function.Injective (allW wV wL wR wrL wrR wA))

include hW

lemma V_inj : Function.Injective wV := fun a b h =>
  Sum.inl_injective (hW (a₁ := Sum.inl a) (a₂ := Sum.inl b) h)

lemma L_inj : Function.Injective wL := fun a b h =>
  Sum.inl_injective (Sum.inr_injective (hW (a₁ := Sum.inr (Sum.inl a)) (a₂ := Sum.inr (Sum.inl b)) h))

lemma rL_inj : Function.Injective wrL := fun a b h =>
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
    (hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
      (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))) h))))

lemma rR_inj : Function.Injective wrR := fun a b h =>
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
    (hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
      (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))) h)))))

lemma A_inj : Function.Injective wA := fun a b h =>
  Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
    (hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))))
      (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))) h)))))

lemma ne_VL (i : Fin d) (j : Fin (lam + 1)) : wV i ≠ wL j := fun h => by
  have := hW (a₁ := Sum.inl i) (a₂ := Sum.inr (Sum.inl j)) h; simp at this
lemma ne_VR (i : Fin d) (j : Fin (lam + 1)) : wV i ≠ wR j := fun h => by
  have := hW (a₁ := Sum.inl i) (a₂ := Sum.inr (Sum.inr (Sum.inl j))) h; simp at this
lemma ne_VrL (i : Fin d) (j : Fin (m + 1)) : wV i ≠ wrL j := fun h => by
  have := hW (a₁ := Sum.inl i) (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) h; simp at this
lemma ne_VrR (i : Fin d) (j : Fin (m + 1)) : wV i ≠ wrR j := fun h => by
  have := hW (a₁ := Sum.inl i) (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) h
  simp at this
lemma ne_VA (i : Fin d) (j : Fin (m + 1)) : wV i ≠ wA j := fun h => by
  have := hW (a₁ := Sum.inl i) (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) h
  simp at this
lemma ne_LR (i j : Fin (lam + 1)) : wL i ≠ wR j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inl i)) (a₂ := Sum.inr (Sum.inr (Sum.inl j))) h; simp at this
lemma ne_LrL (i : Fin (lam + 1)) (j : Fin (m + 1)) : wL i ≠ wrL j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inl i)) (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) h
  simp at this
lemma ne_LrR (i : Fin (lam + 1)) (j : Fin (m + 1)) : wL i ≠ wrR j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inl i)) (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) h
  simp at this
lemma ne_LA (i : Fin (lam + 1)) (j : Fin (m + 1)) : wL i ≠ wA j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inl i))
    (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) h
  simp at this
lemma ne_ArL (i j : Fin (m + 1)) : wA i ≠ wrL j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) h
  simp at this
lemma ne_ArR (i j : Fin (m + 1)) : wA i ≠ wrR j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) h
  simp at this
lemma ne_rLrR (i j : Fin (m + 1)) : wrL i ≠ wrR j := fun h => by
  have := hW (a₁ := Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    (a₂ := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) h
  simp at this

lemma qinj : Function.Injective (Sum.elim (inpW wV wL : Fin (1 + lam + d) → ι) wA) := by
  have hin : Function.Injective (inpW wV wL : Fin (1 + lam + d) → ι) := by
    intro a b h
    unfold inpW at h
    split_ifs at h with ha hb hb
    · have := congrArg Fin.val (L_inj _ _ _ _ _ _ hW h)
      exact Fin.ext this
    · exact absurd h.symm (ne_VL _ _ _ _ _ _ hW _ _)
    · exact absurd h (ne_VL _ _ _ _ _ _ hW _ _)
    · have := congrArg Fin.val (V_inj _ _ _ _ _ _ hW h)
      simp only at this
      exact Fin.ext (by omega)
  refine hin.sumElim (A_inj _ _ _ _ _ _ hW) (fun a b h => ?_)
  unfold inpW at h
  split_ifs at h
  · exact ne_LA _ _ _ _ _ _ hW _ _ h
  · exact ne_VA _ _ _ _ _ _ hW _ _ h

lemma round_wf : ∀ G ∈ roundG wV wL wR wrL wrR wA, G.WellFormed ∧
    ∀ c, G.Touches c → ∃ s, allW wV wL wR wrL wrR wA s = c := by
  have two : ∀ (a b : ι) (U : Matrix.unitaryGroup (Bits (Fin 2)) ℂ), a ≠ b →
      (∃ s, allW wV wL wR wrL wrR wA s = a) → (∃ s, allW wV wL wR wrL wrR wA s = b) →
      (Gate.two a b U : QG ι d lam m).WellFormed ∧
        ∀ c, (Gate.two a b U : QG ι d lam m).Touches c → ∃ s, allW wV wL wR wrL wrR wA s = c := by
    intro a b U hab ha hb
    refine ⟨hab, fun c hc => ?_⟩
    rcases hc with rfl | rfl
    exacts [ha, hb]
  have sV : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wV k := fun k => ⟨Sum.inl k, rfl⟩
  have sL : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wL k := fun k => ⟨Sum.inr (Sum.inl k), rfl⟩
  have sR : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wR k :=
    fun k => ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩
  have srL : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wrL k :=
    fun k => ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))), rfl⟩
  have srR : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wrR k :=
    fun k => ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))), rfl⟩
  have sA : ∀ k, ∃ s, allW wV wL wR wrL wrR wA s = wA k :=
    fun k => ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))), rfl⟩
  have hch : ∀ (l : List (Fin d)), ∀ G ∈ (chG wV wL l : List (QG ι d lam m)), G.WellFormed ∧
      ∀ c, G.Touches c → ∃ s, allW wV wL wR wrL wrR wA s = c := by
    intro l G hG
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hG
    exact two _ _ _ (ne_VL _ _ _ _ _ _ hW _ _).symm (sL _) (sV _)
  have hq : (qG wV wL wA : QG ι d lam m).WellFormed ∧
      ∀ c, (qG wV wL wA : QG ι d lam m).Touches c → ∃ s, allW wV wL wR wrL wrR wA s = c := by
    refine ⟨qinj _ _ _ _ _ _ hW, fun c hc => ?_⟩
    rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · unfold inpW
      split_ifs
      exacts [sL _, sV _]
    · exact sA _
  intro G hG
  simp only [roundG, List.mem_append, List.mem_singleton] at hG
  rcases hG with h | h | h | h | h | h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact two _ _ _ (ne_LR _ _ _ _ _ _ hW _ _).symm (sR _) (sL _)
  · exact hch _ G h
  · exact h ▸ hq
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact two _ _ _ (ne_ArL _ _ _ _ _ _ hW _ _) (sA _) (srL _)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact two _ _ _ (ne_ArR _ _ _ _ _ _ hW _ _) (sA _) (srR _)
  · exact h ▸ hq
  · exact hch _ G h

variable [Fintype ι] [DecidableEq ι]
  (orc : OracleAssign Unit (fun _ => 1 + lam + d) (fun _ => m + 1))

lemma round_run (φ φ' : Bits (Fin d) → ℂ) (g : Bits ι) (y : Bits (Fin (m + 1)))
    (hφ' : φ' = if g (wL 0) = 0 then φ else hadamard (Fin d) *ᵥ φ)
    (hA : ∀ k, g (wA k) = 0)
    (hy : ∀ v, φ' v ≠ 0 → orc () (inpVal (Fin.cons (α := fun _ => ZMod 2) (g (wL 0))
      (fun j => g (wL j.succ) + g (wR j.succ))) v) = y) :
    run (fun G : QG ι d lam m => G.mat orc) (roundG wV wL wR wrL wrR wA) (emb wV φ g) =
      emb wV φ (fun i => g i + Function.extend (fun j : Fin lam => wL j.succ)
        (fun j => g (wR j.succ)) 0 i + Function.extend wrL y 0 i + Function.extend wrR y 0 i) := by
  have hV := V_inj _ _ _ _ _ _ hW
  have hsucc : Function.Injective (fun j : Fin lam => wL j.succ) :=
    fun a b h => Fin.succ_injective _ (L_inj _ _ _ _ _ _ hW h)
  set g1 : Bits ι := fun i => g i + Function.extend (fun j : Fin lam => wL j.succ)
    (fun j => g (wR j.succ)) 0 i with hg1
  have off : ∀ {J : Type} (t : J → ι) (z : J → ZMod 2) (f : Bits ι) (i : ι), (∀ j, t j ≠ i) →
      f i + Function.extend t z 0 i = f i := by
    intro J t z f i hi
    rw [Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hi j e), Pi.zero_apply, add_zero]
  have g1L0 : g1 (wL 0) = g (wL 0) :=
    off _ _ g _ (fun j e => Fin.succ_ne_zero j (L_inj _ _ _ _ _ _ hW e))
  have g1A : ∀ k, g1 (wA k) = 0 := fun k => by
    rw [← hA k]
    exact off _ _ g _ (fun j => ne_LA _ _ _ _ _ _ hW _ _)
  -- step 1: XOR the shares
  have s1 : run (fun G : QG ι d lam m => G.mat orc) (xorG wL wR) (emb wV φ g) = emb wV φ g1 :=
    cnots_emb (κ := Unit) (inLen := fun _ => 1 + lam + d) (outLen := fun _ => m + 1) wV orc
      (fun j : Fin lam => wR j.succ) (fun j : Fin lam => wL j.succ)
      (fun i j h => ne_LR _ _ _ _ _ _ hW _ _ h.symm) hsucc
      (fun i j => ne_VL _ _ _ _ _ _ hW _ _) (fun i j => ne_VR _ _ _ _ _ _ hW _ _)
      (List.finRange lam) (List.nodup_finRange _) List.mem_finRange φ g
  -- step 2: controlled Hadamards
  have s2 : run (fun G : QG ι d lam m => G.mat orc) (chG wV wL (List.finRange d)) (emb wV φ g1) =
      emb wV φ' g1 := by
    unfold chG
    rw [CHs_emb wV orc hV (wL 0) (fun j => ne_VL _ _ _ _ _ _ hW _ _), g1L0, foldl_H1_all, hφ']
  -- the query, on any assignment with the same query bits
  have sq : ∀ h : Bits ι, (∀ j, h (wL j) = g1 (wL j)) →
      (qG wV wL wA : QG ι d lam m).mat orc *ᵥ emb wV φ' h =
        emb wV φ' (fun i => h i + Function.extend wA y 0 i) := by
    intro h hh
    refine query_emb (κ := Unit) (inLen := fun _ => 1 + lam + d) (outLen := fun _ => m + 1) wV orc
      () (inpW wV wL) wA (qinj _ _ _ _ _ _ hW) (fun i j => ne_VA _ _ _ _ _ _ hW _ _) y φ' h
      (fun f hf hoff => ?_)
    have e : f ∘ inpW wV wL = inpVal (Fin.cons (α := fun _ => ZMod 2) (g (wL 0))
        (fun j => g (wL j.succ) + g (wR j.succ))) (f ∘ wV) := by
      funext q
      unfold inpW inpVal
      simp only [Function.comp_apply]
      split_ifs with hq
      · have hfL : ∀ j, f (wL j) = g1 (wL j) := fun j => by
          rw [← hh j]
          exact hoff _ (fun k => (ne_LA _ _ _ _ _ _ hW _ _).symm)
            (fun k => ne_VL _ _ _ _ _ _ hW _ _)
        rw [hfL]
        generalize (⟨q, hq⟩ : Fin (lam + 1)) = j
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, g1L0]
        | succ j =>
          rw [Fin.cons_succ]
          show g (wL j.succ) + Function.extend (fun j : Fin lam => wL j.succ)
            (fun j => g (wR j.succ)) 0 (wL j.succ) = _
          rw [hsucc.extend_apply (fun j => g (wR j.succ)) 0 j]
      · rfl
    rw [e]
    exact hy _ hf
  set g2 : Bits ι := fun i => g1 i + Function.extend wA y 0 i with hg2
  have g2A : (g2 ∘ wA) = y := by
    funext k
    show g1 (wA k) + Function.extend wA y 0 (wA k) = y k
    rw [(A_inj _ _ _ _ _ _ hW).extend_apply, g1A, zero_add]
  have cp : ∀ (w : Fin (m + 1) → ι), Function.Injective w → (∀ i j, wA i ≠ w j) →
      (∀ i j, wV i ≠ w j) → ∀ h : Bits ι, h ∘ wA = y →
      run (fun G : QG ι d lam m => G.mat orc) (cpG wA w) (emb wV φ' h) =
        emb wV φ' (fun i => h i + Function.extend w y 0 i) := by
    intro w hw hAw hVw h hh
    have := cnots_emb (κ := Unit) (inLen := fun _ => 1 + lam + d) (outLen := fun _ => m + 1) wV orc
      wA w hAw hw hVw (fun i j => ne_VA _ _ _ _ _ _ hW _ _)
      (List.finRange (m + 1)) (List.nodup_finRange _) List.mem_finRange φ' h
    rw [hh] at this
    exact this
  set g3 : Bits ι := fun i => g2 i + Function.extend wrL y 0 i with hg3
  set g4 : Bits ι := fun i => g3 i + Function.extend wrR y 0 i with hg4
  have g3A : g3 ∘ wA = y := by
    rw [← g2A]
    funext k
    exact off _ _ g2 _ (fun j => (ne_ArL _ _ _ _ _ _ hW _ _).symm)
  have s4 := cp wrL (rL_inj _ _ _ _ _ _ hW) (ne_ArL _ _ _ _ _ _ hW) (ne_VrL _ _ _ _ _ _ hW) g2 g2A
  have s5 := cp wrR (rR_inj _ _ _ _ _ _ hW) (ne_ArR _ _ _ _ _ _ hW) (ne_VrR _ _ _ _ _ _ hW) g3 g3A
  have g4L : ∀ j, g4 (wL j) = g1 (wL j) := fun j => by
    have a : g4 (wL j) = g3 (wL j) := off _ _ g3 _ (fun k => (ne_LrR _ _ _ _ _ _ hW _ _).symm)
    have b : g3 (wL j) = g2 (wL j) := off _ _ g2 _ (fun k => (ne_LrL _ _ _ _ _ _ hW _ _).symm)
    have c : g2 (wL j) = g1 (wL j) := off _ _ g1 _ (fun k => (ne_LA _ _ _ _ _ _ hW _ _).symm)
    rw [a, b, c]
  set g5 : Bits ι := fun i => g4 i + Function.extend wA y 0 i with hg5
  have g5L0 : g5 (wL 0) = g (wL 0) := by
    have a : g5 (wL 0) = g4 (wL 0) := off _ _ g4 _ (fun k => (ne_LA _ _ _ _ _ _ hW _ _).symm)
    rw [a, g4L, g1L0]
  have s7 : run (fun G : QG ι d lam m => G.mat orc) (chG wV wL (List.finRange d).reverse)
      (emb wV φ' g5) = emb wV φ g5 := by
    unfold chG
    rw [CHs_emb wV orc hV (wL 0) (fun j => ne_VL _ _ _ _ _ _ hW _ _), g5L0]
    congr 1
    rw [hφ']
    by_cases h : g (wL 0) = 0
    · simp [h]
    · rw [if_neg h, if_neg h, ← foldl_H1_all, foldl_H1_reverse]
  unfold roundG
  rw [run_append, s1, run_append, s2, run_append, run_cons, run_nil, sq g1 (fun _ => rfl),
    ← hg2, run_append, s4, ← hg3, run_append, s5, ← hg4, run_append, run_cons, run_nil,
    sq g4 g4L, ← hg5, s7]
  congr 1
  funext i
  show g i + Function.extend (fun j : Fin lam => wL j.succ) (fun j => g (wR j.succ)) 0 i
      + Function.extend wA y 0 i + Function.extend wrL y 0 i + Function.extend wrR y 0 i
      + Function.extend wA y 0 i = _
  have h2 : ∀ a b c e : ZMod 2, a + b + c + e + b = a + c + e := by decide
  exact h2 _ _ _ _

end Round

end QubitTracking.Dev.Q713F
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

open QubitTracking QubitTracking.Supplement
open QubitTracking.Dev.Q713BCore (run run_nil run_cons run_append foldl_mul_mulVec)

/-! ### Polynomial bounds -/

open PPADSIS.SubexpSIS in
lemma pb_const (c : ℕ) : PolyBounded (fun _ => c) := by
  refine ⟨c, fun l => ?_⟩
  exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) c)

open PPADSIS.SubexpSIS in
lemma pb_id : PolyBounded (fun l => l) :=
  ⟨1, fun l => by rw [pow_one]; show l ≤ l + 2; omega⟩

open PPADSIS.SubexpSIS in
lemma pb_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun l => by rw [pow_add]; exact Nat.mul_le_mul (ha l) (hb l)⟩

open PPADSIS.SubexpSIS in
lemma pb_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun l => ?_⟩
  have h1 : f l ≤ (l + 2) ^ (a + b) :=
    le_trans (ha l) (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : g l ≤ (l + 2) ^ (a + b) :=
    le_trans (hb l) (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : 2 * (l + 2) ^ (a + b) ≤ (l + 2) * (l + 2) ^ (a + b) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ']
  show f l + g l ≤ _
  omega

/-! ### The honest prover -/

abbrev HCell (n m lam N : ℕ) : Type :=
  Fin (3 * n) ⊕ (Fin (N + 1) × Fin (lam + 1)) ⊕ (Fin (N + 1) × Fin (lam + 1)) ⊕
    (Fin (N + 1) × Fin (m + 1)) ⊕ (Fin (N + 1) × Fin (m + 1)) ⊕ Fin (m + 1)

section Cells

variable (n m lam N : ℕ)

def cV (k : Fin (3 * n)) : HCell n m lam N := Sum.inl k
def cL (i : Fin (N + 1)) (j : Fin (lam + 1)) : HCell n m lam N := Sum.inr (Sum.inl (i, j))
def cR (i : Fin (N + 1)) (j : Fin (lam + 1)) : HCell n m lam N :=
  Sum.inr (Sum.inr (Sum.inl (i, j)))
def crL (i : Fin (N + 1)) (j : Fin (m + 1)) : HCell n m lam N :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))
def crR (i : Fin (N + 1)) (j : Fin (m + 1)) : HCell n m lam N :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
def cA (j : Fin (m + 1)) : HCell n m lam N :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))

lemma cells_inj (i : Fin (N + 1)) :
    Function.Injective (allW (cV n m lam N) (cL n m lam N i) (cR n m lam N i) (crL n m lam N i)
      (crR n m lam N i) (cA n m lam N)) := by
  intro a b h
  rcases a with a | a | a | a | a | a <;> rcases b with b | b | b | b | b | b <;>
    simp [allW, cV, cL, cR, crL, crR, cA] at h <;> simp [h]

noncomputable def hround (i : Fin (N + 1)) : List (QG (HCell n m lam N) (3 * n) lam m) :=
  roundG (cV n m lam N) (cL n m lam N i) (cR n m lam N i) (crL n m lam N i) (crR n m lam N i)
    (cA n m lam N)

variable (L t Δ : ℝ)

noncomputable def tim (i : Fin (N + 1)) : ℝ := t + (i : ℝ) * (Δ / ((N : ℝ) + 2))

noncomputable def htraj : HCell n m lam N → ℝ → ℝ :=
  Sum.elim (fun _ _ => L) <|
  Sum.elim (fun p s => lightL (tim N t Δ p.1 - (L + 1)) s) <|
  Sum.elim (fun p s => lightR (tim N t Δ p.1 - (1 - L)) s) <|
  Sum.elim (fun p s => max (-1) (min L (L - (s - tim N t Δ p.1)))) <|
  Sum.elim (fun p s => min 1 (max L (L + (s - tim N t Δ p.1)))) (fun _ _ => L)

noncomputable def hgates :
    List (LocatedGate (HCell n m lam N) Unit (fun _ => 1 + lam + 3 * n) (fun _ => m + 1)) :=
  (List.finRange (N + 1)).flatMap fun i =>
    (hround n m lam N i).map fun G => ⟨L, tim N t Δ i, G⟩

noncomputable def hprover (γ : ℕ) : Prover98 n m lam (sched92 L t Δ γ) where
  Cell := HCell n m lam γ
  cellFintype := inferInstanceAs (Fintype (HCell n m lam γ))
  cellDecEq := inferInstanceAs (DecidableEq (HCell n m lam γ))
  traj := htraj n m lam γ L t Δ
  input := cV n m lam γ
  chalL := cL n m lam γ
  chalR := cR n m lam γ
  respL := crL n m lam γ
  respR := crR n m lam γ
  gates := hgates n m lam γ L t Δ

end Cells

lemma lip_aff (c s0 : ℝ) : LipschitzWith 1 (fun s : ℝ => c + (s - s0)) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact le_of_eq (by congr 1; ring)

lemma lip_aff' (c s0 : ℝ) : LipschitzWith 1 (fun s : ℝ => c - (s - s0)) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm x y]
  exact le_of_eq (by congr 1; ring)

lemma desig_inj' (n m lam γ : ℕ) : Function.Injective
    (Sum.elim (cV n m lam γ)
      (Sum.elim (fun p : Fin (γ + 1) × Fin (lam + 1) => cL n m lam γ p.1 p.2)
      (Sum.elim (fun p : Fin (γ + 1) × Fin (lam + 1) => cR n m lam γ p.1 p.2)
      (Sum.elim (fun p : Fin (γ + 1) × Fin (m + 1) => crL n m lam γ p.1 p.2)
        (fun p : Fin (γ + 1) × Fin (m + 1) => crR n m lam γ p.1 p.2))))) := by
  intro a b h
  rcases a with a | a | a | a | a <;> rcases b with b | b | b | b | b <;>
    simp [cV, cL, cR, crL, crR] at h <;> simp [Prod.ext_iff, h]

lemma hvalid (n m lam γ : ℕ) (L t Δ : ℝ) (hL : L ∈ Set.Icc (-1 : ℝ) 1) (hΔ : 0 < Δ) :
    (hprover n m lam L t Δ γ).Valid := by
  obtain ⟨hL1, hL2⟩ := hL
  have hmem : ∀ x : ℝ, max (-1) (min 1 x) ∈ Set.Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have tim_mono : ∀ i j : Fin (γ + 1), i ≤ j → tim γ t Δ i ≤ tim γ t Δ j := by
    intro i j h
    unfold tim
    have hij : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    have : 0 ≤ Δ / ((γ : ℝ) + 2) := by positivity
    nlinarith
  have gmem : ∀ g ∈ hgates n m lam γ L t Δ, ∃ i : Fin (γ + 1), ∃ G ∈ hround n m lam γ i,
      g = ⟨L, tim γ t Δ i, G⟩ := by
    intro g hg
    obtain ⟨i, _, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hg
    exact ⟨i, G, hG, rfl⟩
  have wf : ∀ (i : Fin (γ + 1)), ∀ G ∈ hround n m lam γ i, G.WellFormed ∧
      ∀ c, G.Touches c → ∃ s, allW (cV n m lam γ) (cL n m lam γ i) (cR n m lam γ i)
        (crL n m lam γ i) (crR n m lam γ i) (cA n m lam γ) s = c :=
    fun i => round_wf _ _ _ _ _ _ (cells_inj n m lam γ i)
  refine
    { traj_mem := ?_, traj_lip := ?_, desig_inj := ?_, chalL_traj := fun _ _ _ => rfl
      chalR_traj := fun _ _ _ => rfl, respL_at := ?_, respR_at := ?_, sorted := ?_
      wellFormed := ?_, colocated := ?_, chalL_after := ?_, chalR_after := ?_
      respL_before := ?_, respR_before := ?_ }
  · intro c s
    change HCell n m lam γ at c
    show htraj n m lam γ L t Δ c s ∈ _
    rcases c with c | c | c | c | c | c
    · exact ⟨hL1, hL2⟩
    · exact hmem _
    · exact hmem _
    · exact ⟨le_max_left _ _, max_le (by norm_num) (le_trans (min_le_left _ _) hL2)⟩
    · exact ⟨le_min (by norm_num) (le_trans hL1 (le_max_left _ _)), min_le_left _ _⟩
    · exact ⟨hL1, hL2⟩
  · intro c
    change HCell n m lam γ at c
    show LipschitzWith 1 (htraj n m lam γ L t Δ c)
    have hc : LipschitzWith 1 (fun _ : ℝ => L) := (LipschitzWith.const L).weaken zero_le_one
    rcases c with c | c | c | c | c | c
    · exact hc
    · exact ((lip_aff (-1) _).const_min 1).const_max (-1)
    · exact ((lip_aff' 1 _).const_min 1).const_max (-1)
    · exact ((lip_aff' L _).const_min L).const_max (-1)
    · exact ((lip_aff L _).const_max L).const_min 1
    · exact hc
  · exact desig_inj' n m lam γ
  · intro i j
    show max (-1) (min L (L - (t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (L + 1) - tim γ t Δ i))) = -1
    have e : L - (t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (L + 1) - tim γ t Δ i) = -1 := by
      unfold tim; ring
    rw [e, min_eq_right hL1, max_self]
  · intro i j
    show min 1 (max L (L + (t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (1 - L) - tim γ t Δ i))) = 1
    have e : L + (t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (1 - L) - tim γ t Δ i) = 1 := by
      unfold tim; ring
    rw [e, max_eq_right hL2, min_self]
  · show (hgates n m lam γ L t Δ).Pairwise _
    unfold hgates
    refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · refine List.pairwise_map.2 ?_
      exact List.pairwise_of_forall (fun _ _ => le_refl _)
    · refine (List.pairwise_lt_finRange (γ + 1)).imp (fun {i j} h x hx y hy => ?_)
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact tim_mono i j h.le
  · intro g hg
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    exact (wf i G hG).1
  · intro g hg c hc
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    obtain ⟨s, rfl⟩ := (wf i G hG).2 c hc
    show htraj n m lam γ L t Δ _ (tim γ t Δ i) = L
    rcases s with s | s | s | s | s | s
    · rfl
    · show max (-1) (min 1 (-1 + (tim γ t Δ i - (tim γ t Δ i - (L + 1))))) = L
      have e : -1 + (tim γ t Δ i - (tim γ t Δ i - (L + 1))) = L := by ring
      rw [e, min_eq_right hL2, max_eq_right hL1]
    · show max (-1) (min 1 (1 - (tim γ t Δ i - (tim γ t Δ i - (1 - L))))) = L
      have e : 1 - (tim γ t Δ i - (tim γ t Δ i - (1 - L))) = L := by ring
      rw [e, min_eq_right hL2, max_eq_right hL1]
    · show max (-1) (min L (L - (tim γ t Δ i - tim γ t Δ i))) = L
      rw [sub_self, sub_zero, min_self, max_eq_right hL1]
    · show min 1 (max L (L + (tim γ t Δ i - tim γ t Δ i))) = L
      rw [sub_self, add_zero, max_self, min_eq_right hL2]
    · rfl
  · intro g hg i' j hc
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    obtain ⟨s, hs⟩ := (wf i G hG).2 _ hc
    change _ = cL n m lam γ i' j at hs
    have : i = i' := by
      rcases s with s | s | s | s | s | s <;> simp [allW, cV, cL, cR, crL, crR, cA] at hs
      exact (Prod.mk.inj hs).1
    subst this
    show t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) - (L + 1) ≤ tim γ t Δ i
    unfold tim
    linarith
  · intro g hg i' j hc
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    obtain ⟨s, hs⟩ := (wf i G hG).2 _ hc
    change _ = cR n m lam γ i' j at hs
    have : i = i' := by
      rcases s with s | s | s | s | s | s <;> simp [allW, cV, cL, cR, crL, crR, cA] at hs
      exact (Prod.mk.inj hs).1
    subst this
    show t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) - (1 - L) ≤ tim γ t Δ i
    unfold tim
    linarith
  · intro g hg i' j hc
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    obtain ⟨s, hs⟩ := (wf i G hG).2 _ hc
    change _ = crL n m lam γ i' j at hs
    have : i = i' := by
      rcases s with s | s | s | s | s | s <;> simp [allW, cV, cL, cR, crL, crR, cA] at hs
      exact (Prod.mk.inj hs).1
    subst this
    show tim γ t Δ i ≤ t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (L + 1)
    unfold tim
    linarith
  · intro g hg i' j hc
    obtain ⟨i, G, hG, rfl⟩ := gmem g hg
    obtain ⟨s, hs⟩ := (wf i G hG).2 _ hc
    change _ = crR n m lam γ i' j at hs
    have : i = i' := by
      rcases s with s | s | s | s | s | s <;> simp [allW, cV, cL, cR, crL, crR, cA] at hs
      exact (Prod.mk.inj hs).1
    subst this
    show tim γ t Δ i ≤ t + (i : ℝ) * (Δ / ((γ : ℝ) + 2)) + (1 - L)
    unfold tim
    linarith

lemma hgates_length (n m lam γ : ℕ) (L t Δ : ℝ) :
    (hgates n m lam γ L t Δ).length = (γ + 1) * (lam + 2 * (3 * n) + 2 * m + 4) := by
  unfold hgates hround
  rw [List.length_flatMap]
  simp only [List.length_map, roundG_length]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-! ### Running the honest prover -/

section Rounds

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d lam m N : ℕ}
  (wV : Fin d → ι) (wL wR : Fin N → Fin (lam + 1) → ι) (wrL wrR : Fin N → Fin (m + 1) → ι)
  (wA : Fin (m + 1) → ι)
  (hW : ∀ i, Function.Injective (allW wV (wL i) (wR i) (wrL i) (wrR i) wA))
  (hsep : ∀ i j : Fin N, i ≠ j →
    (∀ a b, wL i a ≠ wL j b) ∧ (∀ a b, wL i a ≠ wR j b) ∧ (∀ a b, wL i a ≠ wrL j b) ∧
    (∀ a b, wL i a ≠ wrR j b) ∧ (∀ a b, wrL i a ≠ wL j b) ∧ (∀ a b, wrL i a ≠ wR j b) ∧
    (∀ a b, wrL i a ≠ wrL j b) ∧ (∀ a b, wrL i a ≠ wrR j b) ∧ (∀ a b, wrR i a ≠ wL j b) ∧
    (∀ a b, wrR i a ≠ wR j b) ∧ (∀ a b, wrR i a ≠ wrL j b) ∧ (∀ a b, wrR i a ≠ wrR j b) ∧
    (∀ a b, wR i a ≠ wL j b) ∧ (∀ a b, wR i a ≠ wrL j b) ∧ (∀ a b, wR i a ≠ wrR j b))
  (orc : OracleAssign Unit (fun _ => 1 + lam + d) (fun _ => m + 1))
  (φ : Bits (Fin d) → ℂ) (y : Fin N → Bits (Fin (m + 1)))

include hW hsep

lemma rounds_run (l : List (Fin N)) (hl : l.Nodup) (g : Bits ι)
    (hA : ∀ k, g (wA k) = 0)
    (hrL : ∀ i ∈ l, ∀ k, g (wrL i k) = 0) (hrR : ∀ i ∈ l, ∀ k, g (wrR i k) = 0)
    (hy : ∀ i ∈ l, ∀ v, (if g (wL i 0) = 0 then φ else hadamard (Fin d) *ᵥ φ) v ≠ 0 →
      orc () (inpVal (Fin.cons (α := fun _ => ZMod 2) (g (wL i 0))
        (fun j => g (wL i j.succ) + g (wR i j.succ))) v) = y i) :
    ∃ G : Bits ι,
      run (fun G : QG ι d lam m => G.mat orc)
        (l.flatMap fun i => roundG wV (wL i) (wR i) (wrL i) (wrR i) wA) (emb wV φ g) =
          emb wV φ G ∧
      (∀ i ∈ l, ∀ k, G (wrL i k) = y i k ∧ G (wrR i k) = y i k) ∧
      (∀ c, (∀ i ∈ l, (∀ j, wL i j ≠ c) ∧ (∀ k, wrL i k ≠ c) ∧ (∀ k, wrR i k ≠ c)) → G c = g c) := by
  induction l generalizing g with
  | nil =>
    exact ⟨g, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have R := round_run wV (wL a) (wR a) (wrL a) (wrR a) wA (hW a) orc φ _ g (y a) rfl hA
      (hy a List.mem_cons_self)
    set g' : Bits ι := fun i => g i + Function.extend (fun j : Fin lam => wL a j.succ)
        (fun j => g (wR a j.succ)) 0 i + Function.extend (wrL a) (y a) 0 i
        + Function.extend (wrR a) (y a) 0 i with hg'
    have off : ∀ {J : Type} (t : J → ι) (z : J → ZMod 2) (i : ι), (∀ j, t j ≠ i) →
        Function.extend t z 0 i = 0 := by
      intro J t z i hi
      rw [Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hi j e), Pi.zero_apply]
    have keep : ∀ c, (∀ j, wL a j ≠ c) → (∀ k, wrL a k ≠ c) → (∀ k, wrR a k ≠ c) →
        g' c = g c := by
      intro c h1 h2 h3
      show g c + _ + _ + _ = g c
      rw [off (fun j : Fin lam => wL a j.succ) _ c (fun j => h1 j.succ), off _ _ c h2, off _ _ c h3,
        add_zero, add_zero, add_zero]
    have keepA : ∀ k, g' (wA k) = 0 := fun k => by
      rw [keep (wA k) (fun j => ne_LA _ _ _ _ _ _ (hW a) j k)
        (fun j => (ne_ArL _ _ _ _ _ _ (hW a) k j).symm)
        (fun j => (ne_ArR _ _ _ _ _ _ (hW a) k j).symm)]
      exact hA k
    have hne : ∀ i ∈ l, a ≠ i := fun i hi e => ha (e ▸ hi)
    have keepL : ∀ i ∈ l, ∀ j, g' (wL i j) = g (wL i j) := fun i hi j => by
      have S := hsep a i (hne i hi)
      exact keep _ (fun b => S.1 b j) (fun b => S.2.2.2.2.1 b j)
        (fun b => S.2.2.2.2.2.2.2.2.1 b j)
    have keepR : ∀ i ∈ l, ∀ j, g' (wR i j) = g (wR i j) := fun i hi j => by
      have S := hsep a i (hne i hi)
      exact keep _ (fun b => S.2.1 b j) (fun b => S.2.2.2.2.2.1 b j)
        (fun b => S.2.2.2.2.2.2.2.2.2.1 b j)
    have keeprL : ∀ i ∈ l, ∀ j, g' (wrL i j) = g (wrL i j) := fun i hi j => by
      have S := hsep a i (hne i hi)
      exact keep _ (fun b => S.2.2.1 b j) (fun b => S.2.2.2.2.2.2.1 b j)
        (fun b => S.2.2.2.2.2.2.2.2.2.2.1 b j)
    have keeprR : ∀ i ∈ l, ∀ j, g' (wrR i j) = g (wrR i j) := fun i hi j => by
      have S := hsep a i (hne i hi)
      exact keep _ (fun b => S.2.2.2.1 b j) (fun b => S.2.2.2.2.2.2.2.1 b j)
        (fun b => S.2.2.2.2.2.2.2.2.2.2.2.1 b j)
    obtain ⟨G, hG, hres, hkeep⟩ := ih hl' g' keepA
      (fun i hi k => by rw [keeprL i hi]; exact hrL i (List.mem_cons_of_mem _ hi) k)
      (fun i hi k => by rw [keeprR i hi]; exact hrR i (List.mem_cons_of_mem _ hi) k)
      (fun i hi v hv => by
        have e : (fun j : Fin lam => g' (wL i j.succ) + g' (wR i j.succ)) =
            fun j => g (wL i j.succ) + g (wR i j.succ) :=
          funext fun j => by rw [keepL i hi, keepR i hi]
        rw [keepL i hi] at hv ⊢
        rw [e]
        exact hy i (List.mem_cons_of_mem _ hi) v hv)
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, run_append, R, hG]
    · intro i hi k
      rcases List.mem_cons.1 hi with rfl | hi
      · have notl : ∀ c, (∀ j ∈ l, (∀ b, wL j b ≠ c) ∧ (∀ b, wrL j b ≠ c) ∧ (∀ b, wrR j b ≠ c)) →
            G c = g' c := hkeep
        constructor
        · rw [notl (wrL i k) (fun j hj => by
            have S := hsep j i (hne j hj).symm
            exact ⟨fun b => S.2.2.1 b k, fun b => S.2.2.2.2.2.2.1 b k,
              fun b => S.2.2.2.2.2.2.2.2.2.2.1 b k⟩)]
          show g (wrL i k) + Function.extend (fun j : Fin lam => wL i j.succ)
              (fun j => g (wR i j.succ)) 0 (wrL i k) + Function.extend (wrL i) (y i) 0 (wrL i k)
              + Function.extend (wrR i) (y i) 0 (wrL i k) = y i k
          rw [hrL i List.mem_cons_self, off _ _ _ (fun j => ne_LrL _ _ _ _ _ _ (hW i) _ _),
            (rL_inj _ _ _ _ _ _ (hW i)).extend_apply,
            off _ _ _ (fun j => (ne_rLrR _ _ _ _ _ _ (hW i) _ _).symm), zero_add, zero_add,
            add_zero]
        · rw [notl (wrR i k) (fun j hj => by
            have S := hsep j i (hne j hj).symm
            exact ⟨fun b => S.2.2.2.1 b k, fun b => S.2.2.2.2.2.2.2.1 b k,
              fun b => S.2.2.2.2.2.2.2.2.2.2.2.1 b k⟩)]
          show g (wrR i k) + Function.extend (fun j : Fin lam => wL i j.succ)
              (fun j => g (wR i j.succ)) 0 (wrR i k) + Function.extend (wrL i) (y i) 0 (wrR i k)
              + Function.extend (wrR i) (y i) 0 (wrR i k) = y i k
          rw [hrR i List.mem_cons_self, off _ _ _ (fun j => ne_LrR _ _ _ _ _ _ (hW i) _ _),
            off _ _ _ (fun j => ne_rLrR _ _ _ _ _ _ (hW i) _ _),
            (rR_inj _ _ _ _ _ _ (hW i)).extend_apply, zero_add, zero_add, zero_add]
      · exact hres i hi k
    · intro c hc
      rw [hkeep c (fun i hi => hc i (List.mem_cons_of_mem _ hi))]
      have := hc a List.mem_cons_self
      exact keep c this.1 this.2.1 this.2.2

end Rounds

/-! ### The honest run in one sample -/

section Sample

variable {n m lam γ k : ℕ} (L t Δ : ℝ) (F : StateFam n k) (ω : Omega98 n m lam γ k)

noncomputable abbrev Φv : Bits (Fin (3 * n)) → ℂ :=
  encMat n ω.1 ω.2.1 ω.2.2.1 *ᵥ psiFam F ω.2.2.2.1

abbrev Wn (n m lam γ : ℕ) : Type := Fin 0 ⊕ HCell n m lam γ

def g0val : HCell n m lam γ → ZMod 2 :=
  Sum.elim (fun _ => 0) <|
  Sum.elim (fun p => msgL98 ω p.1 p.2) <|
  Sum.elim (fun p => msgR98 ω p.1 p.2) (fun _ => 0)

def g0 : Bits (Wn n m lam γ) := Sum.elim (fun i => i.elim0) (g0val ω)

abbrev wVi (n m lam γ : ℕ) : Fin (3 * n) → Wn n m lam γ := Sum.inr ∘ cV n m lam γ

lemma wVi_inj : Function.Injective (wVi n m lam γ) := fun a b h =>
  Sum.inl_injective (Sum.inr_injective h)

lemma offeq_iff (f : Bits (Wn n m lam γ)) :
    OffEq (wVi n m lam γ) f (g0 ω) ↔
      ((∀ i j, f (Sum.inr (cL n m lam γ i j)) = msgL98 ω i j) ∧
        (∀ i j, f (Sum.inr (cR n m lam γ i j)) = msgR98 ω i j) ∧
        (∀ c : HCell n m lam γ, (∀ j, cV n m lam γ j ≠ c) → (∀ i j, cL n m lam γ i j ≠ c) →
          (∀ i j, cR n m lam γ i j ≠ c) → f (Sum.inr c) = 0)) := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_, fun c h1 h2 h3 => ?_⟩
    · exact h _ (fun a e => by cases e)
    · exact h _ (fun a e => by cases e)
    · rw [h (Sum.inr c) (fun a e => h1 a (Sum.inr_injective e))]
      rcases c with c | c | c | c | c | c
      · exact absurd rfl (h1 c)
      · exact absurd rfl (h2 c.1 c.2)
      · exact absurd rfl (h3 c.1 c.2)
      · rfl
      · rfl
      · rfl
  · rintro ⟨h1, h2, h3⟩ c hc
    rcases c with c | c
    · exact c.elim0
    rcases c with c | c | c | c | c | c
    · exact absurd rfl (hc c)
    · exact h1 c.1 c.2
    · exact h2 c.1 c.2
    all_goals
      exact h3 _ (fun a e => by cases e) (fun a b e => by cases e) (fun a b e => by cases e)

open Classical in
lemma init_eq : initState98 (hprover n m lam L t Δ γ) F ω =
    emb (wVi n m lam γ) (Φv F ω) (g0 ω) := by
  funext f
  change Bits (Wn n m lam γ) at f
  classical
  unfold initState98 emb
  rw [mul_ite, mul_one, mul_zero]
  exact if_congr (offeq_iff ω f).symm rfl rfl

lemma gates_map :
    (hgates n m lam γ L t Δ).map (fun lg => lg.gate.map (Sum.inr : HCell n m lam γ → Wn n m lam γ)) =
      (List.finRange (γ + 1)).flatMap fun i =>
        roundG (wVi n m lam γ) (Sum.inr ∘ cL n m lam γ i) (Sum.inr ∘ cR n m lam γ i)
          (Sum.inr ∘ crL n m lam γ i) (Sum.inr ∘ crR n m lam γ i) (Sum.inr ∘ cA n m lam γ) := by
  unfold hgates
  rw [List.map_flatMap]
  refine List.flatMap_congr (fun i _ => ?_)
  rw [List.map_map]
  exact roundG_map _ _ _ _ _ _ _

lemma final_run (ψ : Bits (Wn n m lam γ) → ℂ) :
    (hprover n m lam L t Δ γ).finalState (Fin 0) (fun _ _ => orc98 ω) ψ =
      run (fun G : QG (Wn n m lam γ) (3 * n) lam m => G.mat (orc98 ω))
        ((hgates n m lam γ L t Δ).map (fun lg => lg.gate.map Sum.inr)) ψ := by
  have e : ∀ (l : List (LocatedGate (HCell n m lam γ) Unit (fun _ => 1 + lam + 3 * n)
        (fun _ => m + 1))) (χ : Bits (Wn n m lam γ) → ℂ),
      run (fun g => (g.gate.map (Sum.inr : HCell n m lam γ → Wn n m lam γ)).mat (orc98 ω)) l χ =
        run (fun G : QG (Wn n m lam γ) (3 * n) lam m => G.mat (orc98 ω))
          (l.map (fun lg => lg.gate.map Sum.inr)) χ := by
    intro l
    induction l with
    | nil => intro χ; rfl
    | cons a l ih => intro χ; rw [List.map_cons, run_cons, run_cons, ih]
  unfold Prover.finalState
  refine (foldl_mul_mulVec _ _ _ _).trans ?_
  refine (congrArg (run _ _) ?_).trans (e _ _)
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  refine (Finset.sum_eq_single x (fun b _ hb => if_neg (fun h => hb h.symm))
    (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)

noncomputable def yv (i : Fin (γ + 1)) : Bits (Fin (m + 1)) :=
  encOpt (some (ω.2.2.2.2.1 (ω.2.2.2.2.2.1 i)
    (ω.2.2.2.2.2.2.1 i + ω.2.2.2.2.2.2.2 i)))

lemma phi_std (v : Bits (Fin (3 * n))) (h : Φv F ω v ≠ 0) :
    v - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1 := by
  unfold Φv Matrix.mulVec dotProduct at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only at hx
  have h1 := left_ne_zero_of_mul hx
  rw [encMat_anchor] at h1
  exact (QubitTracking.chk_fact_4_5 n n n (3 * n) (by omega)).1 ω.1 ω.2.1 ω.2.2.1 x v (right_ne_zero_of_mul h1)

lemma phi_had (z : Bits (Fin (3 * n))) (h : (hadamard (Fin (3 * n)) *ᵥ Φv F ω) z ≠ 0) :
    z - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1) := by
  have e : (hadamard (Fin (3 * n)) *ᵥ Φv F ω) z =
      ∑ x, ((Real.sqrt 2 : ℂ) ^ n * psiFam F ω.2.2.2.1 x) *
        ∑ b, hadamard (Fin (3 * n)) z b * anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (x, b) := by
    unfold Φv Matrix.mulVec dotProduct
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [encMat_anchor]
    ring
  rw [e] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (QubitTracking.chk_fact_4_5 n n n (3 * n) (by omega)).2.1 ω.1 ω.2.1 ω.2.2.1 x z (right_ne_zero_of_mul hx)

lemma accept_val (i : Fin (γ + 1)) :
    let θ : ZMod 2 := ω.2.2.2.2.2.1 i
    encOpt (pp98 ω θ (ω.2.2.2.2.2.2.1 i + ω.2.2.2.2.2.2.2 i)
      (if θ = 0 then anchorV n n n ω.1 ω.2.2.1 else anchorU n n n ω.1 ω.2.1)) = yv ω i := by
  intro θ
  unfold yv pp98 oracleO
  rw [if_pos]
  rcases zmod2_cases θ with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [if_pos h, sub_self]
    exact zero_mem _
  · have h0 : θ ≠ 0 := by rw [h]; decide
    refine Or.inr ⟨h, ?_⟩
    rw [if_neg h0, sub_self]
    exact zero_mem _

lemma orc_val (i : Fin (γ + 1)) (v : Bits (Fin (3 * n)))
    (hv : (if g0 ω (Sum.inr (cL n m lam γ i 0)) = 0 then Φv F ω
      else hadamard (Fin (3 * n)) *ᵥ Φv F ω) v ≠ 0) :
    orc98 ω () (inpVal (Fin.cons (α := fun _ => ZMod 2) (g0 ω (Sum.inr (cL n m lam γ i 0)))
      (fun j => g0 ω (Sum.inr (cL n m lam γ i j.succ)) + g0 ω (Sum.inr (cR n m lam γ i j.succ))))
        v) = yv ω i := by
  have hθ : g0 ω (Sum.inr (cL n m lam γ i 0)) = ω.2.2.2.2.2.1 i := rfl
  have hx : (fun j : Fin lam => g0 ω (Sum.inr (cL n m lam γ i j.succ))
      + g0 ω (Sum.inr (cR n m lam γ i j.succ))) =
      ω.2.2.2.2.2.2.1 i + ω.2.2.2.2.2.2.2 i := by
    funext j
    show msgL98 ω i j.succ + msgR98 ω i j.succ = _
    simp [msgL98, msgR98]
  rw [hx, hθ]
  rw [hθ] at hv
  set a : Fin (lam + 1) → ZMod 2 := Fin.cons (α := fun _ => ZMod 2) (ω.2.2.2.2.2.1 i)
    (ω.2.2.2.2.2.2.1 i + ω.2.2.2.2.2.2.2 i) with ha
  have q0 : ∀ h, inpVal a v ⟨0, h⟩ = ω.2.2.2.2.2.1 i := by
    intro h
    unfold inpVal
    rw [dif_pos (show (0:ℕ) < lam + 1 by omega)]
    rfl
  have qx : (fun j : Fin lam => inpVal a v ⟨1 + j, by omega⟩) =
      ω.2.2.2.2.2.2.1 i + ω.2.2.2.2.2.2.2 i := by
    funext j
    have hj := j.2
    unfold inpVal
    rw [dif_pos (show 1 + (j : ℕ) < lam + 1 by omega)]
    have e : (⟨1 + (j : ℕ), by omega⟩ : Fin (lam + 1)) = j.succ := by
      ext
      simp [add_comm]
    rw [e, ha, Fin.cons_succ]
  have qz : (fun j : Fin (3 * n) => inpVal a v ⟨1 + lam + j, by omega⟩) = v := by
    funext j
    unfold inpVal
    rw [dif_neg (show ¬ 1 + lam + (j : ℕ) < lam + 1 by omega)]
    congr 1
    ext
    show 1 + lam + (j : ℕ) - (lam + 1) = j
    omega
  unfold orc98
  rw [q0, qx, qz]
  unfold yv pp98 oracleO
  rw [if_pos]
  rcases zmod2_cases (ω.2.2.2.2.2.1 i) with h | h
  · rw [if_pos h] at hv
    exact Or.inl ⟨h, phi_std F ω v hv⟩
  · have h0 : ω.2.2.2.2.2.1 i ≠ 0 := by rw [h]; decide
    rw [if_neg h0] at hv
    exact Or.inr ⟨h, phi_had F ω v hv⟩

lemma final_eq : ∃ G : Bits (Wn n m lam γ),
    (hprover n m lam L t Δ γ).finalState (Fin 0) (fun _ _ => orc98 ω)
        (initState98 (hprover n m lam L t Δ γ) F ω) = emb (wVi n m lam γ) (Φv F ω) G ∧
      ∀ i k, G (Sum.inr (crL n m lam γ i k)) = yv ω i k ∧
        G (Sum.inr (crR n m lam γ i k)) = yv ω i k := by
  have hW : ∀ i : Fin (γ + 1), Function.Injective (allW (wVi n m lam γ)
      (Sum.inr ∘ cL n m lam γ i) (Sum.inr ∘ cR n m lam γ i) (Sum.inr ∘ crL n m lam γ i)
      (Sum.inr ∘ crR n m lam γ i) (Sum.inr ∘ cA n m lam γ : Fin (m + 1) → Wn n m lam γ)) := by
    intro i
    have e : allW (wVi n m lam γ) (Sum.inr ∘ cL n m lam γ i) (Sum.inr ∘ cR n m lam γ i)
        (Sum.inr ∘ crL n m lam γ i) (Sum.inr ∘ crR n m lam γ i)
        (Sum.inr ∘ cA n m lam γ : Fin (m + 1) → Wn n m lam γ) =
        Sum.inr ∘ allW (cV n m lam γ) (cL n m lam γ i) (cR n m lam γ i) (crL n m lam γ i)
          (crR n m lam γ i) (cA n m lam γ) := by
      funext s
      rcases s with s | s | s | s | s | s <;> rfl
    rw [e]
    exact Sum.inr_injective.comp (cells_inj n m lam γ i)
  obtain ⟨G, hG, hres, _⟩ := rounds_run (N := γ + 1) (wVi n m lam γ)
    (fun i => Sum.inr ∘ cL n m lam γ i) (fun i => Sum.inr ∘ cR n m lam γ i)
    (fun i => Sum.inr ∘ crL n m lam γ i) (fun i => Sum.inr ∘ crR n m lam γ i)
    (Sum.inr ∘ cA n m lam γ) hW
    (fun i j h => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro a b e <;> simp [cL, cR, crL, crR, h] at e)
    (orc98 ω) (Φv F ω) (yv ω) (List.finRange (γ + 1)) (List.nodup_finRange _) (g0 ω)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun i _ v hv => orc_val F ω i v hv)
  refine ⟨G, ?_, fun i k => hres i (List.mem_finRange _) k⟩
  refine (final_run L t Δ ω _).trans ?_
  rw [init_eq, gates_map]
  exact hG

lemma Φv_normSq : QubitTracking.normSq (Φv F ω) = 1 := by
  rw [normSq_isometry _ (enc_isometry _ _ _), psiFam_normSq]

open Classical in
lemma accept_sum :
    (∑ f : Bits (Fin 0 ⊕ (hprover n m lam L t Δ γ).Cell),
      if Accepts98 (hprover n m lam L t Δ γ) ω f then
        Complex.normSq ((hprover n m lam L t Δ γ).finalState (Fin 0) (fun _ _ => orc98 ω)
          (initState98 (hprover n m lam L t Δ γ) F ω) f)
      else 0) = 1 := by
  obtain ⟨G, hG, hres⟩ := final_eq L t Δ F ω
  rw [← Φv_normSq F ω, ← normSq_emb (wVi n m lam γ) wVi_inj (Φv F ω) G]
  unfold QubitTracking.normSq
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [hG]
  split_ifs with h
  · rfl
  · change Bits (Wn n m lam γ) at f
    by_cases hoff : OffEq (wVi n m lam γ) f G
    · exfalso
      apply h
      intro i
      dsimp only
      have a := accept_val ω i
      dsimp only at a
      refine ⟨Eq.trans ?_ a.symm, Eq.trans ?_ a.symm⟩
      · funext k
        exact (hoff (Sum.inr (crL n m lam γ i k)) (fun _ e => by cases e)).trans (hres i k).1
      · funext k
        exact (hoff (Sum.inr (crR n m lam γ i k)) (fun _ e => by cases e)).trans (hres i k).2
    · simp [emb, hoff]

open Classical in
lemma input_eq (G : Bits (Wn n m lam γ)) (φ : Bits (Fin (3 * n)) → ℂ) :
    inputState (hprover n m lam L t Δ γ) (A := Fin 0) (emb (wVi n m lam γ) φ G) =
      proj (fun p : Bits (Fin 0) × Bits (Fin (3 * n)) => φ p.2) := by
  funext p q
  unfold inputState proj
  set P := hprover n m lam L t Δ γ with hP
  have hin : Function.Injective P.input := fun a b h => Sum.inl_injective h
  set e0 : Bits {c : P.Cell // ¬ ∃ j, P.input j = c} := fun c => G (Sum.inr c.1) with he0
  have key : ∀ (r : Bits (Fin 0)) (s : Bits (Fin (3 * n)))
      (e : Bits {c : P.Cell // ¬ ∃ j, P.input j = c}) (h : P.Cell → ZMod 2),
      (∀ j, h (P.input j) = s j) → (∀ c : {c : P.Cell // ¬ ∃ j, P.input j = c}, h c.1 = e c) →
      emb (wVi n m lam γ) φ G (Sum.elim r h) = if e = e0 then φ s else 0 := by
    intro r s e h hs he
    unfold emb
    have hoff : OffEq (wVi n m lam γ) (Sum.elim r h) G ↔ e = e0 := by
      constructor
      · intro H
        funext c
        have h3 : h c.1 = G (Sum.inr c.1) :=
          H (Sum.inr c.1) (fun j ej => c.2 ⟨j, Sum.inr_injective ej⟩)
        exact (he c).symm.trans h3
      · intro H c hc
        rcases c with c | c
        · exact c.elim0
        · have hn : ¬ ∃ j, P.input j = c := fun ⟨j, ej⟩ => hc j (congrArg Sum.inr ej)
          show h c = G (Sum.inr c)
          rw [he ⟨c, hn⟩, H]
    have hv : (Sum.elim r h) ∘ (wVi n m lam γ) = s := funext hs
    exact if_congr hoff (congrArg φ hv) rfl
  refine (Finset.sum_eq_single e0 ?_ ?_).trans ?_
  · intro e _ he
    refine mul_eq_zero_of_left ((key _ p.2 e _ (fun j => ?_) (fun c => ?_)).trans (if_neg he)) _
    · exact (dif_pos (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j)).trans
        (congrArg p.2 (hin (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j))))
    · exact dif_neg c.2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · refine congrArg₂ (fun a b : ℂ => a * star b)
      ((key _ p.2 e0 _ (fun j => ?_) (fun c => ?_)).trans (if_pos rfl))
      ((key _ q.2 e0 _ (fun j => ?_) (fun c => ?_)).trans (if_pos rfl))
    · exact (dif_pos (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j)).trans
        (congrArg p.2 (hin (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j))))
    · exact dif_neg c.2
    · exact (dif_pos (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j)).trans
        (congrArg q.2 (hin (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', P.input j' = P.input j))))
    · exact dif_neg c.2

end Sample

lemma TD_self {β : Type} [Fintype β] [DecidableEq β] (ρ : Matrix β β ℂ) : TD ρ ρ = 0 := by
  unfold TD WildeQIT.traceDist WildeQIT.traceNorm
  simp

lemma negl_zero : PPADSIS.SubexpSIS.Negligible (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun c _ => ⟨0, fun l _ => by positivity⟩⟩

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (c : ℝ) (h : ∀ ω, f ω = c) :
    avg f = c := by
  unfold avg
  rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero

instance glne (d : ℕ) : Nonempty (GL (Fin d) (ZMod 2)) := ⟨1⟩

lemma clause1 :
    ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
      ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∃ P : (l : ℕ) → Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)),
            IsQPT P ∧ (∀ l, IsAtPoint (P l) L) ∧ (∀ l, accProb98 (P l) (F l) = 1) ∧
              ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧ ∀ l, ndDist98 (P l) (F l) ≤ ν l := by
  intro n m Δ γ hp k F hk L hL t
  obtain ⟨hn, hm, _, hΔ, _, hγ⟩ := hp
  refine ⟨fun l => hprover (n l) (m l) l L t (Δ l) (γ l), ?_, ?_, ?_, fun _ => 0, negl_zero, ?_⟩
  · refine ⟨fun l => (γ l + 1) * (l + 2 * (3 * n l) + 2 * m l + 4), ?_, fun l => ⟨?_, ?_⟩⟩
    · exact pb_mul (pb_add hγ (pb_const 1))
        (pb_add (pb_add (pb_add pb_id (pb_mul (pb_const 2) (pb_mul (pb_const 3) hn)))
          (pb_mul (pb_const 2) hm)) (pb_const 4))
    · exact hvalid _ _ _ _ _ _ _ hL (hΔ l).1
    · exact le_of_eq (hgates_length _ _ _ _ _ _ _)
  · intro l
    refine ⟨fun g hg => ?_, fun j s => rfl⟩
    change g ∈ hgates (n l) (m l) l (γ l) L t (Δ l) at hg
    obtain ⟨i, _, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨G, _, rfl⟩ := List.mem_map.1 hg
    rfl
  · intro l
    have : Nonempty (Fin (k l)) := ⟨⟨0, hk l⟩⟩
    unfold accProb98
    refine avg_const _ 1 (fun ω => ?_)
    exact accept_sum L t (Δ l) (F l) ω
  · intro l
    have : Nonempty (Fin (k l)) := ⟨⟨0, hk l⟩⟩
    unfold ndDist98
    refine le_of_eq (avg_const _ 0 (fun ω => ?_))
    obtain ⟨G, hG, _⟩ := final_eq (γ := γ l) L t (Δ l) (F l) ω
    show TD _ (inputState (hprover (n l) (m l) l L t (Δ l) (γ l))
      ((hprover (n l) (m l) l L t (Δ l) (γ l)).finalState (Fin 0) (fun _ _ => orc98 ω)
        (initState98 (hprover (n l) (m l) l L t (Δ l) (γ l)) (F l) ω))) = 0
    have h2 := input_eq L t (Δ l) G (Φv (F l) ω)
    have h3 := (congrArg (inputState (A := Fin 0) (hprover (n l) (m l) l L t (Δ l) (γ l))) hG).trans h2
    exact (congrArg (TD (proj (fun p : Bits (Fin 0) × Bits (Fin (3 * n l)) => Φv (F l) ω p.2)))
      h3).trans (TD_self _)

end QubitTracking.Dev.Q713F
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

open QubitTracking QubitTracking.Supplement

/-! ### Global isometry of a valid prover -/

section Global

variable {n m lam k : ℕ} {σ : Sched} (P : Prover98 n m lam σ) (F : StateFam n k)
  (ω : Omega98 n m lam σ.N k)

open Classical in
def Cond (f : Bits (Fin 0 ⊕ P.Cell)) : Prop :=
  (∀ i j, f (Sum.inr (P.chalL i j)) = msgL98 ω i j) ∧
  (∀ i j, f (Sum.inr (P.chalR i j)) = msgR98 ω i j) ∧
  (∀ c, (∀ j, P.input j ≠ c) → (∀ i j, P.chalL i j ≠ c) → (∀ i j, P.chalR i j ≠ c) →
    f (Sum.inr c) = 0)

open Classical in
noncomputable def Vm : Matrix (Bits (Fin 0 ⊕ P.Cell)) (Bits (Fin n)) ℂ :=
  fun f x => encMat n ω.1 ω.2.1 ω.2.2.1 (fun j => f (Sum.inr (P.input j))) x *
    (if Cond P ω f then 1 else 0)

lemma init_Vm : initState98 P F ω = Vm P ω *ᵥ psiFam F ω.2.2.2.1 := by
  classical
  funext f
  unfold initState98 Vm Cond Matrix.mulVec dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp only
  split_ifs <;> ring

lemma Vm_isometry (hv : P.Valid) : (Vm P ω)ᴴ * Vm P ω = 1 := by
  classical
  set E : Fin (3 * n) ⊕ (Fin (σ.N + 1) × Fin (lam + 1)) ⊕ (Fin (σ.N + 1) × Fin (lam + 1)) → P.Cell :=
    Sum.elim P.input (Sum.elim (fun p => P.chalL p.1 p.2) (fun p => P.chalR p.1 p.2)) with hE
  have Einj : Function.Injective E := by
    have e : E = P.desig ∘ Sum.map id (Sum.map id Sum.inl) := by
      funext s
      rcases s with s | s | s <;> rfl
    rw [e]
    exact hv.desig_inj.comp (Function.injective_id.sumMap
      (Function.injective_id.sumMap Sum.inl_injective))
  set val : Bits (Fin (3 * n)) →
      Fin (3 * n) ⊕ (Fin (σ.N + 1) × Fin (lam + 1)) ⊕ (Fin (σ.N + 1) × Fin (lam + 1)) → ZMod 2 :=
    fun b => Sum.elim b (Sum.elim (fun p => msgL98 ω p.1 p.2) (fun p => msgR98 ω p.1 p.2))
    with hval
  set f0 : Bits (Fin (3 * n)) → Bits (Fin 0 ⊕ P.Cell) :=
    fun b => Sum.elim (fun i => i.elim0) (Function.extend E (val b) 0) with hf0
  have f0in : ∀ b, (fun j => f0 b (Sum.inr (P.input j))) = b := fun b =>
    funext fun j => Einj.extend_apply (val b) 0 (Sum.inl j)
  have f0cond : ∀ b, Cond P ω (f0 b) := by
    intro b
    refine ⟨fun i j => Einj.extend_apply (val b) 0 (Sum.inr (Sum.inl (i, j))),
      fun i j => Einj.extend_apply (val b) 0 (Sum.inr (Sum.inr (i, j))), fun c h1 h2 h3 => ?_⟩
    show Function.extend E (val b) 0 c = 0
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨s, hs⟩
      rcases s with s | s | s
      exacts [h1 s hs, h2 s.1 s.2 hs, h3 s.1 s.2 hs]
  have uniq : ∀ f, Cond P ω f → f0 (fun j => f (Sum.inr (P.input j))) = f := by
    intro f hf
    funext c
    rcases c with c | c
    · exact c.elim0
    show Function.extend E (val _) 0 c = f (Sum.inr c)
    by_cases hc : ∃ s, E s = c
    · obtain ⟨s, rfl⟩ := hc
      rw [Einj.extend_apply]
      rcases s with s | s | s
      · rfl
      · exact (hf.1 s.1 s.2).symm
      · exact (hf.2.1 s.1 s.2).symm
    · rw [Function.extend_apply' _ _ _ hc]
      exact (hf.2.2 c (fun j e => hc ⟨Sum.inl j, e⟩) (fun i j e => hc ⟨Sum.inr (Sum.inl (i, j)), e⟩)
        (fun i j e => hc ⟨Sum.inr (Sum.inr (i, j)), e⟩)).symm
  ext x x'
  rw [← enc_isometry ω.1 ω.2.1 ω.2.2.1, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ => f0 b) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ h
    rw [← f0in a, ← f0in b]
    exact congrArg (fun f : Bits (Fin 0 ⊕ P.Cell) => fun j => f (Sum.inr (P.input j))) h
  · intro f _ hf
    have hc : Cond P ω f := by
      by_contra h
      apply hf
      unfold Vm
      rw [if_neg h, mul_zero, star_zero, zero_mul]
    refine ⟨_, Finset.mem_univ _, ?_, uniq f hc⟩
    unfold Vm at hf
    simpa only [if_pos hc, mul_one] using hf
  · intro b _ _
    unfold Vm
    rw [if_pos (f0cond b), mul_one, mul_one, f0in]

lemma isometry_mul_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : Matrix α α ℂ) (hW : W ∈ Matrix.unitaryGroup α ℂ) (V : Matrix α β ℂ) (hV : Vᴴ * V = 1) :
    (W * V)ᴴ * (W * V) = 1 := by
  have h : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hW
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul, hV]

lemma prod_unitary {α γ : Type*} [Fintype α] [DecidableEq α] (M : γ → Matrix α α ℂ) (L : List γ)
    (h : ∀ g ∈ L, M g ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α α ℂ)
    (hA : A ∈ Matrix.unitaryGroup α ℂ) :
    L.foldl (fun acc g => M g * acc) A ∈ Matrix.unitaryGroup α ℂ := by
  induction L generalizing A with
  | nil => exact hA
  | cons a L ih =>
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _
      (mul_mem (h a List.mem_cons_self) hA)

open Classical in
lemma lg_unitary (orc : ℝ → ℝ → OracleAssign Unit (fun _ => 1 + lam + 3 * n) (fun _ => m + 1))
    (g : LocatedGate P.Cell Unit (fun _ => 1 + lam + 3 * n) (fun _ => m + 1))
    (hg : g.gate.WellFormed) :
    P.lgMat (Fin 0) orc g ∈ Matrix.unitaryGroup (Bits (Fin 0 ⊕ P.Cell)) ℂ := by
  have wf : (g.gate.map (Sum.inr : P.Cell → Fin 0 ⊕ P.Cell)).WellFormed := by
    obtain ⟨p, t, G⟩ := g
    cases G with
    | one => trivial
    | two c₁ c₂ U => exact fun e => hg (Sum.inr_injective e)
    | query k inp out =>
      have e : Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) =
          (Sum.inr : P.Cell → Fin 0 ⊕ P.Cell) ∘ Sum.elim inp out := by
        funext x; cases x <;> rfl
      show Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out))
      rw [e]
      exact Sum.inr_injective.comp hg
  exact gate_mat_unitary _ _ wf

end Global


end QubitTracking.Dev.Q713F
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713M

open QubitTracking QubitTracking.Supplement

section Obs

variable {n m lam : ℕ} {σ : Sched} (P : Prover98 n m lam σ) (hn : 2 ≤ n)

/-- The family consisting of the computational basis. -/
def stdFam (n : ℕ) : StateFam n 1 := fun _ => 1

lemma psi_std (i : Fin 1 × Bits (Fin n)) (y : Bits (Fin n)) :
    psiFam (stdFam n) i y = if y = i.2 then 1 else 0 := by
  unfold psiFam stdFam
  change (1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) y i.2 = _
  rw [Matrix.one_apply]

lemma psi_std_mulVec (M : Matrix (Bits (Fin (3 * n))) (Bits (Fin n)) ℂ)
    (i : Fin 1 × Bits (Fin n)) : M *ᵥ psiFam (stdFam n) i = fun b => M b i.2 := by
  funext b
  simp only [Matrix.mulVec, dotProduct, psi_std, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma encMat_mul (U : GL (Fin (3 * n)) (ZMod 2)) (u' v' : Bits (Fin n))
    (b : Bits (Fin (3 * n))) (x : Bits (Fin n)) :
    encMat n (U * Dg hn) u' v' b x = encMat n U u' v' b (x ∘ swA hn) := by
  have hm : ((U * Dg hn : GL (Fin (3 * n)) (ZMod 2)) :
      Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0 =
      (U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) 0 (x ∘ swA hn) 0 := by
    change ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) (ZMod 2)) * Dm hn) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, Dm_mulVec, blk_mid]
  simp only [encMat]
  rw [hm, anchorV_mul, anchorS_mul, anchorU_mul]

lemma sw_sw (x : Bits (Fin n)) : (x ∘ swA hn) ∘ swA hn = x := by
  funext i
  simp [swA]

abbrev Om (m lam N : ℕ) (n : ℕ) : Type := Omega98 n m lam N 1

/-- Compose the change of basis with `Dg` and relabel the encoded string. -/
def tw (N : ℕ) : Om m lam N n ≃ Om m lam N n where
  toFun ω := (ω.1 * Dg hn, ω.2.1, ω.2.2.1, (ω.2.2.2.1.1, ω.2.2.2.1.2 ∘ swA hn), ω.2.2.2.2)
  invFun ω := (ω.1 * Dg hn, ω.2.1, ω.2.2.1, (ω.2.2.2.1.1, ω.2.2.2.1.2 ∘ swA hn), ω.2.2.2.2)
  left_inv ω := by
    obtain ⟨U, u, v, ⟨j, x⟩, r⟩ := ω
    simp only [sw_sw, mul_assoc, Dg_mul_Dg, mul_one]
  right_inv ω := by
    obtain ⟨U, u, v, ⟨j, x⟩, r⟩ := ω
    simp only [sw_sw, mul_assoc, Dg_mul_Dg, mul_one]

lemma pp98_tw (ω : Om m lam σ.N n) : pp98 (tw hn σ.N ω) = pp98 ω :=
  oracleO_mul hn _ _ _ _

lemma orc98_tw (ω : Om m lam σ.N n) : orc98 (tw hn σ.N ω) = orc98 ω := by
  funext k q
  simp only [orc98, pp98_tw]

lemma init98_tw (ω : Om m lam σ.N n) :
    initState98 P (stdFam n) (tw hn σ.N ω) = initState98 P (stdFam n) ω := by
  have h : encMat n (tw hn σ.N ω).1 (tw hn σ.N ω).2.1 (tw hn σ.N ω).2.2.1 *ᵥ
      psiFam (stdFam n) (tw hn σ.N ω).2.2.2.1 =
      encMat n ω.1 ω.2.1 ω.2.2.1 *ᵥ psiFam (stdFam n) ω.2.2.2.1 := by
    rw [psi_std_mulVec, psi_std_mulVec]
    funext b
    change encMat n (ω.1 * Dg hn) ω.2.1 ω.2.2.1 b (ω.2.2.2.1.2 ∘ swA hn) = _
    rw [encMat_mul, sw_sw]
  funext f
  unfold initState98
  rw [h]
  rfl

open Classical in
lemma out_tw (L Δ t : ℝ) (E : Extractor98 n m lam P (regionMem P t (L - Δ) (L + Δ)))
    (ω : Om m lam σ.N n) :
    outState98 P (stdFam n) L Δ t E (tw hn σ.N ω) = outState98 P (stdFam n) L Δ t E ω := by
  have h : P.stateAt (Fin 0) (fun _ _ => orc98 (tw hn σ.N ω))
      (initState98 P (stdFam n) (tw hn σ.N ω)) t =
      P.stateAt (Fin 0) (fun _ _ => orc98 ω) (initState98 P (stdFam n) ω) t := by
    rw [orc98_tw, init98_tw]
  have e1 : msgL98 (tw hn σ.N ω) = msgL98 ω := rfl
  have e2 : msgR98 (tw hn σ.N ω) = msgR98 ω := rfl
  unfold outState98
  rw [h, pp98_tw, e1, e2]

open Classical in
lemma state_normSq (hv : P.Valid) (t : ℝ) (ω : Om m lam σ.N n) :
    ∑ f, Complex.normSq (P.stateAt (Fin 0) (fun _ _ => orc98 ω)
      (initState98 P (stdFam n) ω) t f) = 1 := by
  set W : Matrix (Bits (Fin 0 ⊕ P.Cell)) (Bits (Fin 0 ⊕ P.Cell)) ℂ :=
    (P.gates.filter (fun g => decide (g.time ≤ t))).foldl
      (fun acc g => P.lgMat (Fin 0) (fun _ _ => orc98 ω) g * acc) 1 with hW
  have hWu : W ∈ Matrix.unitaryGroup (Bits (Fin 0 ⊕ P.Cell)) ℂ :=
    QubitTracking.Dev.Q713F.prod_unitary _ _ (fun g hg => QubitTracking.Dev.Q713F.lg_unitary P _ g
      (hv.wellFormed g (List.mem_of_mem_filter hg))) _ (one_mem _)
  have hM := QubitTracking.Dev.Q713F.isometry_mul_unitary W hWu
    (QubitTracking.Dev.Q713F.Vm P ω) (QubitTracking.Dev.Q713F.Vm_isometry P ω hv)
  have e : P.stateAt (Fin 0) (fun _ _ => orc98 ω) (initState98 P (stdFam n) ω) t =
      (W * QubitTracking.Dev.Q713F.Vm P ω) *ᵥ psiFam (stdFam n) ω.2.2.2.1 := by
    rw [QubitTracking.Dev.Q713F.init_Vm, ← Matrix.mulVec_mulVec]
    rfl
  change QubitTracking.normSq _ = 1
  rw [e, QubitTracking.Dev.Q713F.normSq_isometry _ hM, QubitTracking.Dev.Q713F.psiFam_normSq]

lemma kraus_contract {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] {r : ℕ}
    (K : Fin r → Matrix γ β ℂ) (hK : IsKrausFamily K) (v : β → ℂ) :
    ∑ j, ∑ y, Complex.normSq ((K j *ᵥ v) y) ≤ ∑ b, Complex.normSq (v b) := by
  have h := hK.re_dotProduct_nonneg v
  have e : ∀ {δ : Type} [Fintype δ] (w : δ → ℂ),
      (star w ⬝ᵥ w).re = ∑ b, Complex.normSq (w b) := by
    intro δ _ w
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.star_apply, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have e2 : star v ⬝ᵥ ((∑ j, (K j)ᴴ * K j) *ᵥ v) = ∑ j, star (K j *ᵥ v) ⬝ᵥ (K j *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, e2, map_sub] at h
  simp only [RCLike.re_to_complex, Complex.re_sum, e] at h
  linarith

open Classical in
lemma split_sum (R : P.Cell → Prop) (g : Bits (Fin 0 ⊕ P.Cell) → ℝ) (a : Bits (Fin 0)) :
    ∑ e : Bits {c // ¬ R c}, ∑ b : Bits {c // R c},
      g (Sum.elim a (fun c => if h : R c then b ⟨c, h⟩ else e ⟨c, h⟩)) = ∑ f, g f := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let E : (Bits {c // R c} × Bits {c // ¬ R c}) ≃ Bits (Fin 0 ⊕ P.Cell) :=
    (Equiv.piEquivPiSubtypeProd R (fun _ => ZMod 2)).symm.trans
      { toFun := fun h => Sum.elim a h
        invFun := fun f c => f (Sum.inr c)
        left_inv := fun h => rfl
        right_inv := fun f => by
          funext x
          rcases x with x | x
          · exact x.elim0
          · rfl }
  exact Fintype.sum_equiv E _ _ fun p => rfl

lemma krausRight_outer {α β γ ε : Type} [Fintype β] [Fintype ε] {r : ℕ}
    (K : Fin r → Matrix γ β ℂ) (V : ε → α × β → ℂ) (ρ : Matrix (α × β) (α × β) ℂ)
    (hρ : ∀ p q, ρ p q = ∑ e, V e p * star (V e q)) (a : α) (y : γ) :
    krausRight K ρ (a, y) (a, y) =
      ∑ e, ∑ j, (Complex.normSq ((K j *ᵥ fun b => V e (a, b)) y) : ℂ) := by
  have h : ∀ e j, (Complex.normSq ((K j *ᵥ fun b => V e (a, b)) y) : ℂ) =
      ∑ b, ∑ b', K j y b * V e (a, b) * (star (V e (a, b')) * star (K j y b')) := by
    intro e j
    rw [← Complex.mul_conj]
    simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [map_mul]
    simp only [starRingEnd_apply]
    ring
  simp only [h, krausRight, hρ, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e _ => ?_
  ring

open Classical in
lemma gen_diag (R : P.Cell → Prop) (ψ : Bits (Fin 0 ⊕ P.Cell) → ℂ) {r : ℕ} {γ : Type} [Fintype γ]
    (K : Fin r → Matrix γ (Bits {c // R c}) ℂ) (hK : IsKrausFamily K)
    (hψ : ∑ f, Complex.normSq (ψ f) = 1)
    (M : Matrix (Bits (Fin 0) × γ) (Bits (Fin 0) × γ) ℂ) (hM : M = krausRight K (regState P R ψ)) :
    (∀ y, 0 ≤ (M (0, y) (0, y)).re) ∧ M.trace.re = ∑ y, (M (0, y) (0, y)).re ∧
      M.trace.re ≤ 1 := by
  let v : Bits {c // ¬ R c} → Bits {c // R c} → ℂ := fun e b =>
    ψ (Sum.elim (0 : Bits (Fin 0)) (fun c => if h : R c then b ⟨c, h⟩ else e ⟨c, h⟩))
  have hd : ∀ y, M (0, y) (0, y) = ∑ e, ∑ j, (Complex.normSq ((K j *ᵥ v e) y) : ℂ) := by
    intro y
    let V : Bits {c // ¬ R c} → Bits (Fin 0) × Bits {c // R c} → ℂ := fun e p =>
      ψ (Sum.elim p.1 (fun c => if h : R c then p.2 ⟨c, h⟩ else e ⟨c, h⟩))
    have hρ : ∀ p q, regState P R ψ p q = ∑ e, V e p * star (V e q) := by
      intro p q
      unfold regState
      refine Finset.sum_congr (by congr) fun e _ => ?_
      rfl
    have h := krausRight_outer K V (regState P R ψ) hρ 0 y
    rw [hM]
    exact h
  have hre : ∀ y, (M (0, y) (0, y)).re = ∑ e, ∑ j, Complex.normSq ((K j *ᵥ v e) y) := fun y => by
    rw [hd, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  have htr : M.trace.re = ∑ y, (M (0, y) (0, y)).re := by
    unfold Matrix.trace Matrix.diag
    rw [Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h0 : ∀ z : Bits (Fin 0), z = 0 := fun z => funext fun i => i.elim0
    exact congrArg (fun z : Bits (Fin 0) => (M (z, y) (z, y)).re) (h0 _)
  refine ⟨fun y => ?_, htr, ?_⟩
  · rw [hre]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · rw [htr]
    simp only [hre]
    rw [Finset.sum_comm]
    have h1 : ∀ e, ∑ y, ∑ j, Complex.normSq ((K j *ᵥ v e) y) ≤ ∑ b, Complex.normSq (v e b) := by
      intro e
      rw [Finset.sum_comm]
      exact kraus_contract K hK (v e)
    refine (Finset.sum_le_sum fun e _ => h1 e).trans (le_of_eq ?_)
    exact (split_sum P R (fun f => Complex.normSq (ψ f)) 0).trans hψ

open Classical in
lemma out_diag (hv : P.Valid) (L Δ t : ℝ)
    (E : Extractor98 n m lam P (regionMem P t (L - Δ) (L + Δ))) (ω : Om m lam σ.N n) :
    (∀ y, 0 ≤ (outState98 P (stdFam n) L Δ t E ω (0, y) (0, y)).re) ∧
    (outState98 P (stdFam n) L Δ t E ω).trace.re =
      ∑ y, (outState98 P (stdFam n) L Δ t E ω (0, y) (0, y)).re ∧
    (outState98 P (stdFam n) L Δ t E ω).trace.re ≤ 1 :=
  gen_diag P (regionMem P t (L - Δ) (L + Δ))
    (P.stateAt (Fin 0) (fun _ _ => orc98 ω) (initState98 P (stdFam n) ω) t) _ (E.kraus _ _ _)
    (state_normSq P hv t ω) _ rfl

lemma fid_std (i : Fin 1 × Bits (Fin n))
    (M : Matrix (Bits (Fin 0) × Bits (Fin n)) (Bits (Fin 0) × Bits (Fin n)) ℂ) :
    fidPure (fun p : Bits (Fin 0) × Bits (Fin n) => psiFam (stdFam n) i p.2) M =
      (M (0, i.2) (0, i.2)).re := by
  have h : (fun p : Bits (Fin 0) × Bits (Fin n) => psiFam (stdFam n) i p.2) =
      Pi.single (0, i.2) 1 := by
    funext p
    obtain ⟨a, y⟩ := p
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp [psi_std, Pi.single_apply]
  unfold fidPure inner'
  rw [h, Matrix.mulVec_single_one]
  simp [Pi.single_apply, apply_ite (star : ℂ → ℂ), ite_mul, Matrix.col]

lemma avg_mono' {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

lemma avg_add' {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, mul_add]

lemma avg_equiv' {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (f : Ω → ℝ) :
    avg (fun ω => f (e ω)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f]

lemma avg_one_le {Ω : Type*} [Fintype Ω] : avg (fun _ : Ω => (1 : ℝ)) ≤ 1 := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_le_one

/-- No local extractor recovers a computational basis state with fidelity above `3/4`. -/
theorem beta_le98 (hn : 2 ≤ n) (hv : P.Valid) (L Δ t β : ℝ)
    (h : ExtractsAt98 P (stdFam n) L Δ t 1 β) : β ≤ 3 / 4 := by
  classical
  obtain ⟨E, h1, h2⟩ := h
  let O : Om m lam σ.N n → Matrix (Bits (Fin 0) × Bits (Fin n)) (Bits (Fin 0) × Bits (Fin n)) ℂ :=
    outState98 P (stdFam n) L Δ t E
  let d : Om m lam σ.N n → Bits (Fin n) → ℝ := fun ω y => (O ω (0, y) (0, y)).re
  have hF : avg (fun ω : Om m lam σ.N n =>
      fidPure (fun p : Bits (Fin 0) × Bits (Fin n) => psiFam (stdFam n) ω.2.2.2.1 p.2) (O ω)) =
      avg (fun ω => d ω ω.2.2.2.1.2) := by
    congr 1
    funext ω
    exact fid_std _ _
  have htw : avg (fun ω : Om m lam σ.N n => d ω (ω.2.2.2.1.2 ∘ swA hn)) =
      avg (fun ω => d ω ω.2.2.2.1.2) := by
    rw [← avg_equiv' (tw hn σ.N) (fun ω => d ω ω.2.2.2.1.2)]
    congr 1
    funext ω
    have e : O (tw hn σ.N ω) = O ω := out_tw P hn L Δ t E ω
    change _ = (O (tw hn σ.N ω) (0, ω.2.2.2.1.2 ∘ swA hn) (0, ω.2.2.2.1.2 ∘ swA hn)).re
    rw [e]
  let fx : Om m lam σ.N n → ℝ := fun ω => if ω.2.2.2.1.2 ∘ swA hn = ω.2.2.2.1.2 then 1 else 0
  have hfx : avg fx + avg fx ≤ 1 := by
    let c : Bits (Fin n) := Pi.single ⟨0, by omega⟩ 1
    have hc : c + c = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero (c i)
    let sh : Om m lam σ.N n ≃ Om m lam σ.N n :=
      { toFun := fun ω => (ω.1, ω.2.1, ω.2.2.1, (ω.2.2.2.1.1, ω.2.2.2.1.2 + c), ω.2.2.2.2)
        invFun := fun ω => (ω.1, ω.2.1, ω.2.2.1, (ω.2.2.2.1.1, ω.2.2.2.1.2 + c), ω.2.2.2.2)
        left_inv := fun ω => by
          obtain ⟨U, u, v, ⟨j, x⟩, r⟩ := ω
          simp only [add_assoc, hc, add_zero]
        right_inv := fun ω => by
          obtain ⟨U, u, v, ⟨j, x⟩, r⟩ := ω
          simp only [add_assoc, hc, add_zero] }
    have key : ∀ x : Bits (Fin n), x ∘ swA hn = x → (x + c) ∘ swA hn = x + c → False := by
      intro x hx hx'
      have a := congrFun hx ⟨0, by omega⟩
      have b := congrFun hx' ⟨0, by omega⟩
      have hs : swA hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
      have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      simp only [Function.comp_apply, hs, Pi.add_apply, c, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, add_zero] at a b
      rw [a] at b
      have h3 : ∀ z : ZMod 2, z = z + 1 → False := by decide
      exact h3 _ b
    conv_lhs => arg 2; rw [← avg_equiv' sh fx]
    rw [← avg_add']
    refine (avg_mono' _ (fun _ => 1) fun ω => ?_).trans avg_one_le
    change (if ω.2.2.2.1.2 ∘ swA hn = ω.2.2.2.1.2 then (1 : ℝ) else 0) +
      (if (ω.2.2.2.1.2 + c) ∘ swA hn = ω.2.2.2.1.2 + c then (1 : ℝ) else 0) ≤ 1
    split_ifs with a b
    · exact (key _ a b).elim
    all_goals norm_num
  have hbound : avg (fun ω : Om m lam σ.N n => d ω ω.2.2.2.1.2) +
      avg (fun ω : Om m lam σ.N n => d ω (ω.2.2.2.1.2 ∘ swA hn)) ≤
      avg (fun _ : Om m lam σ.N n => (1 : ℝ)) + avg fx := by
    rw [← avg_add', ← avg_add']
    refine avg_mono' _ _ fun ω => ?_
    obtain ⟨hpos, htr, hle⟩ := out_diag P hv L Δ t E ω
    have htr' : ∑ y, d ω y ≤ 1 := htr ▸ hle
    have hone : ∀ y, d ω y ≤ 1 := fun y =>
      (Finset.single_le_sum (fun z _ => hpos z) (Finset.mem_univ y)).trans htr'
    by_cases hx : ω.2.2.2.1.2 ∘ swA hn = ω.2.2.2.1.2
    · simp only [fx, if_pos hx]
      exact add_le_add (hone _) (hone _)
    · simp only [fx, if_neg hx, add_zero]
      refine le_trans ?_ htr'
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := d ω)
        (Finset.subset_univ {ω.2.2.2.1.2, ω.2.2.2.1.2 ∘ swA hn}) (fun z _ _ => hpos z)
      rwa [Finset.sum_pair (Ne.symm hx)] at this
  have h1' : (1 : ℝ) ≤ avg (fun ω => (O ω).trace.re) := h1
  have h2' : β * avg (fun ω => (O ω).trace.re) ≤ avg (fun ω => d ω ω.2.2.2.1.2) := by
    rw [← hF]
    exact h2
  rw [htw] at hbound
  have h34 : avg (fun ω => d ω ω.2.2.2.1.2) ≤ 3 / 4 := by
    have := avg_one_le (Ω := Om m lam σ.N n)
    linarith
  by_contra hc
  have := mul_lt_mul_of_pos_right (not_le.1 hc) (lt_of_lt_of_le one_pos h1')
  linarith

end Obs

end QubitTracking.Dev.Q713M

namespace QubitTracking.Supplement

open QubitTracking
open PPADSIS.SubexpSIS (PolyBounded Negligible)

theorem chk_theorem_9_9_extraction_disproof : ¬ (
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
          ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            ∀ P : (l : ℕ) → Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
              ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
                (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb98 (P l) (F l)) →
                  ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                    ∀ l, ExtractsAt98 (P l) (F l) L (Δ l) t (accProb98 (P l) (F l))
                      (1 - C * (Real.log (1 / accProb98 (P l) (F l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                        - ν l)) := by
  rintro ⟨C, _, H⟩
  have hid : PolyBounded (fun l => l) := ⟨1, fun l => by simp⟩
  have hL : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1p : PolyBounded (fun _ => 1) := QubitTracking.Dev.Q713E.pb_const 1
  have hpar : Params92 (fun l => l) (fun l => l) (fun _ => 1) (fun _ => 1) :=
    ⟨hid, hid, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨one_pos, le_rfl⟩, fun _ => le_rfl, h1p⟩
  let F : (l : ℕ) → StateFam l 1 := fun l => QubitTracking.Dev.Q713M.stdFam l
  obtain ⟨P, hP, _, hacc, _⟩ := QubitTracking.Dev.Q713F.clause1 _ _ _ _ hpar (fun _ => 1) F
    (fun _ => le_rfl) 0 hL 0
  obtain ⟨ν, hν, hext⟩ := H _ _ _ _ hpar (fun _ => 1) F (fun _ => le_rfl) 0 hL 0 P hP (fun _ => 1)
    h1p (fun l => by rw [hacc l]; norm_num)
  refine false_of_beta ν hν fun l hl => ?_
  have hv : (P l).Valid := by
    obtain ⟨_, _, h⟩ := hP
    exact (h l).1
  have h := QubitTracking.Dev.Q713M.beta_le98 (P l) (by omega) hv 0 1 0
    (1 - C * (Real.log (1 / accProb98 (P l) (F l)) / ((1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - ν l)
    (by
      have := hext l
      rw [hacc l] at this ⊢
      exact this)
  rw [hacc l, div_one, Real.log_one, zero_div, Real.zero_rpow (by norm_num), mul_zero,
    sub_zero] at h
  exact h

theorem chk_theorem_9_9_disproof : ¬ (
    (∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
      ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∃ P : (l : ℕ) → Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)),
            IsQPT P ∧ (∀ l, IsAtPoint (P l) L) ∧ (∀ l, accProb98 (P l) (F l) = 1) ∧
              ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧ ∀ l, ndDist98 (P l) (F l) ≤ ν l) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
          ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            ∀ P : (l : ℕ) → Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
              ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
                (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb98 (P l) (F l)) →
                  ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                    ∀ l, ExtractsAt98 (P l) (F l) L (Δ l) t (accProb98 (P l) (F l))
                      (1 - C * (Real.log (1 / accProb98 (P l) (F l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                        - ν l)) ∧
    (∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
      ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, ∀ l : ℕ,
          ∀ P : Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)), P.Valid →
            ∀ (S₀ S₁ : Set ℝ), Disjoint S₀ S₁ → ∀ t' : ℝ,
              ∀ (A : LocalAdv98 (n l) (m l) l P (regionOn P t' S₀))
                (B : LocalAdv98 (n l) (m l) l P (regionOn P t' S₁)),
                uniqVal98 P (F l) S₀ S₁ t' A B ≤ zeta98 (F l)) ∧
    (∀ q : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded q → (∀ l, 1 ≤ q l) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ),
          Params92 n m Δ (fun l => max 1 ⌈c * (l : ℝ) * (q l : ℝ) ^ 4⌉₊) →
          ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
            ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
              ∀ P : (l : ℕ) → Prover98 (n l) (m l) l
                  (sched92 L t (Δ l) (max 1 ⌈c * (l : ℝ) * (q l : ℝ) ^ 4⌉₊)), IsQPT P →
                ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
                  (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb98 (P l) (F l)) →
                    ∃ l₀ : ℕ, ∀ l ≥ l₀,
                      ExtractsAt98 (P l) (F l) L (Δ l) t (accProb98 (P l) (F l))
                        (1 - 1 / (q l : ℝ)))) :=
  fun h => chk_theorem_9_9_extraction_disproof h.2.1

end QubitTracking.Supplement
end

theorem solution : type_of% @QubitTracking.Supplement.chk_theorem_9_9_disproof := @QubitTracking.Supplement.chk_theorem_9_9_disproof
