-- Prove2me | solution 1 for QubitTracking.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:11:31.680052+00:00
-- url     : https://prove2.me/submissions/c0950864-074b-46c3-9d87-caa0c0cbf82a

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Theorems.hex_04.hex_f8.Thm_QubitTracking_lemma_6_20_repaired
import Theorems.hex_ce.hex_4a.Thm_QubitTracking_lemma_7_1_offcoset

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

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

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

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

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

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

noncomputable def nv (ψ : β → ℂ) : ℝ := ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ β)‖

lemma nv_nonneg (ψ : β → ℂ) : 0 ≤ nv ψ := norm_nonneg _

lemma nv_sq (ψ : β → ℂ) : nv ψ ^ 2 = normSq ψ := by
  rw [nv, EuclideanSpace.norm_sq_eq]
  simp [normSq, Complex.normSq_eq_norm_sq]

lemma nv_eq_sqrt (ψ : β → ℂ) : nv ψ = Real.sqrt (normSq ψ) := by
  rw [← nv_sq, Real.sqrt_sq (nv_nonneg ψ)]

lemma nv_add_le (a b : β → ℂ) : nv (a + b) ≤ nv a + nv b := by
  simp only [nv, WithLp.toLp_add]
  exact norm_add_le _ _

lemma nv_zero : nv (0 : β → ℂ) = 0 := by simp [nv]

lemma normSq_comp_equiv (e : β ≃ β) (ψ : β → ℂ) : normSq (fun f => ψ (e f)) = normSq ψ :=
  Equiv.sum_comp e (fun f => Complex.normSq (ψ f))

/-- Restriction of a vector to the basis states satisfying `S`. -/
def res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) : β → ℂ := fun f => if S f then ψ f else 0

lemma normSq_res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) :
    normSq (res S ψ) = ∑ f, if S f then Complex.normSq (ψ f) else 0 := by
  unfold normSq res
  refine Finset.sum_congr rfl (fun f _ => ?_)
  split_ifs <;> simp

lemma normSq_res_le (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) :
    normSq (res S ψ) ≤ normSq ψ := by
  rw [normSq_res]
  refine Finset.sum_le_sum (fun f _ => ?_)
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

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

lemma onWires_mul {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U V : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U * onWires w V = onWires w (U * V) := by
  classical
  ext f h
  rw [mul_apply]
  let ext' : Bits (Fin k) → Bits ι := fun a => Function.extend w a f
  have hext1 : ∀ a, ext' a ∘ w = a := fun a => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ a i, (∀ j, w j ≠ i) → ext' a i = f i := by
    intro a i hi
    exact Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)
  have hinj : Function.Injective ext' := fun a b hab => by
    rw [← hext1 a, ← hext1 b, hab]
  have key : ∑ g, onWires w U f g * onWires w V g h =
      ∑ a, onWires w U f (ext' a) * onWires w V (ext' a) h := by
    rw [← Finset.sum_image (f := fun g => onWires w U f g * onWires w V g h)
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
  by_cases hfh : ∀ i, (∀ j, w j ≠ i) → f i = h i
  · have e : ∀ a, onWires w U f (ext' a) * onWires w V (ext' a) h =
        U (f ∘ w) a * V a (h ∘ w) := by
      intro a
      unfold onWires
      rw [if_pos (fun i hi => (hext2 a i hi).symm),
        if_pos (fun i hi => (hext2 a i hi).trans (hfh i hi)), hext1]
    simp_rw [e]
    unfold onWires
    rw [if_pos hfh, mul_apply]
  · have e : ∀ a, onWires w V (ext' a) h = 0 := by
      intro a
      unfold onWires
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (hext2 a i hi).symm.trans (hc i hi))
    simp_rw [e, mul_zero, Finset.sum_const_zero]
    unfold onWires
    rw [if_neg hfh]

lemma onWires_one {k : ℕ} (w : Fin k → ι) : onWires w (1 : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
  ext f g
  unfold onWires
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      funext i
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun he j
      · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · rfl

lemma onWires_conjTranspose {k : ℕ} (w : Fin k → ι)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) : (onWires w U)ᴴ = onWires w Uᴴ := by
  classical
  ext f g
  simp only [conjTranspose_apply, onWires]
  by_cases h : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

lemma iso_of_conjTranspose_mul (M : Matrix ι ι ℂ) (h : Mᴴ * M = 1) : Iso M := by
  intro ψ
  have key : ∀ φ : ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (M *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact_mod_cast this

lemma onWires_iso {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    Iso (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)) := by
  have hU : (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  intro ψ
  have h : (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ))ᴴ *
      onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
    rw [onWires_conjTranspose, onWires_mul w hw, hU, onWires_one]
  have key : ∀ φ : Bits ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (onWires w (U : Matrix _ _ ℂ) *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact_mod_cast this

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

lemma queryMat_iso {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) : Iso (queryMat h inp out) := by
  intro ψ
  rw [queryMat_mulVec h inp out hw]
  exact normSq_comp_equiv ⟨tau h inp out, tau h inp out, tau_tau h inp out hw,
    tau_tau h inp out hw⟩ ψ

lemma queryMat_loc {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) :
    Loc (fun i => (∃ j, inp j = i) ∨ (∃ j, out j = i)) (queryMat h inp out) := by
  classical
  constructor
  · intro f g h0 i hi
    unfold queryMat at h0
    split_ifs at h0 with hc
    · exact hc.1 i (fun j hj => hi (Or.inr ⟨j, hj⟩))
    · exact absurd rfl h0
  · intro f g f' g' h1 h2 hf hg
    have e : g' ∘ inp = g ∘ inp := funext (fun j => hg _ (Or.inl ⟨j, rfl⟩))
    unfold queryMat
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · constructor
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [hf _ (Or.inl ⟨j, rfl⟩), hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f i = g i› _ hi
          · exact absurd hj (hi j)
        · exact h2 i hT
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [← hf _ (Or.inl ⟨j, rfl⟩), ← hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f' i = g' i› _ hi
          · exact absurd hj (hi j)
        · exact h1 i hT
    · refine forall_congr' (fun j => ?_)
      rw [hf _ (Or.inr ⟨j, rfl⟩), hg _ (Or.inr ⟨j, rfl⟩), e]

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma gate_loc (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen) :
    Loc g.Touches (g.mat orc) := by
  cases g with
  | one c U =>
    have e : (fun i => ∃ _j : Fin 1, c = i) = (Gate.one c U : Gate ι κ inLen outLen).Touches := by
      funext i; simp [Gate.Touches, eq_comm]
    exact e ▸ onWires_loc (fun _ : Fin 1 => c) _
  | two c₁ c₂ U =>
    have e : (fun i => ∃ j, pairWires c₁ c₂ j = i) =
        (Gate.two c₁ c₂ U : Gate ι κ inLen outLen).Touches := by
      funext i
      simp [Gate.Touches, pairWires, Fin.exists_fin_two, eq_comm]
    exact e ▸ onWires_loc (pairWires c₁ c₂) _
  | query k inp out => exact queryMat_loc _ inp out

lemma gate_iso (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : Iso (g.mat orc) := by
  cases g with
  | one c U =>
    exact onWires_iso _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    have hc : c₁ ≠ c₂ := hg
    refine onWires_iso _ (fun a b hab => ?_) U
    fin_cases a <;> fin_cases b <;> simp [pairWires] at hab ⊢
    · exact hc hab
    · exact hc hab.symm
  | query k inp out => exact queryMat_iso _ inp out hg

end Gates

end QubitTracking.Dev.Q713BCore
end

section
/-! Embedding of operators on a sub-register, and the action of the elementary gates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

open QubitTracking.Dev.F45

/-! ### `lift ρ M`: the operator `M` on the wires `ρ`, identity elsewhere -/

section lift

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Classical in
noncomputable def lift (ρ : α → β) (M : Matrix (Bits α) (Bits α) ℂ) : Matrix (Bits β) (Bits β) ℂ :=
  fun f g => if (∀ i, (∀ j, ρ j ≠ i) → f i = g i) then M (f ∘ ρ) (g ∘ ρ) else 0

lemma onWires_eq_lift {k : ℕ} (w : Fin k → β) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = lift w U := by
  ext f g
  unfold onWires lift
  congr

noncomputable def ext' (ρ : α → β) (y : Bits α) (f : Bits β) : Bits β := Function.extend ρ y f

lemma ext'_comp {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) :
    ext' ρ y f ∘ ρ = y := funext fun j => hρ.extend_apply _ _ j

lemma ext'_at {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) (j : α) :
    ext' ρ y f (ρ j) = y j := hρ.extend_apply _ _ j

lemma ext'_off (ρ : α → β) (y : Bits α) (f : Bits β) (i : β) (hi : ∀ j, ρ j ≠ i) :
    ext' ρ y f i = f i :=
  Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)

lemma ext'_eq_of {ρ : α → β} (hρ : Function.Injective ρ) (f g : Bits β)
    (h : ∀ i, (∀ j, ρ j ≠ i) → f i = g i) : ext' ρ (g ∘ ρ) f = g := by
  funext i
  by_cases hi : ∃ j, ρ j = i
  · obtain ⟨j, rfl⟩ := hi
    exact ext'_at hρ _ _ _
  · rw [ext'_off ρ _ _ i (fun j hj => hi ⟨j, hj⟩)]
    exact h i (fun j hj => hi ⟨j, hj⟩)

lemma lift_mulVec {ρ : α → β} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (ψ : Bits β → ℂ) (f : Bits β) :
    (lift ρ M *ᵥ ψ) f = ∑ y : Bits α, M (f ∘ ρ) y * ψ (ext' ρ y f) := by
  classical
  have hinj : Function.Injective (fun y => ext' ρ y f) := fun a b hab => by
    rw [← ext'_comp hρ a f, ← ext'_comp hρ b f]
    exact congrArg (· ∘ ρ) hab
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun y => ext' ρ y f)))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold lift
    rw [if_pos (fun i hi => (ext'_off ρ y f i hi).symm), ext'_comp hρ]
  · intro g _ hg
    unfold lift
    rw [if_neg, zero_mul]
    intro h
    exact hg (Finset.mem_image.2 ⟨g ∘ ρ, Finset.mem_univ _, ext'_eq_of hρ f g h⟩)

lemma lift_lift {γ : Type} [Fintype γ] [DecidableEq γ] {ρ : α → β} {σ : γ → α}
    (hρ : Function.Injective ρ) (M : Matrix (Bits γ) (Bits γ) ℂ) :
    lift ρ (lift σ M) = lift (ρ ∘ σ) M := by
  classical
  ext f g
  unfold lift
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hr : ∃ a, ρ a = i
    · obtain ⟨a, rfl⟩ := hr
      exact h2 a (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · intro h
    refine ⟨fun i hi => h i (fun j hj => hi (σ j) hj), fun a ha => ?_⟩
    exact h (ρ a) (fun j hj => ha j (hρ hj))

lemma lift_onWires {ρ : α → β} (hρ : Function.Injective ρ) {k : ℕ} (w : Fin k → α)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    lift ρ (onWires w U) = onWires (ρ ∘ w) U := by
  rw [onWires_eq_lift, onWires_eq_lift, lift_lift hρ]

lemma lift_queryMat {ρ : α → β} (hρ : Function.Injective ρ) {a c : ℕ}
    (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → α) (out : Fin c → α) :
    lift ρ (queryMat h inp out) = queryMat h (ρ ∘ inp) (ρ ∘ out) := by
  classical
  ext f g
  unfold lift queryMat
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun j => h3 j⟩
    by_cases hr : ∃ x, ρ x = i
    · obtain ⟨x, rfl⟩ := hr
      exact h2 x (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (fun j hj => hi (out j) hj), fun x hx => ?_, fun j => h2 j⟩
    exact h1 (ρ x) (fun j hj => hx j (hρ hj))

lemma gate_map_mat {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (g : Gate α κ inLen outLen) :
    (g.map ρ).mat orc = lift ρ (g.mat orc) := by
  cases g with
  | one c U =>
    show onWires (fun _ : Fin 1 => ρ c) _ = lift ρ (onWires (fun _ : Fin 1 => c) _)
    rw [lift_onWires hρ]; rfl
  | two c₁ c₂ U =>
    show onWires (pairWires (ρ c₁) (ρ c₂)) _ = lift ρ (onWires (pairWires c₁ c₂) _)
    rw [lift_onWires hρ]
    congr 1
    funext i
    fin_cases i <;> rfl
  | query k inp out =>
    show queryMat (orc k) (ρ ∘ inp) (ρ ∘ out) = lift ρ (queryMat (orc k) inp out)
    rw [lift_queryMat hρ]

lemma circMat_mulVec {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs : List (Gate β κ inLen outLen)) (ψ : Bits β → ℂ) :
    circMat orc gs *ᵥ ψ = Q713BCore.run (fun g => g.mat orc) gs ψ := by
  unfold circMat
  rw [Q713BCore.foldl_mul_mulVec, one_mulVec]

lemma circMat_append {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs hs : List (Gate β κ inLen outLen)) :
    circMat orc (gs ++ hs) = circMat orc hs * circMat orc gs := by
  refine Matrix.ext_iff_mulVec.2 fun ψ => ?_
  rw [← mulVec_mulVec, circMat_mulVec, circMat_mulVec, circMat_mulVec, Q713BCore.run_append]

lemma circMat_nil {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen) :
    circMat orc ([] : List (Gate β κ inLen outLen)) = 1 := rfl

lemma circMat_cons {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (g : Gate β κ inLen outLen) (gs : List (Gate β κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  have : circMat orc [g] = g.mat orc := by simp [circMat]
  rw [show g :: gs = [g] ++ gs from rfl, circMat_append, this]

end lift

/-! ### one- and two-qubit actions -/

section act

variable {β : Type} [Fintype β] [DecidableEq β]

noncomputable def oneMat (M : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ :=
  fun x y => M (x 0) (y 0)

noncomputable def ctrlMat (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ :=
  fun x y => if x 0 = y 0 then M (x 0) (x 1) (y 1) else 0

lemma sum_bits1 (F : Bits (Fin 1) → ℂ) : ∑ y, F y = ∑ a : ZMod 2, F (fun _ => a) :=
  (Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod 2)).symm F).symm

lemma sum_bits2 (F : Bits (Fin 2) → ℂ) : ∑ y, F y = ∑ a : ZMod 2, ∑ b : ZMod 2, F ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod 2)).symm F, Fintype.sum_prod_type]
  rfl

lemma oneMat_unitary (M : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Mᴴ * M = 1) :
    oneMat M ∈ Matrix.unitaryGroup (Bits (Fin 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [mul_apply, sum_bits1]
  have := congrFun (congrFun h (x 0)) (y 0)
  rw [mul_apply] at this
  refine this.trans ?_
  have e : x 0 = y 0 ↔ x = y := by
    constructor
    · intro h0; funext i; rw [Subsingleton.elim i 0]; exact h0
    · rintro rfl; rfl
  simp [Matrix.one_apply, e]

lemma ctrlMat_unitary (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) (h : ∀ c, (M c)ᴴ * M c = 1) :
    ctrlMat M ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [mul_apply, sum_bits2]
  have e : ∀ a b : ZMod 2, (star (ctrlMat M)) x ![a, b] * ctrlMat M ![a, b] y =
      if a = x 0 then (if x 0 = y 0 then (M (x 0))ᴴ (x 1) b * M (x 0) b (y 1) else 0) else 0 := by
    intro a b
    have e0 : (![a, b] : Fin 2 → ZMod 2) 0 = a := rfl
    have e1 : (![a, b] : Fin 2 → ZMod 2) 1 = b := rfl
    simp only [Matrix.star_apply, ctrlMat, e0, e1, conjTranspose_apply]
    by_cases ha : a = x 0
    · subst ha
      by_cases hy : x 0 = y 0
      · simp [hy]
      · simp [hy]
    · simp [ha]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hxy : x = y ↔ (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i; exact h0; exact h1
  by_cases h0 : x 0 = y 0
  · simp only [if_pos h0]
    have := congrFun (congrFun (h (x 0)) (x 1)) (y 1)
    rw [mul_apply] at this
    rw [this]
    simp [Matrix.one_apply, hxy, h0]
  · simp only [if_neg h0, Finset.sum_const_zero]
    simp [hxy, h0]

lemma ext'_one (t : β) (a : ZMod 2) (f : Bits β) :
    ext' (fun _ : Fin 1 => t) (fun _ => a) f = Function.update f t a := by
  funext i
  by_cases h : i = t
  · subst h
    rw [Function.update_self]
    exact ext'_at (ρ := fun _ : Fin 1 => i) (fun a b _ => Subsingleton.elim a b) _ _ 0
  · rw [Function.update_of_ne h, ext'_off _ _ _ _ (fun _ hj => h hj.symm)]

lemma one_mulVec_apply (t : β) (M : Matrix (ZMod 2) (ZMod 2) ℂ) (ψ : Bits β → ℂ) (f : Bits β) :
    (onWires (fun _ : Fin 1 => t) (oneMat M) *ᵥ ψ) f =
      ∑ a : ZMod 2, M (f t) a * ψ (Function.update f t a) := by
  rw [onWires_eq_lift, lift_mulVec (fun a b _ => Subsingleton.elim a b), sum_bits1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ext'_one]
  rfl

lemma pair_injective {c t : β} (h : c ≠ t) : Function.Injective (pairWires c t) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [pairWires] at hab ⊢
  · exact h hab
  · exact h hab.symm

lemma ext'_two {c t : β} (h : c ≠ t) (a b : ZMod 2) (f : Bits β) :
    ext' (pairWires c t) ![a, b] f = Function.update (Function.update f c a) t b := by
  funext i
  by_cases hit : i = t
  · subst hit
    rw [Function.update_self]
    exact ext'_at (pair_injective h) _ _ 1
  · rw [Function.update_of_ne hit]
    by_cases hic : i = c
    · subst hic
      rw [Function.update_self]
      exact ext'_at (pair_injective h) _ _ 0
    · rw [Function.update_of_ne hic, ext'_off]
      intro j hj
      fin_cases j
      · exact hic hj.symm
      · exact hit hj.symm

lemma ctrl_mulVec_apply {c t : β} (h : c ≠ t) (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ)
    (ψ : Bits β → ℂ) (f : Bits β) :
    (onWires (pairWires c t) (ctrlMat M) *ᵥ ψ) f =
      ∑ b : ZMod 2, M (f c) (f t) b * ψ (Function.update f t b) := by
  rw [onWires_eq_lift, lift_mulVec (pair_injective h), sum_bits2]
  have e : ∀ a b : ZMod 2, ctrlMat M (f ∘ pairWires c t) ![a, b] * ψ (ext' (pairWires c t) ![a, b] f)
      = if f c = a then M (f c) (f t) b * ψ (Function.update f t b) else 0 := by
    intro a b
    have e0 : (f ∘ pairWires c t) 0 = f c := rfl
    have e1 : (f ∘ pairWires c t) 1 = f t := rfl
    have e2 : (![a, b] : Fin 2 → ZMod 2) 0 = a := rfl
    have e3 : (![a, b] : Fin 2 → ZMod 2) 1 = b := rfl
    simp only [ctrlMat, e0, e1, e2, e3, ext'_two h]
    split_ifs with ha
    · rw [← ha, Function.update_eq_self]
    · simp
  simp_rw [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

end act

/-! ### the matrices -/

noncomputable def Xm : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b + 1 then 1 else 0

noncomputable def Vm : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

lemma sum_z2 (F : ZMod 2 → ℂ) : ∑ a, F a = F 0 + F 1 := Fin.sum_univ_two F

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma star_half_p : (starRingEnd ℂ) ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
  rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]; ring

lemma star_half_m : (starRingEnd ℂ) ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 := by
  rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]; ring

lemma Vm_H : Vmᴴ = fun a b => if a = b then (1 - Complex.I) / 2 else (1 + Complex.I) / 2 := by
  ext a b
  simp only [conjTranspose_apply, Vm, eq_comm (a := b)]
  split_ifs
  · exact star_half_p
  · exact star_half_m

lemma z2_10 : ((1 : ZMod 2) = 0) = False := by simp
lemma z2_01 : ((0 : ZMod 2) = 1) = False := by simp
lemma z2_11 : ((1 : ZMod 2) + 1) = 0 := by decide

lemma Vm_mul_Vm : Vm * Vm = Xm := by
  ext a b
  rw [mul_apply, sum_z2]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp only [Vm, Xm, z2_10, z2_01, z2_11, zero_add, if_true, if_false] <;>
    (ring_nf; try simp only [Complex.I_sq]) <;> ring

lemma Vm_unitary : Vmᴴ * Vm = 1 := by
  ext a b
  rw [mul_apply, sum_z2, Vm_H]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp only [Vm, Matrix.one_apply, z2_10, z2_01, if_true, if_false] <;>
    (ring_nf; try simp only [Complex.I_sq]) <;> ring

lemma Vm_unitary' : Vm * Vmᴴ = 1 := mul_eq_one_comm.1 Vm_unitary

lemma Xm_unitary : Xmᴴ * Xm = 1 := by
  ext a b
  rw [mul_apply, sum_z2]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [Xm, Matrix.one_apply, z2_11]

noncomputable def ctl (W : Matrix (ZMod 2) (ZMod 2) ℂ) : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun c => if c = 1 then W else 1

lemma ctl_unitary (W : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Wᴴ * W = 1) (c : ZMod 2) :
    (ctl W c)ᴴ * ctl W c = 1 := by
  unfold ctl
  split_ifs
  · exact h
  · simp

noncomputable def uX : Matrix.unitaryGroup (Bits (Fin 1)) ℂ :=
  ⟨oneMat Xm, oneMat_unitary _ Xm_unitary⟩

noncomputable def uCtl (W : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Wᴴ * W = 1) :
    Matrix.unitaryGroup (Bits (Fin 2)) ℂ :=
  ⟨ctrlMat (ctl W), ctrlMat_unitary _ (ctl_unitary W h)⟩

noncomputable def uCX : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := uCtl Xm Xm_unitary
noncomputable def uCV : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := uCtl Vm Vm_unitary
noncomputable def uCVd : Matrix.unitaryGroup (Bits (Fin 2)) ℂ :=
  uCtl Vmᴴ (by rw [conjTranspose_conjTranspose]; exact Vm_unitary')

/-- The three-matrix identity behind the five-gate decomposition of the Toffoli gate. -/
lemma toff_mat (a b : ZMod 2) :
    ctl Vm a * ctl Vmᴴ (a + b) * ctl Vm b = ctl Xm (a * b) := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [ctl, z2_11, Vm_unitary, Vm_unitary', Vm_mul_Vm]

/-! ### Hadamard -/

lemma had_star (n : ℕ) : (hadamard (Fin n))ᴴ = hadamard (Fin n) := by
  ext x y
  have hs : ∀ z : ZMod 2, (starRingEnd ℂ) (sgn z) = sgn z := by
    intro z; simp [sgn]
  simp only [conjTranspose_apply, hadamard, star_mul', star_inv₀, star_pow]
  rw [dotProduct_comm y x]
  have h2 : star ((Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have h3 : star (sgn (x ⬝ᵥ y)) = sgn (x ⬝ᵥ y) := hs _
  rw [h2, h3]

lemma had_mul_had (n : ℕ) : hadamard (Fin n) * hadamard (Fin n) = 1 := by
  ext x y
  rw [mul_apply]
  have e : ∀ z : Bits (Fin n), hadamard (Fin n) x z * hadamard (Fin n) z y =
      ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * sgn ((x + y) ⬝ᵥ z) := by
    intro z
    simp only [hadamard, Fintype.card_fin]
    rw [add_dotProduct, sgn_add, dotProduct_comm z y]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, char_sum]
  have h2 : x + y = 0 ↔ x = y := by
    constructor
    · intro h; funext j; exact (zmod2_add_eq_zero _ _).1 (congrFun h j)
    · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j)
  have hr : (Real.sqrt 2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) ^ n = 2 ^ n := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  rw [Matrix.one_apply]
  by_cases h : x = y
  · rw [if_pos (h2.2 h), if_pos h, ← mul_inv, hr, inv_mul_cancel₀]
    exact pow_ne_zero _ two_ne_zero
  · rw [if_neg (fun c => h (h2.1 c)), if_neg h, mul_zero]

noncomputable def uH : Matrix.unitaryGroup (Bits (Fin 1)) ℂ :=
  ⟨hadamard (Fin 1), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, had_star, had_mul_had]⟩

noncomputable def h1 (a b : ZMod 2) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * sgn (a * b)

lemma uH_apply (x y : Bits (Fin 1)) : (uH : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ) x y = h1 (x 0) (y 0) := by
  show hadamard (Fin 1) x y = _
  simp [hadamard, h1, dotProduct]

section hlayer

variable {β : Type} [Fintype β] [DecidableEq β] {κ : Type} {inLen outLen : κ → ℕ}

lemma had_one_apply (orc : OracleAssign κ inLen outLen) (t : β) (ψ : Bits β → ℂ) (f : Bits β) :
    ((Gate.one t uH : Gate β κ inLen outLen).mat orc *ᵥ ψ) f =
      ∑ a : ZMod 2, h1 (f t) a * ψ (Function.update f t a) := by
  have e : (uH : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ) = oneMat (fun a b => h1 a b) := by
    ext x y; rw [uH_apply]; rfl
  show (onWires (fun _ : Fin 1 => t) (uH : Matrix _ _ ℂ) *ᵥ ψ) f = _
  rw [e]
  exact one_mulVec_apply t (fun a b => h1 a b) ψ f

open Classical in
/-- Product of one-qubit Hadamards over a duplicate-free list of wires. -/
lemma had_list (orc : OracleAssign κ inLen outLen) {d : ℕ} (w : Fin d → β) (hw : Function.Injective w)
    (L : List (Fin d)) (hL : L.Nodup) (ψ : Bits β → ℂ) (f : Bits β) :
    (circMat orc (L.map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) *ᵥ ψ) f =
      ∑ y : Bits β, if (∀ i, (∀ j ∈ L, w j ≠ i) → f i = y i)
        then (∏ j ∈ L.toFinset, h1 (f (w j)) (y (w j))) * ψ y else 0 := by
  induction L using List.reverseRecOn generalizing f with
  | nil =>
    simp only [List.map_nil, circMat_nil, one_mulVec, List.toFinset_nil, Finset.prod_empty, one_mul]
    rw [Finset.sum_eq_single f]
    · simp
    · intro y _ hy
      rw [if_neg]
      intro h
      exact hy (funext fun i => (h i (by simp)).symm)
    · simp
  | append_singleton L a ih =>
    have haL : a ∉ L := by
      intro h
      rw [List.nodup_append] at hL
      exact hL.2.2 a h a (by simp) rfl
    have hL' : L.Nodup := (List.nodup_append.1 hL).1
    rw [List.map_append, circMat_append, ← mulVec_mulVec]
    have e1 : circMat orc ([a].map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) =
        (Gate.one (w a) uH : Gate β κ inLen outLen).mat orc := by
      simp [circMat]
    rw [e1, had_one_apply]
    simp_rw [ih hL', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∀ b : ZMod 2, (∏ j ∈ L.toFinset, h1 (Function.update f (w a) b (w j)) (y (w j))) =
        ∏ j ∈ L.toFinset, h1 (f (w j)) (y (w j)) := by
      intro b
      refine Finset.prod_congr rfl fun j hj => ?_
      have : w j ≠ w a := fun h => haL (hw h ▸ List.mem_toFinset.1 hj)
      rw [Function.update_of_ne this]
    have hcond : ∀ b : ZMod 2, (∀ i, (∀ j ∈ L, w j ≠ i) → Function.update f (w a) b i = y i) ↔
        (b = y (w a) ∧ ∀ i, (∀ j ∈ L ++ [a], w j ≠ i) → f i = y i) := by
      intro b
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h (w a) (fun j hj he => haL (hw he ▸ hj))
          rwa [Function.update_self] at this
        · have hia : i ≠ w a := fun he => hi a (by simp) he.symm
          have := h i (fun j hj => hi j (by simp [hj]))
          rwa [Function.update_of_ne hia] at this
      · rintro ⟨hb, h⟩ i hi
        by_cases hia : i = w a
        · subst hia; rw [Function.update_self, hb]
        · rw [Function.update_of_ne hia]
          refine h i (fun j hj => ?_)
          rcases List.mem_append.1 hj with hj | hj
          · exact hi j hj
          · rw [List.mem_singleton.1 hj]; exact Ne.symm hia
    simp_rw [hprod, hcond]
    have hfin : (L ++ [a]).toFinset = insert a L.toFinset := by
      ext x; simp [or_comm]
    rw [hfin, Finset.prod_insert (by simpa using haL)]
    simp only [ite_and, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (y (w a))]
    simp only [Finset.mem_univ, if_true]
    split_ifs
    · ring
    · rfl

lemma sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- A layer of Hadamards on the wires `w` is `H^{⊗d}` on them. -/
lemma had_layer (orc : OracleAssign κ inLen outLen) {d : ℕ} (w : Fin d → β) (hw : Function.Injective w) :
    circMat orc ((List.finRange d).map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) =
      onWires w (hadamard (Fin d)) := by
  classical
  refine Matrix.ext_iff_mulVec.2 fun ψ => funext fun f => ?_
  rw [had_list orc w hw _ (List.nodup_finRange d)]
  simp only [mulVec, dotProduct, onWires, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine if_congr ?_ ?_ rfl
  · simp
  · have : (List.finRange d).toFinset = Finset.univ := by ext; simp
    rw [this]
    congr 1
    unfold h1 hadamard
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
    simp only [dotProduct, Function.comp, sgn_sum]

end hlayer

end QubitTracking.Dev.Q713D
end

section
/-! Reversible classical circuits from one- and two-qubit gates, and a circuit computing the dual
secret key (in particular the inverse of the change of basis). -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

abbrev CG (ι : Type) : Type := Gate ι Empty Empty.elim Empty.elim

noncomputable abbrev noOrc : OracleAssign Empty Empty.elim Empty.elim := fun e => e.elim

/-- Classical reversible operations. -/
inductive COp (ι : Type) : Type
  | x (t : ι)
  | cnot (c t : ι)
  | toff (a b t : ι)

namespace COp

variable {ι ι' : Type}

def target : COp ι → ι
  | x t => t
  | cnot _ t => t
  | toff _ _ t => t

def val (b : Bits ι) : COp ι → ZMod 2
  | x _ => 1
  | cnot c _ => b c
  | toff a a' _ => b a * b a'

def Ctl : COp ι → ι → Prop
  | x _, _ => False
  | cnot c _, w => w = c
  | toff a b _, w => w = a ∨ w = b

def Valid (o : COp ι) : Prop := ¬ o.Ctl o.target

def map (e : ι → ι') : COp ι → COp ι'
  | x t => x (e t)
  | cnot c t => cnot (e c) (e t)
  | toff a b t => toff (e a) (e b) (e t)

variable [DecidableEq ι]

def act (o : COp ι) (b : Bits ι) : Bits ι := Function.update b o.target (b o.target + o.val b)

noncomputable def gates : COp ι → List (CG ι)
  | x t => [.one t uX]
  | cnot c t => [.two c t uCX]
  | toff a b t =>
      if a = b then [.two a t uCX]
      else [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV]

lemma length_gates (o : COp ι) : o.gates.length ≤ 5 := by
  cases o with
  | x t => simp [gates]
  | cnot c t => simp [gates]
  | toff a b t =>
    simp only [gates]
    split_ifs <;> simp

lemma val_congr (o : COp ι) (b b' : Bits ι) (h : ∀ w, o.Ctl w → b w = b' w) : o.val b = o.val b' := by
  cases o with
  | x t => rfl
  | cnot c t => exact h c rfl
  | toff a a' t =>
    show b a * b a' = b' a * b' a'
    rw [h a (Or.inl rfl), h a' (Or.inr rfl)]

lemma val_act (o : COp ι) (h : o.Valid) (b : Bits ι) : o.val (o.act b) = o.val b := by
  refine val_congr _ _ _ (fun w hw => ?_)
  unfold act
  rw [Function.update_of_ne]
  rintro rfl
  exact h hw

lemma act_act (o : COp ι) (h : o.Valid) (b : Bits ι) : o.act (o.act b) = b := by
  have hv := val_act o h b
  funext w
  by_cases hw : w = o.target
  · subst hw
    unfold act at hv ⊢
    rw [Function.update_self, hv, Function.update_self, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · unfold act
    rw [Function.update_of_ne hw, Function.update_of_ne hw]

lemma wf_gates (o : COp ι) (h : o.Valid) : ∀ g ∈ o.gates, g.WellFormed := by
  cases o with
  | x t => simp [gates, Gate.WellFormed]
  | cnot c t =>
    have : c ≠ t := fun e => h (by simp [Ctl, target, e])
    simp [gates, Gate.WellFormed, this]
  | toff a b t =>
    have ha : a ≠ t := fun e => h (by simp [Ctl, target, e])
    have hb : b ≠ t := fun e => h (by simp [Ctl, target, e])
    by_cases hab : a = b
    · subst hab
      simp [gates, Gate.WellFormed, ha]
    · simp [gates, hab, Gate.WellFormed, ha, hb]

lemma gates_map [DecidableEq ι'] (e : ι → ι') (he : Function.Injective e) (o : COp ι) :
    (o.map e).gates = o.gates.map (Gate.map e) := by
  cases o with
  | x t => rfl
  | cnot c t => rfl
  | toff a b t =>
    simp only [map, gates, he.eq_iff]
    split_ifs <;> rfl

variable [Fintype ι]

lemma ctl2_apply (c t : ι) (h : c ≠ t) (W : Matrix (ZMod 2) (ZMod 2) ℂ) (hW : Wᴴ * W = 1)
    (ψ : Bits ι → ℂ) (f : Bits ι) :
    ((Gate.two c t (uCtl W hW) : CG ι).mat noOrc *ᵥ ψ) f =
      ∑ y : ZMod 2, ctl W (f c) (f t) y * ψ (Function.update f t y) :=
  ctrl_mulVec_apply h (ctl W) ψ f

lemma Xsum (z : ZMod 2) (F : ZMod 2 → ℂ) : ∑ y : ZMod 2, Xm z y * F y = F (z + 1) := by
  rw [sum_z2]
  rcases z2_cases z with rfl | rfl <;> simp [Xm, z2_11]

lemma cnot_apply (c t : ι) (h : c ≠ t) (ψ : Bits ι → ℂ) (f : Bits ι) :
    ((Gate.two c t uCX : CG ι).mat noOrc *ᵥ ψ) f = ψ (Function.update f t (f t + f c)) := by
  unfold uCX
  rw [ctl2_apply c t h]
  unfold ctl
  rcases z2_cases (f c) with h0 | h0
  · rw [h0]
    simp only [z2_01, if_false, add_zero, Function.update_eq_self]
    rw [sum_z2]
    have hu : Function.update f t (f t) = f := Function.update_eq_self t f
    rcases z2_cases (f t) with h1 | h1 <;> rw [h1] at hu ⊢ <;>
      simp [Matrix.one_apply, hu]
  · rw [h0]
    simp only [if_true]
    rw [Xsum]

lemma toff_five (a b t : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ψ : Bits ι → ℂ) (f : Bits ι) :
    (Q713BCore.run (fun g : CG ι => g.mat noOrc)
      [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV] ψ) f =
      ψ (Function.update f t (f t + f a * f b)) := by
  simp only [Q713BCore.run_cons, Q713BCore.run_nil]
  set ψ1 := (Gate.two b t uCV : CG ι).mat noOrc *ᵥ ψ with h1
  set ψ2 := (Gate.two a b uCX : CG ι).mat noOrc *ᵥ ψ1 with h2
  set ψ3 := (Gate.two b t uCVd : CG ι).mat noOrc *ᵥ ψ2 with h3
  set ψ4 := (Gate.two a b uCX : CG ι).mat noOrc *ᵥ ψ3 with h4
  have e1 : ∀ g : Bits ι, ψ1 g = ∑ w, ctl Vm (g b) (g t) w * ψ (Function.update g t w) :=
    fun g => ctl2_apply b t hbt Vm Vm_unitary ψ g
  have e2 : ∀ g : Bits ι, ψ2 g = ψ1 (Function.update g b (g b + g a)) :=
    fun g => cnot_apply a b hab ψ1 g
  have e3 : ∀ g : Bits ι, ψ3 g = ∑ z, ctl Vmᴴ (g b) (g t) z * ψ2 (Function.update g t z) :=
    fun g => ctl2_apply b t hbt Vmᴴ _ ψ2 g
  have e4 : ∀ g : Bits ι, ψ4 g = ψ3 (Function.update g b (g b + g a)) :=
    fun g => cnot_apply a b hab ψ3 g
  have htb : t ≠ b := fun e => hbt e.symm
  have hta : t ≠ a := fun e => hat e.symm
  have key : ∀ y : ZMod 2, ψ4 (Function.update f t y) =
      ∑ z, ctl Vmᴴ (f a + f b) y z * ∑ w, ctl Vm (f b) z w * ψ (Function.update f t w) := by
    intro y
    rw [e4, e3]
    have hb1 : Function.update f t y b + Function.update f t y a = f a + f b := by
      rw [Function.update_of_ne hbt, Function.update_of_ne hat, add_comm]
    rw [hb1]
    set g := Function.update (Function.update f t y) b (f a + f b) with hg
    have gb : g b = f a + f b := by rw [hg, Function.update_self]
    have gt : g t = y := by rw [hg, Function.update_of_ne htb, Function.update_self]
    rw [gb, gt]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [e2]
    have hg' : Function.update (Function.update g t z) b
        (Function.update g t z b + Function.update g t z a) = Function.update f t z := by
      rw [Function.update_of_ne hbt, Function.update_of_ne hat, gb]
      have ga : g a = f a := by
        rw [hg, Function.update_of_ne hab, Function.update_of_ne hat]
      have : f a + f b + f a = f b := by
        rw [add_comm (f a) (f b), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [ga, this]
      funext i
      by_cases hib : i = b
      · subst hib
        rw [Function.update_self, Function.update_of_ne hbt]
      · rw [Function.update_of_ne hib]
        by_cases hit : i = t
        · subst hit; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hit, Function.update_of_ne hit, hg,
            Function.update_of_ne hib, Function.update_of_ne hit]
    rw [hg', e1]
    have u1 : Function.update f t z b = f b := Function.update_of_ne hbt _ _
    have u2 : Function.update f t z t = z := Function.update_self _ _ _
    rw [u1, u2]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Function.update_idem]
  have e5 : ((Gate.two a t uCV : CG ι).mat noOrc *ᵥ ψ4) f =
      ∑ y, ctl Vm (f a) (f t) y * ψ4 (Function.update f t y) := ctl2_apply a t hat Vm Vm_unitary ψ4 f
  rw [e5]
  simp_rw [key]
  have hm : ∀ w, (ctl Vm (f a) * ctl Vmᴴ (f a + f b) * ctl Vm (f b)) (f t) w =
      ctl Xm (f a * f b) (f t) w := fun w => by rw [toff_mat]
  have expand : ∑ y, ctl Vm (f a) (f t) y *
        ∑ z, ctl Vmᴴ (f a + f b) y z * ∑ w, ctl Vm (f b) z w * ψ (Function.update f t w) =
      ∑ w, (ctl Vm (f a) * ctl Vmᴴ (f a + f b) * ctl Vm (f b)) (f t) w * ψ (Function.update f t w) := by
    simp only [mul_apply, sum_z2]
    ring
  rw [expand]
  simp_rw [hm]
  unfold ctl
  rcases z2_cases (f a * f b) with h0 | h0
  · rw [h0]
    simp only [z2_01, if_false, add_zero, Function.update_eq_self]
    rw [sum_z2]
    have hu : Function.update f t (f t) = f := Function.update_eq_self t f
    rcases z2_cases (f t) with h1 | h1 <;> rw [h1] at hu ⊢ <;>
      simp [Matrix.one_apply, hu]
  · rw [h0]
    simp only [if_true]
    rw [Xsum]

lemma run_gates (o : COp ι) (h : o.Valid) (ψ : Bits ι → ℂ) :
    Q713BCore.run (fun g : CG ι => g.mat noOrc) o.gates ψ = fun f => ψ (o.act f) := by
  funext f
  cases o with
  | x t =>
    show ((Gate.one t uX : CG ι).mat noOrc *ᵥ ψ) f = ψ (Function.update f t (f t + 1))
    show (onWires (fun _ : Fin 1 => t) (oneMat Xm) *ᵥ ψ) f = _
    rw [one_mulVec_apply, Xsum]
  | cnot c t =>
    have hct : c ≠ t := fun e => h (by simp [Ctl, target, e])
    exact cnot_apply c t hct ψ f
  | toff a b t =>
    have ha : a ≠ t := fun e => h (by simp [Ctl, target, e])
    have hb : b ≠ t := fun e => h (by simp [Ctl, target, e])
    by_cases hab : a = b
    · subst hab
      have : (COp.toff a a t).gates = [.two a t uCX] := by simp [gates]
      rw [this]
      show ((Gate.two a t uCX : CG ι).mat noOrc *ᵥ ψ) f = _
      rw [cnot_apply a t ha]
      have : f a * f a = f a := by
        rcases z2_cases (f a) with h | h <;> simp [h]
      show _ = ψ (Function.update f t (f t + f a * f a))
      rw [this]
    · have : (COp.toff a b t).gates =
          [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV] := by
        simp [gates, hab]
      rw [this, toff_five a b t hab ha hb]
      rfl

end COp

section exec

variable {ι : Type} [DecidableEq ι]

def exec (L : List (COp ι)) (b : Bits ι) : Bits ι := L.foldl (fun b o => o.act b) b

lemma exec_append (L L' : List (COp ι)) (b : Bits ι) : exec (L ++ L') b = exec L' (exec L b) := by
  simp [exec, List.foldl_append]

noncomputable def gatesOf (L : List (COp ι)) : List (CG ι) := L.flatMap COp.gates

variable [Fintype ι]

lemma run_gatesOf (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (ψ : Bits ι → ℂ) :
    Q713BCore.run (fun g : CG ι => g.mat noOrc) (gatesOf L) ψ =
      fun f => ψ (L.foldr (fun o b => o.act b) f) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons o L ih =>
    have : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
    rw [this, Q713BCore.run_append, COp.run_gates o (h o (by simp)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

lemma foldr_eq_iff (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (f a : Bits ι) :
    L.foldr (fun o b => o.act b) f = a ↔ f = exec L a := by
  induction L generalizing a with
  | nil => rfl
  | cons o L ih =>
    have ho := h o (by simp)
    have key : o.act (L.foldr (fun o b => o.act b) f) = a ↔
        L.foldr (fun o b => o.act b) f = o.act a := by
      constructor
      · intro e; rw [← e, COp.act_act o ho]
      · intro e; rw [e, COp.act_act o ho]
    rw [List.foldr_cons, key, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

omit [Fintype ι] in
lemma exec_sum (L : List (COp ι)) (h : ∀ o ∈ L, ∀ o' ∈ L, ¬ o'.Ctl o.target) (b : Bits ι) :
    exec L b = fun w => b w + (L.map fun o => if o.target = w then o.val b else 0).sum := by
  induction L generalizing b with
  | nil => funext w; simp [exec]
  | cons o L ih =>
    have e : exec (o :: L) b = exec L (o.act b) := rfl
    rw [e, ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    have hv : ∀ o' ∈ L, o'.val (o.act b) = o'.val b := by
      intro o' ho'
      refine COp.val_congr _ _ _ (fun w hw => ?_)
      unfold COp.act
      rw [Function.update_of_ne]
      rintro rfl
      exact h o (by simp) o' (List.mem_cons_of_mem _ ho') hw
    funext w
    have hs : (L.map fun o' => if o'.target = w then o'.val (o.act b) else 0) =
        (L.map fun o' => if o'.target = w then o'.val b else 0) :=
      List.map_congr_left fun o' ho' => by rw [hv o' ho']
    rw [hs, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    unfold COp.act
    by_cases hw : o.target = w
    · subst hw; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne (Ne.symm hw), if_neg hw, add_zero]

end exec

/-! ### the inversion circuit -/

section inv

lemma sum_map_finRange {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [Fin.sum_univ_def]

lemma sum_map_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma length_flatMap_finRange_le {α : Type} {n : ℕ} (g : Fin n → List α) (c : ℕ)
    (h : ∀ i, (g i).length ≤ c) : ((List.finRange n).flatMap g).length ≤ n * c := by
  have : ∀ l : List (Fin n), (l.flatMap g).length ≤ l.length * c := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact add_le_add ih (h a)
  simpa using this (List.finRange n)

abbrev SK (d : ℕ) : Type := (Fin d × Fin d) ⊕ Fin d ⊕ Fin d

abbrev Reg (d : ℕ) : Type := Bool × Fin (d * d + 1) × Fin d × Fin d

abbrev AW (K d : ℕ) : Type := Fin K ⊕ SK d ⊕ Reg d

set_option synthInstance.maxSize 1000 in
instance instDecAW (K d : ℕ) : DecidableEq (AW K d) :=
  inferInstanceAs (DecidableEq (Fin K ⊕ ((Fin d × Fin d) ⊕ Fin d ⊕ Fin d) ⊕
    (Bool × Fin (d * d + 1) × Fin d × Fin d)))

set_option synthInstance.maxSize 1000 in
instance instFinAW (K d : ℕ) : Fintype (AW K d) :=
  inferInstanceAs (Fintype (Fin K ⊕ ((Fin d × Fin d) ⊕ Fin d ⊕ Fin d) ⊕
    (Bool × Fin (d * d + 1) × Fin d × Fin d)))

variable {K d : ℕ}

abbrev Pw (t : Fin (d * d + 1)) (i j : Fin d) : AW K d := .inr (.inr (false, t, i, j))
abbrev Qw (t : Fin (d * d + 1)) (i j : Fin d) : AW K d := .inr (.inr (true, t, i, j))
abbrev Uw (i j : Fin d) : AW K d := .inr (.inl (.inl (i, j)))
abbrev uw (i : Fin d) : AW K d := .inr (.inl (.inr (.inl i)))
abbrev vw (i : Fin d) : AW K d := .inr (.inl (.inr (.inr i)))

def mulOps (X Y T : Fin d → Fin d → AW K d) : List (COp (AW K d)) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.finRange d).map fun k => .toff (X i k) (Y k j) (T i j)

def copyOps (X T : Fin d → Fin d → AW K d) : List (COp (AW K d)) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map fun j => .cnot (X i j) (T i j)

def initOps : List (COp (AW K d)) :=
  (List.finRange d).map fun i => .x (Pw 0 i i)

def stepOps (e : ℕ) (t : Fin (d * d)) : List (COp (AW K d)) :=
  mulOps (Pw t.castSucc) (Pw t.castSucc) (Qw t.castSucc) ++
    (if (e / 2 ^ (d * d - (t.val + 1))) % 2 = 1 then mulOps (Qw t.castSucc) Uw (Pw t.succ)
      else copyOps (Qw t.castSucc) (Pw t.succ))

def mainOps (e : ℕ) : List (COp (AW K d)) := (List.finRange (d * d)).flatMap (stepOps e)

def outOps (out : SK d → Fin K) (π : Fin d → Fin d) : List (COp (AW K d)) :=
  ((List.finRange d).flatMap fun i => (List.finRange d).map fun j =>
      .cnot (Pw (Fin.last _) (π j) i) (.inl (out (.inl (i, j))))) ++
    ((List.finRange d).map fun i => .cnot (vw i) (.inl (out (.inr (.inl i))))) ++
    ((List.finRange d).map fun i => .cnot (uw i) (.inl (out (.inr (.inr i)))))

def invOps (out : SK d → Fin K) (π : Fin d → Fin d) (e : ℕ) : List (COp (AW K d)) :=
  initOps ++ mainOps e ++ outOps out π

lemma mulOps_valid (X Y T : Fin d → Fin d → AW K d) (hX : ∀ a b i j, X a b ≠ T i j)
    (hY : ∀ a b i j, Y a b ≠ T i j) : ∀ o ∈ mulOps X Y T, o.Valid := by
  intro o ho
  simp only [mulOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
  obtain ⟨i, j, k, rfl⟩ := ho
  simp only [COp.Valid, COp.Ctl, COp.target, not_or]
  exact ⟨fun h => hX _ _ _ _ h.symm, fun h => hY _ _ _ _ h.symm⟩

lemma copyOps_valid (X T : Fin d → Fin d → AW K d) (hX : ∀ a b i j, X a b ≠ T i j) :
    ∀ o ∈ copyOps X T, o.Valid := by
  intro o ho
  simp only [copyOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
  obtain ⟨i, j, rfl⟩ := ho
  simp only [COp.Valid, COp.Ctl, COp.target]
  exact fun h => hX _ _ _ _ h.symm

lemma invOps_valid (out : SK d → Fin K) (π : Fin d → Fin d) (e : ℕ) :
    ∀ o ∈ invOps out π e, o.Valid := by
  intro o ho
  simp only [invOps, List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · simp only [initOps, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, rfl⟩ := ho
    simp [COp.Valid, COp.Ctl]
  · simp only [mainOps, List.mem_flatMap, List.mem_finRange, true_and] at ho
    obtain ⟨t, ho⟩ := ho
    simp only [stepOps, List.mem_append] at ho
    rcases ho with ho | ho
    · exact mulOps_valid _ _ _ (by simp) (by simp) o ho
    · split_ifs at ho
      · exact mulOps_valid _ _ _ (by simp) (by simp) o ho
      · exact copyOps_valid _ _ (by simp) o ho
  · simp only [outOps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at ho
    rcases ho with (⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> simp [COp.Valid, COp.Ctl, COp.target]

lemma mulOps_length (X Y T : Fin d → Fin d → AW K d) : (mulOps X Y T).length ≤ d * (d * d) :=
  length_flatMap_finRange_le _ _ fun _ => length_flatMap_finRange_le _ _ fun _ => by simp

lemma copyOps_length (X T : Fin d → Fin d → AW K d) : (copyOps X T).length ≤ d * d :=
  length_flatMap_finRange_le _ _ fun _ => by simp

lemma invOps_length (out : SK d → Fin K) (π : Fin d → Fin d) (e : ℕ) :
    (invOps out π e).length ≤ d + (d * d) * (2 * (d * (d * d))) + (d * d + d + d) := by
  have h1 : (initOps : List (COp (AW K d))).length = d := by simp [initOps]
  have h2 : (mainOps e : List (COp (AW K d))).length ≤ (d * d) * (2 * (d * (d * d))) := by
    refine length_flatMap_finRange_le _ _ fun t => ?_
    rw [stepOps, List.length_append, two_mul]
    refine add_le_add (mulOps_length _ _ _) ?_
    split_ifs
    · exact mulOps_length _ _ _
    · refine (copyOps_length _ _).trans ?_
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · exact Nat.le_mul_of_pos_left _ h
  have h3 : (outOps out π).length ≤ d * d + d + d := by
    simp only [outOps, List.length_append, List.length_map, List.length_finRange]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    exact length_flatMap_finRange_le _ _ fun _ => by simp
  rw [invOps, List.length_append, List.length_append, h1]
  exact add_le_add (add_le_add le_rfl h2) h3

lemma exec_mulOps (X Y T : Fin d → Fin d → AW K d) (hX : ∀ a b i j, X a b ≠ T i j)
    (hY : ∀ a b i j, Y a b ≠ T i j) (b : Bits (AW K d)) :
    exec (mulOps X Y T) b = fun w => b w + ∑ i, ∑ j,
      if T i j = w then ∑ k, b (X i k) * b (Y k j) else 0 := by
  rw [exec_sum]
  · funext w
    unfold mulOps
    rw [sum_map_flatMap, sum_map_finRange]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_map_flatMap, sum_map_finRange]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map, sum_map_finRange]
    simp only [Function.comp, COp.target, COp.val]
    by_cases h : T i j = w
    · simp [h]
    · simp [h]
  · intro o ho o' ho'
    simp only [mulOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho ho'
    obtain ⟨i, j, k, rfl⟩ := ho
    obtain ⟨i', j', k', rfl⟩ := ho'
    simp only [COp.Ctl, COp.target, not_or]
    exact ⟨fun h => hX _ _ _ _ h.symm, fun h => hY _ _ _ _ h.symm⟩

lemma exec_copyOps (X T : Fin d → Fin d → AW K d) (hX : ∀ a b i j, X a b ≠ T i j)
    (b : Bits (AW K d)) :
    exec (copyOps X T) b = fun w => b w + ∑ i, ∑ j, if T i j = w then b (X i j) else 0 := by
  rw [exec_sum]
  · funext w
    unfold copyOps
    rw [sum_map_flatMap, sum_map_finRange]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map, sum_map_finRange]
    rfl
  · intro o ho o' ho'
    simp only [copyOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho ho'
    obtain ⟨i, j, rfl⟩ := ho
    obtain ⟨i', j', rfl⟩ := ho'
    simp only [COp.Ctl, COp.target]
    exact fun h => hX _ _ _ _ h.symm

abbrev Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) (ZMod 2)

/-- The ancilla contents during the computation. -/
def St (sk : SK d → ZMod 2) (M N : Fin (d * d + 1) → Mat d) : Bits (AW K d)
  | .inl _ => 0
  | .inr (.inl s) => sk s
  | .inr (.inr (false, t, i, j)) => M t i j
  | .inr (.inr (true, t, i, j)) => N t i j

lemma sum_pick (F : Fin d → Fin d → ZMod 2) (i0 j0 : Fin d) (P : Fin d → Fin d → Prop)
    [∀ i j, Decidable (P i j)] (hP : ∀ i j, P i j ↔ (i = i0 ∧ j = j0)) :
    (∑ i, ∑ j, if P i j then F i j else 0) = F i0 j0 := by
  simp_rw [hP, ite_and]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma add_block_P (sk : SK d → ZMod 2) (M N : Fin (d * d + 1) → Mat d) (t : Fin (d * d + 1))
    (V : Mat d) :
    (fun w => (St sk M N : Bits (AW K d)) w + ∑ i, ∑ j, if Pw t i j = w then V i j else 0) =
      St sk (Function.update M t (M t + V)) N := by
  funext w
  have zero : (∀ i j, (Pw t i j : AW K d) ≠ w) →
      (∑ i, ∑ j, if (Pw t i j : AW K d) = w then V i j else 0) = 0 := fun h =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg (h i j)
  rcases w with k | s | ⟨b, s, i0, j0⟩
  · rw [zero (by simp), add_zero]; rfl
  · rw [zero (by simp), add_zero]; rfl
  · cases b
    · by_cases hs : s = t
      · subst hs
        rw [sum_pick V i0 j0 _ (fun i j => by simp)]
        show M s i0 j0 + V i0 j0 = Function.update M s (M s + V) s i0 j0
        rw [Function.update_self]; rfl
      · rw [zero (by simp [Ne.symm hs]), add_zero]
        show M s i0 j0 = Function.update M t (M t + V) s i0 j0
        rw [Function.update_of_ne hs]
    · rw [zero (by simp), add_zero]; rfl

lemma add_block_Q (sk : SK d → ZMod 2) (M N : Fin (d * d + 1) → Mat d) (t : Fin (d * d + 1))
    (V : Mat d) :
    (fun w => (St sk M N : Bits (AW K d)) w + ∑ i, ∑ j, if Qw t i j = w then V i j else 0) =
      St sk M (Function.update N t (N t + V)) := by
  funext w
  have zero : (∀ i j, (Qw t i j : AW K d) ≠ w) →
      (∑ i, ∑ j, if (Qw t i j : AW K d) = w then V i j else 0) = 0 := fun h =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg (h i j)
  rcases w with k | s | ⟨b, s, i0, j0⟩
  · rw [zero (by simp), add_zero]; rfl
  · rw [zero (by simp), add_zero]; rfl
  · cases b
    · rw [zero (by simp), add_zero]; rfl
    · by_cases hs : s = t
      · subst hs
        rw [sum_pick V i0 j0 _ (fun i j => by simp)]
        show N s i0 j0 + V i0 j0 = Function.update N s (N s + V) s i0 j0
        rw [Function.update_self]; rfl
      · rw [zero (by simp [Ne.symm hs]), add_zero]
        show N s i0 j0 = Function.update N t (N t + V) s i0 j0
        rw [Function.update_of_ne hs]

variable (U : Mat d) (u v : Fin d → ZMod 2) (e : ℕ)

def skf : SK d → ZMod 2 := Sum.elim (fun ij => U ij.1 ij.2) (Sum.elim u v)

def pw' (s : ℕ) : Mat d := U ^ (e / 2 ^ (d * d - s))

def Minv (n : ℕ) : Fin (d * d + 1) → Mat d := fun s => if s.val ≤ n then pw' U e s.val else 0

def Ninv (n : ℕ) : Fin (d * d + 1) → Mat d := fun s => if s.val < n then pw' U e s.val * pw' U e s.val else 0

lemma pw'_succ (n : ℕ) (hn : n < d * d) :
    pw' U e (n + 1) = pw' U e n * pw' U e n * U ^ ((e / 2 ^ (d * d - (n + 1))) % 2) := by
  unfold pw'
  have h1 : e / 2 ^ (d * d - n) = (e / 2 ^ (d * d - (n + 1))) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
    omega
  rw [h1, ← pow_add, ← pow_add]
  congr 1
  omega

lemma exec_step (t : Fin (d * d)) :
    exec (stepOps e t) (St (skf U u v) (Minv U e t.val) (Ninv U e t.val) : Bits (AW K d)) =
      St (skf U u v) (Minv U e (t.val + 1)) (Ninv U e (t.val + 1)) := by
  have hMt : Minv U e t.val t.castSucc = pw' U e t.val := by simp [Minv]
  have hNt : Ninv U e t.val t.castSucc = 0 := by simp [Ninv]
  have hN : Function.update (Ninv U e t.val) t.castSucc (pw' U e t.val * pw' U e t.val) =
      Ninv U e (t.val + 1) := by
    funext s
    by_cases hs : s = t.castSucc
    · subst hs
      rw [Function.update_self]
      simp [Ninv]
    · rw [Function.update_of_ne hs]
      have : s.val ≠ t.val := fun h => hs (Fin.ext (by simpa using h))
      have : s.val < t.val + 1 ↔ s.val < t.val := by omega
      simp [Ninv, this]
  have hM : Function.update (Minv U e t.val) t.succ (pw' U e (t.val + 1)) = Minv U e (t.val + 1) := by
    funext s
    by_cases hs : s = t.succ
    · subst hs
      rw [Function.update_self]
      simp [Minv]
    · rw [Function.update_of_ne hs]
      have : s.val ≠ t.val + 1 := fun h => hs (Fin.ext (by simpa using h))
      have : s.val ≤ t.val + 1 ↔ s.val ≤ t.val := by omega
      simp [Minv, this]
  have hMsucc : Minv U e t.val t.succ = 0 := by simp [Minv]
  unfold stepOps
  rw [exec_append]
  have s1 : exec (mulOps (Pw t.castSucc) (Pw t.castSucc) (Qw t.castSucc))
      (St (skf U u v) (Minv U e t.val) (Ninv U e t.val) : Bits (AW K d)) =
      St (skf U u v) (Minv U e t.val) (Ninv U e (t.val + 1)) := by
    rw [exec_mulOps _ _ _ (by simp) (by simp)]
    have hV : ∀ i j, (∑ k, (St (skf U u v) (Minv U e t.val) (Ninv U e t.val) : Bits (AW K d))
          (Pw t.castSucc i k) *
        (St (skf U u v) (Minv U e t.val) (Ninv U e t.val) : Bits (AW K d)) (Pw t.castSucc k j)) =
        (pw' U e t.val * pw' U e t.val) i j := by
      intro i j
      rw [mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      show Minv U e t.val t.castSucc i k * Minv U e t.val t.castSucc k j = _
      rw [hMt]
    simp_rw [hV]
    rw [add_block_Q, hNt, zero_add, hN]
  rw [s1]
  have hNN : Ninv U e (t.val + 1) t.castSucc = pw' U e t.val * pw' U e t.val := by simp [Ninv]
  have hfin : Minv U e t.val t.succ + pw' U e (t.val + 1) = pw' U e (t.val + 1) := by
    rw [hMsucc, zero_add]
  split_ifs with hb
  · rw [exec_mulOps _ _ _ (by simp) (by simp)]
    have hV : ∀ i j, (∑ k, (St (skf U u v) (Minv U e t.val) (Ninv U e (t.val + 1)) : Bits (AW K d))
          (Qw t.castSucc i k) *
        (St (skf U u v) (Minv U e t.val) (Ninv U e (t.val + 1)) : Bits (AW K d)) (Uw k j)) =
        pw' U e (t.val + 1) i j := by
      intro i j
      rw [pw'_succ U e t.val t.isLt, hb, pow_one, mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      show Ninv U e (t.val + 1) t.castSucc i k * U k j = _
      rw [hNN]
    simp_rw [hV]
    rw [add_block_P, hfin, hM]
  · have hb0 : (e / 2 ^ (d * d - (t.val + 1))) % 2 = 0 := by omega
    rw [exec_copyOps _ _ (by simp)]
    have hV : ∀ i j, (St (skf U u v) (Minv U e t.val) (Ninv U e (t.val + 1)) : Bits (AW K d))
          (Qw t.castSucc i j) = pw' U e (t.val + 1) i j := by
      intro i j
      rw [pw'_succ U e t.val t.isLt, hb0, pow_zero, mul_one]
      show Ninv U e (t.val + 1) t.castSucc i j = _
      rw [hNN]
    simp_rw [hV]
    rw [add_block_P, hfin, hM]

lemma exec_main :
    exec (mainOps e) (St (skf U u v) (Minv U e 0) (Ninv U e 0) : Bits (AW K d)) =
      St (skf U u v) (Minv U e (d * d)) (Ninv U e (d * d)) := by
  have : ∀ n (hn : n ≤ d * d),
      exec (((List.finRange (d * d)).take n).flatMap (stepOps e))
        (St (skf U u v) (Minv U e 0) (Ninv U e 0) : Bits (AW K d)) =
      St (skf U u v) (Minv U e n) (Ninv U e n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < (List.finRange (d * d)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hn', List.flatMap_append, exec_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_finRange]
      exact exec_step U u v e _
  have h := this (d * d) le_rfl
  rwa [List.take_of_length_le (by simp)] at h

lemma exec_init (he : e < 2 ^ (d * d)) :
    exec initOps (St (skf U u v) 0 0 : Bits (AW K d)) = St (skf U u v) (Minv U e 0) (Ninv U e 0) := by
  have hM : Minv U e 0 = Function.update (0 : Fin (d * d + 1) → Mat d) 0 ((0 : Fin (d * d + 1) → Mat d) 0 + 1) := by
    funext s
    by_cases hs : s = 0
    · subst hs
      rw [Function.update_self]
      have : e / 2 ^ (d * d) = 0 := Nat.div_eq_of_lt he
      simp [Minv, pw', this]
    · rw [Function.update_of_ne hs]
      have : ¬ s.val ≤ 0 := by
        have : s.val ≠ 0 := fun h => hs (Fin.ext (by simpa using h))
        omega
      simp [Minv, hs]
  have hN : Ninv U e 0 = 0 := by funext s; simp [Ninv]
  rw [hM, hN, ← add_block_P, exec_sum]
  · funext w
    congr 1
    unfold initOps
    rw [List.map_map, sum_map_finRange]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp, COp.target, COp.val]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq]
      exact if_congr Iff.rfl rfl rfl
    · intro j _ hj
      simp [Matrix.one_apply, Ne.symm hj]
    · simp
  · intro o _ o' ho'
    simp only [initOps, List.mem_map, List.mem_finRange, true_and] at ho'
    obtain ⟨i, rfl⟩ := ho'
    simp [COp.Ctl]

/-- The contents of the output block: the dual secret key. -/
def tgt (π : Fin d → Fin d) : SK d → ZMod 2 :=
  Sum.elim (fun ij => pw' U e (d * d) (π ij.2) ij.1) (Sum.elim v u)

lemma exec_out (out : SK d → Fin K) (hout : Function.Injective out) (π : Fin d → Fin d)
    (M N : Fin (d * d + 1) → Mat d) (hM : M (Fin.last _) = pw' U e (d * d)) :
    let a := exec (outOps out π) (St (skf U u v) M N : Bits (AW K d))
    (∀ s, a (.inl (out s)) = tgt U u v e π s) ∧
      (∀ k, (∀ s, out s ≠ k) → a (.inl k) = 0) := by
  intro a
  have ha : a = fun w => (St (skf U u v) M N : Bits (AW K d)) w +
      ((outOps out π).map fun o => if o.target = w then o.val (St (skf U u v) M N) else 0).sum := by
    refine exec_sum _ (fun o ho o' ho' => ?_) _
    have t : ∃ k, o.target = .inl k := by
      simp only [outOps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at ho
      rcases ho with (⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨k, t⟩ := t
    rw [t]
    simp only [outOps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at ho'
    rcases ho' with (⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> simp [COp.Ctl]
  have hsum : ∀ k : Fin K, a (.inl k) =
      (∑ i, ∑ j, if out (.inl (i, j)) = k then pw' U e (d * d) (π j) i else 0) +
      (∑ i, if out (.inr (.inl i)) = k then v i else 0) +
      (∑ i, if out (.inr (.inr i)) = k then u i else 0) := by
    intro k
    rw [ha]
    show (0 : ZMod 2) + _ = _
    rw [zero_add]
    unfold outOps
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_map_flatMap,
      sum_map_finRange, List.map_map, List.map_map, sum_map_finRange, sum_map_finRange]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.map_map, sum_map_finRange]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp, COp.target, COp.val, Sum.inl.injEq]
      refine if_congr Iff.rfl ?_ rfl
      show M (Fin.last _) (π j) i = _
      rw [hM]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp, COp.target, COp.val, Sum.inl.injEq]
      rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp, COp.target, COp.val, Sum.inl.injEq]
      rfl
  constructor
  · rintro (⟨i0, j0⟩ | i0 | i0)
    · rw [hsum]
      have h1 : (∑ i, ∑ j, if out (.inl (i, j)) = out (.inl (i0, j0)) then pw' U e (d * d) (π j) i else 0)
          = pw' U e (d * d) (π j0) i0 :=
        sum_pick (fun i j => pw' U e (d * d) (π j) i) i0 j0 _ (fun i j => by
          rw [hout.eq_iff]; simp)
      rw [h1]
      simp [hout.eq_iff, tgt]
    · rw [hsum]
      simp [hout.eq_iff, tgt]
    · rw [hsum]
      simp [hout.eq_iff, tgt]
  · intro k hk
    rw [hsum]
    simp [hk]

theorem exec_inv (out : SK d → Fin K) (hout : Function.Injective out) (π : Fin d → Fin d)
    (he : e < 2 ^ (d * d)) :
    let a := exec (invOps out π e) (St (skf U u v) 0 0 : Bits (AW K d))
    (∀ s, a (.inl (out s)) = Sum.elim (fun ij => (U ^ e) (π ij.2) ij.1) (Sum.elim v u) s) ∧
      (∀ k, (∀ s, out s ≠ k) → a (.inl k) = 0) := by
  intro a
  have hp : pw' U e (d * d) = U ^ e := by simp [pw']
  have : a = exec (outOps out π) (St (skf U u v) (Minv U e (d * d)) (Ninv U e (d * d))) := by
    show exec (invOps out π e) _ = _
    unfold invOps
    rw [exec_append, exec_append, exec_init U u v e he, exec_main]
  have h := exec_out U u v e out hout π (Minv U e (d * d)) (Ninv U e (d * d))
    (by simp [Minv])
  rw [this]
  unfold tgt at h
  rw [hp] at h
  exact h

end inv

end QubitTracking.Dev.Q713D
end

section
/-! Reversible circuits for the extractor of Lemma 7.1: compute, act, uncompute. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D

section gen

variable {ι : Type} [DecidableEq ι]

lemma exec_off (L : List (COp ι)) (w : ι) (h : ∀ o ∈ L, o.target ≠ w) (b : Bits ι) :
    exec L b w = b w := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    show exec L (o.act b) w = b w
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    unfold COp.act
    rw [Function.update_of_ne (Ne.symm (h o (by simp)))]

lemma exec_cancel (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (b : Bits ι) :
    exec L.reverse (exec L b) = b := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    have e : exec (o :: L) b = exec L (o.act b) := rfl
    rw [e, List.reverse_cons, exec_append, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact COp.act_act o (h o (by simp)) b

/-- Operations that neither read nor write the wires of `Tg` preserve agreement off `Tg`. -/
lemma exec_agree (L : List (COp ι)) (Tg : ι → Prop)
    (h : ∀ o ∈ L, ¬ Tg o.target ∧ ∀ w, o.Ctl w → ¬ Tg w) (b b' : Bits ι)
    (hb : ∀ w, ¬ Tg w → b w = b' w) : ∀ w, ¬ Tg w → exec L b w = exec L b' w := by
  induction L generalizing b b' with
  | nil => exact hb
  | cons o L ih =>
    refine ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (o.act b) (o.act b') (fun w hw => ?_)
    have ho := h o (by simp)
    have hv : o.val b = o.val b' := COp.val_congr _ _ _ (fun x hx => hb x (ho.2 x hx))
    unfold COp.act
    rw [Function.update_apply, Function.update_apply, hv, hb _ ho.1, hb w hw]

/-- The increment of a circuit whose targets are never read. -/
def delta (D : List (COp ι)) (b : Bits ι) : Bits ι :=
  fun w => (D.map fun o => if o.target = w then o.val b else 0).sum

lemma delta_reverse (D : List (COp ι)) (b : Bits ι) : delta D.reverse b = delta D b := by
  funext w
  unfold delta
  rw [List.map_reverse, List.sum_reverse]

lemma delta_off (D : List (COp ι)) (b : Bits ι) (w : ι) (h : ∀ o ∈ D, o.target ≠ w) :
    delta D b w = 0 := by
  unfold delta
  refine List.sum_eq_zero (fun x hx => ?_)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
  rw [if_neg (h o ho)]

/-- Compute with `C`, act with `D`, uncompute. -/
lemma sandwich [Fintype ι] (C D : List (COp ι)) (hC : ∀ o ∈ C, o.Valid)
    (h1 : ∀ o ∈ D, ∀ o' ∈ C ++ D, ¬ o'.Ctl o.target)
    (h2 : ∀ o ∈ D, ∀ o' ∈ C, o'.target ≠ o.target) (b : Bits ι) :
    exec (C ++ D ++ C.reverse) b = b + delta D (exec C b) := by
  rw [exec_append, exec_append]
  set c := exec C b with hc
  have hD : exec D c = c + delta D c := by
    rw [exec_sum D (fun o ho o' ho' => h1 o ho o' (List.mem_append_right _ ho')) c]
    rfl
  set Tg : ι → Prop := fun w => ∃ o ∈ D, o.target = w with hTg
  have hrev : ∀ o ∈ C.reverse, ¬ Tg o.target ∧ ∀ w, o.Ctl w → ¬ Tg w := by
    intro o ho
    rw [List.mem_reverse] at ho
    constructor
    · rintro ⟨o', ho', he⟩
      exact h2 o' ho' o ho he.symm
    · rintro w hw ⟨o', ho', rfl⟩
      exact h1 o' ho' o (List.mem_append_left _ ho) hw
  have hag : ∀ w, ¬ Tg w → exec D c w = c w := fun w hw =>
    exec_off D w (fun o ho he => hw ⟨o, ho, he⟩) c
  funext w
  by_cases hw : Tg w
  · have e1 : exec C.reverse (exec D c) w = exec D c w := by
      refine exec_off _ _ (fun o ho he => ?_) _
      exact (hrev o ho).1 (he ▸ hw)
    have e2 : c w = b w := by
      obtain ⟨o', ho', he⟩ := hw
      rw [hc]
      exact exec_off _ _ (fun o ho => he ▸ h2 o' ho' o ho) _
    rw [e1, hD, Pi.add_apply, Pi.add_apply, e2]
  · rw [exec_agree C.reverse Tg hrev (exec D c) c hag w hw, hc, exec_cancel C hC, Pi.add_apply,
      delta_off D _ w (fun o ho he => hw ⟨o, ho, he⟩), add_zero]

lemma foldr_act (L : List (COp ι)) (f : Bits ι) :
    L.foldr (fun o b => o.act b) f = exec L.reverse f := by
  unfold exec
  rw [List.foldl_reverse]

section push

variable {κ : Type} [DecidableEq κ] {ρ : ι → κ}

lemma push_target (o : COp ι) : (o.map ρ).target = ρ o.target := by cases o <;> rfl

lemma push_val (o : COp ι) (f : Bits κ) : (o.map ρ).val f = o.val (f ∘ ρ) := by cases o <;> rfl

lemma push_comp (hρ : Function.Injective ρ) (L : List (COp ι)) (f : Bits κ) :
    exec (L.map (COp.map ρ)) f ∘ ρ = exec L (f ∘ ρ) := by
  induction L generalizing f with
  | nil => rfl
  | cons o L ih =>
    show exec (L.map (COp.map ρ)) ((o.map ρ).act f) ∘ ρ = exec L (o.act (f ∘ ρ))
    rw [ih]
    congr 1
    funext w
    simp only [COp.act, Function.comp, push_target, push_val, Function.update_apply, hρ.eq_iff]

lemma push_off (L : List (COp ι)) (f : Bits κ) (w : κ) (hw : ∀ x, ρ x ≠ w) :
    exec (L.map (COp.map ρ)) f w = f w := by
  refine exec_off _ _ (fun o ho => ?_) _
  obtain ⟨o', _, rfl⟩ := List.mem_map.1 ho
  rw [push_target]
  exact hw _

lemma push_valid (hρ : Function.Injective ρ) (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) :
    ∀ o ∈ L.map (COp.map ρ), o.Valid := by
  intro o ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  have h' := h o' ho'
  intro hc
  apply h'
  cases o' with
  | x t => exact hc
  | cnot c t => exact hρ hc
  | toff a b t =>
    rcases hc with hc | hc
    · exact Or.inl (hρ hc)
    · exact Or.inr (hρ hc)

end push

/-! ### the AND chain -/

def chain : (n : ℕ) → (Fin (n + 1) → ι) → (Fin n → ι) → List (COp ι)
  | 0, a, _ => [.x (a 0)]
  | n + 1, a, s => chain n (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) ++
      [.toff (a (Fin.last n).castSucc) (s (Fin.last n)) (a (Fin.last (n + 1)))]

lemma chain_target (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) :
    ∀ o ∈ chain n a s, ∃ i, o.target = a i := by
  induction n with
  | zero =>
    intro o ho
    simp only [chain, List.mem_singleton] at ho
    subst ho
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨i, hi⟩ := ih _ _ o ho
      exact ⟨i.castSucc, hi⟩
    · simp only [List.mem_singleton] at ho
      subst ho
      exact ⟨_, rfl⟩

lemma chain_valid (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) (ha : Function.Injective a)
    (hs : ∀ i j, s i ≠ a j) : ∀ o ∈ chain n a s, o.Valid := by
  induction n with
  | zero =>
    intro o ho
    simp only [chain, List.mem_singleton] at ho
    subst ho
    simp [COp.Valid, COp.Ctl]
  | succ n ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact ih _ _ (ha.comp (Fin.castSucc_injective _)) (fun i j => hs _ _) o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      simp only [COp.Valid, COp.Ctl, COp.target, not_or]
      exact ⟨fun h => (Fin.castSucc_lt_last (Fin.last n)).ne (ha h).symm, fun h => hs _ _ h.symm⟩

lemma chain_length (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) :
    (chain n a s).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, ih]

lemma chain_val (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) (ha : Function.Injective a)
    (hs : ∀ i j, s i ≠ a j) (b : Bits ι) (hb : ∀ i, b (a i) = 0) :
    exec (chain n a s) b (a (Fin.last n)) = ∏ i, b (s i) := by
  induction n with
  | zero =>
    show Function.update b (a 0) (b (a 0) + 1) (a (Fin.last 0)) = _
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Function.update_self, hb, zero_add,
      Fin.prod_univ_zero]
  | succ n ih =>
    have ha' : Function.Injective (a ∘ Fin.castSucc) := ha.comp (Fin.castSucc_injective _)
    set c := exec (chain n (a ∘ Fin.castSucc) (s ∘ Fin.castSucc)) b with hc
    have e : exec (chain (n + 1) a s) b =
        (COp.toff (a (Fin.last n).castSucc) (s (Fin.last n)) (a (Fin.last (n + 1)))).act c := by
      rw [chain, exec_append]
      rfl
    have off : ∀ w, (∀ i : Fin (n + 1), a i.castSucc ≠ w) → c w = b w := by
      intro w hw
      refine exec_off _ _ (fun o ho he => ?_) _
      obtain ⟨i, hi⟩ := chain_target _ _ _ o ho
      exact hw i (hi.symm.trans he)
    have h1 : c (a (Fin.last n).castSucc) = ∏ i : Fin n, b (s i.castSucc) :=
      ih _ _ ha' (fun i j => hs _ _) (fun i => hb _)
    have h2 : c (s (Fin.last n)) = b (s (Fin.last n)) := off _ (fun i h => hs _ _ h.symm)
    have h3 : c (a (Fin.last (n + 1))) = 0 := by
      rw [off _ (fun i h => (Fin.castSucc_lt_last i).ne (ha h)), hb]
    rw [e]
    show Function.update c (a (Fin.last (n + 1)))
      (c (a (Fin.last (n + 1))) + c (a (Fin.last n).castSucc) * c (s (Fin.last n)))
      (a (Fin.last (n + 1))) = _
    rw [Function.update_self, h3, zero_add, h1, h2, Fin.prod_univ_castSucc]

end gen

lemma prod_one_add {k : ℕ} (x : Fin k → ZMod 2) :
    (∏ i, (1 + x i)) = if ∀ i, x i = 0 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => by rw [h i, add_zero])
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : ∀ z : ZMod 2, z ≠ 0 → 1 + z = 0 := by decide
    exact this _ hi

end QubitTracking.Dev.Q713H
end

section
/-! The extractor of Lemma 7.1: wires, query-answering circuits, program, validity, cost. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-! ### the wires -/

abbrev dd (n : ℕ) : ℕ := n + n + n

abbrev KK (n : ℕ) : ℕ := Fintype.card (SK (dd n))

/-- Work qubits: shifted input, coordinates, AND chain, OR chain, one product bit. -/
abbrev Wk (n m : ℕ) : Type := Fin (dd n) ⊕ Fin (dd n) ⊕ Fin (n + 1) ⊕ Fin (m + 1) ⊕ Unit

/-- Ancillas: the inversion circuit's wires (with `sk`), the value register `𝐁`, the key register,
work. -/
abbrev Anc (n m : ℕ) : Type := AW (KK n) (dd n) ⊕ (Fin m ⊕ Fin n ⊕ Wk n m)

/-- Local wires of a query-answering circuit: query input, query output, ancillas. -/
abbrev Lw (n m r : ℕ) : Type := Fin (dd n) ⊕ Fin r ⊕ Anc n m

set_option synthInstance.maxSize 4000 in
instance instDecAnc (n m : ℕ) : DecidableEq (Anc n m) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instFinAnc (n m : ℕ) : Fintype (Anc n m) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instDecLw (n m r : ℕ) : DecidableEq (Lw n m r) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instFinLw (n m r : ℕ) : Fintype (Lw n m r) := inferInstance

variable {n m r : ℕ}

abbrev zin (j : Fin (dd n)) : Lw n m r := .inl j
abbrev yw (j : Fin r) : Lw n m r := .inr (.inl j)
abbrev anw (a : Anc n m) : Lw n m r := .inr (.inr a)

abbrev aInv (w : AW (KK n) (dd n)) : Anc n m := .inl w
abbrev aB (i : Fin m) : Anc n m := .inr (.inl i)
abbrev aK (i : Fin n) : Anc n m := .inr (.inr (.inl i))
abbrev aWk (w : Wk n m) : Anc n m := .inr (.inr (.inr w))

abbrev wzv (j : Fin (dd n)) : Lw n m r := anw (aWk (.inl j))
abbrev wwr (j : Fin (dd n)) : Lw n m r := anw (aWk (.inr (.inl j)))
abbrev wac (j : Fin (n + 1)) : Lw n m r := anw (aWk (.inr (.inr (.inl j))))
abbrev wor (j : Fin (m + 1)) : Lw n m r := anw (aWk (.inr (.inr (.inr (.inl j)))))
abbrev we : Lw n m r := anw (aWk (.inr (.inr (.inr (.inr ())))))

abbrev wBq (i : Fin m) : Lw n m r := anw (aB i)
abbrev wKq (i : Fin n) : Lw n m r := anw (aK i)

noncomputable def kk : SK (dd n) → Fin (KK n) := Fintype.equivFin _

lemma kk_inj : Function.Injective (kk (n := n)) := (Fintype.equivFin _).injective

/-- The entry `(i, j)` of `U⁻¹`, in the output block of the inversion circuit. -/
noncomputable abbrev wUinv (i j : Fin (dd n)) : Lw n m r := anw (aInv (.inl (kk (.inl (j, i)))))
abbrev wUsk (i j : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inl (i, j)))))
abbrev wu (i : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inr (.inl i)))))
abbrev wv (i : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inr (.inr i)))))

abbrev j1 (k : Fin n) : Fin (dd n) := i1 n n n rfl k
abbrev j2 (k : Fin n) : Fin (dd n) := i2 n n n rfl k
abbrev j3 (k : Fin n) : Fin (dd n) := i3 n n n rfl k

lemma j1_inj : Function.Injective (j1 (n := n)) := fun a b h => by
  have := congrArg Fin.val h
  exact Fin.ext this

lemma j3_inj : Function.Injective (j3 (n := n)) := fun a b h => by
  have := congrArg Fin.val h
  simp only [j3, i3] at this
  exact Fin.ext (by omega)

/-! ### the circuits -/

section circ

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

def L1 : List (COp (Lw n m r)) :=
  (List.finRange (dd n)).map (fun j => .cnot (zin j) (wzv j)) ++
    (List.finRange (dd n)).map (fun j => .cnot (sh j) (wzv j))

def L2 : List (COp (Lw n m r)) :=
  (List.finRange (dd n)).flatMap fun i => (List.finRange (dd n)).map fun j =>
    .toff (M i j) (wzv j) (wwr i)

def L3 : List (COp (Lw n m r)) := (List.finRange n).map fun k => .x (wwr (idx k))

/-- Compute `w = M (z + sh)` and the bit "`w` vanishes on `idx`" (in the last wire of the chain). -/
def cmpOps : List (COp (Lw n m r)) :=
  L1 sh ++ L2 M ++ L3 idx ++ chain n wac (fun k => wwr (idx k))

abbrev wc : Lw n m r := wac (Fin.last n)

abbrev wnz : Lw n m r := wor (Fin.last m)

def L5 : List (COp (Lw n m r)) := (List.finRange m).map fun k => .x (wBq k)

/-- Compute the bit `[B ≠ 0]`. -/
def orOps : List (COp (Lw n m r)) := L5 ++ chain m wor wBq ++ [.x wnz]

def sand (C D : List (COp (Lw n m r))) : List (COp (Lw n m r)) := C ++ D ++ C.reverse

end circ

noncomputable def cT : List (COp (Lw n m r)) := cmpOps wv wUinv j3

noncomputable def cS : List (COp (Lw n m r)) := cmpOps wu (fun i j => wUsk j i) j1

noncomputable def xkC : List (COp (Lw n m (m + 1))) := cT ++ orOps ++ [.toff wc wnz we]

noncomputable def xkD : List (COp (Lw n m (m + 1))) :=
  (List.finRange n).map fun i => .toff we (wwr (j2 i)) (wKq i)

noncomputable def oD : List (COp (Lw n m (m + 1))) :=
  (List.finRange m).map (fun j => .toff wc (wBq j) (yw j.castSucc)) ++
    [.x (yw (Fin.last m)), .cnot wc (yw (Fin.last m))]

noncomputable def memD : List (COp (Lw n m 1)) := [.cnot wc (yw 0)]

noncomputable def hadB {r : ℕ} : List (CG (Lw n m r)) :=
  (List.finRange m).map fun j => .one (wBq j) uH

noncomputable def mx : List (CG (Lw n m (m + 1))) :=
  hadB ++ gatesOf (sand xkC xkD) ++ hadB

noncomputable def stage0C : List (CG (Lw n m (m + 1))) := mx ++ gatesOf (sand cT oD) ++ mx

noncomputable def lcirc : (o : GOrc) → List (CG (Lw n m (gOutLen m m o)))
  | .memT => gatesOf (sand cT memD)
  | .memS => gatesOf (sand cS memD)
  | .stage0 => stage0C
  | .stage1 => []

/-! ### the extractor -/

abbrev kA (n m : ℕ) : ℕ := Fintype.card (Anc n m)

noncomputable def en (n m : ℕ) : Anc n m ≃ Fin (kA n m) := Fintype.equivFin _

noncomputable def expo (d : ℕ) : ℕ := Nat.card (GL (Fin d) (ZMod 2)) - 1

noncomputable def preOps (n m : ℕ) : List (COp (Anc n m)) :=
  (invOps (K := KK n) (d := dd n) kk id (expo (dd n))).map (COp.map aInv)

noncomputable def pre (n m : ℕ) : List (ExtStep (kA n m)) :=
  (gatesOf (preOps n m)).map fun g => .gate (g.map (en n m))

noncomputable def hsteps (n m : ℕ) : List (ExtStep (kA n m)) :=
  (List.finRange m).map fun j => .gate (.one (en n m (aB j)) uH)

noncomputable def implH (n m : ℕ) (o : GOrc) :
    List (Gate (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin (kA n m)) Empty Empty.elim
      Empty.elim) :=
  (lcirc (n := n) (m := m) o).map (Gate.map (Sum.map id (Sum.map id (en n m))))

@[reducible] noncomputable def extH (n m : ℕ) : BBExt n n m m n where
  k := kA n m
  skW := fun j => en n m (aInv (.inr (.inl j)))
  out := fun i => en n m (aK i)
  impl := implH n m
  prog := pre n m ++ hsteps n m ++ [.call 0 false none]

/-! ### validity of the circuits -/

lemma sand_valid {C D : List (COp (Lw n m r))} (hC : ∀ o ∈ C, o.Valid) (hD : ∀ o ∈ D, o.Valid) :
    ∀ o ∈ sand C D, o.Valid := by
  intro o ho
  simp only [sand, List.mem_append, List.mem_reverse] at ho
  rcases ho with (ho | ho) | ho
  · exact hC o ho
  · exact hD o ho
  · exact hC o ho

section

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

lemma wac_inj : Function.Injective (wac : Fin (n + 1) → Lw n m r) := fun a b h => by
  simpa using h

lemma wor_inj : Function.Injective (wor : Fin (m + 1) → Lw n m r) := fun a b h => by
  simpa using h

lemma cmp_valid (h1 : ∀ j k, sh j ≠ wzv k) (h2 : ∀ i j k, M i j ≠ wwr k) :
    ∀ o ∈ cmpOps sh M idx, o.Valid := by
  intro o ho
  simp only [cmpOps, List.mem_append] at ho
  rcases ho with ((ho | ho) | ho) | ho
  · simp only [L1, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ho
    rcases ho with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [COp.Valid, COp.Ctl, COp.target]
    · simp only [COp.Valid, COp.Ctl, COp.target]
      exact fun h => h1 _ _ h.symm
  · simp only [L2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, j, rfl⟩ := ho
    simp only [COp.Valid, COp.Ctl, COp.target, not_or]
    refine ⟨fun h => h2 _ _ _ h.symm, by simp⟩
  · simp only [L3, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    simp [COp.Valid, COp.Ctl]
  · exact chain_valid n _ _ wac_inj (fun _ _ => by simp) o ho

end

lemma cT_valid : ∀ o ∈ (cT : List (COp (Lw n m r))), o.Valid :=
  cmp_valid _ _ _ (fun _ _ => by simp) (fun _ _ _ => by simp)

lemma cS_valid : ∀ o ∈ (cS : List (COp (Lw n m r))), o.Valid :=
  cmp_valid _ _ _ (fun _ _ => by simp) (fun _ _ _ => by simp)

lemma orOps_valid : ∀ o ∈ (orOps : List (COp (Lw n m r))), o.Valid := by
  intro o ho
  simp only [orOps, List.mem_append, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · simp only [L5, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    simp [COp.Valid, COp.Ctl]
  · exact chain_valid m _ _ wor_inj (fun _ _ => by simp) o ho
  · simp [COp.Valid, COp.Ctl]

lemma xkC_valid : ∀ o ∈ (xkC : List (COp (Lw n m (m + 1)))), o.Valid := by
  intro o ho
  simp only [xkC, List.mem_append, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · exact cT_valid o ho
  · exact orOps_valid o ho
  · simp [COp.Valid, COp.Ctl, COp.target]

lemma xkD_valid : ∀ o ∈ (xkD : List (COp (Lw n m (m + 1)))), o.Valid := by
  intro o ho
  simp only [xkD, List.mem_map, List.mem_finRange, true_and] at ho
  obtain ⟨i, rfl⟩ := ho
  simp [COp.Valid, COp.Ctl, COp.target]

lemma oD_valid : ∀ o ∈ (oD : List (COp (Lw n m (m + 1)))), o.Valid := by
  intro o ho
  simp only [oD, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at ho
  rcases ho with ⟨i, rfl⟩ | rfl | rfl <;> simp [COp.Valid, COp.Ctl, COp.target]

lemma memD_valid : ∀ o ∈ (memD : List (COp (Lw n m 1))), o.Valid := by
  intro o ho
  simp only [memD, List.mem_singleton] at ho
  subst ho
  simp [COp.Valid, COp.Ctl, COp.target]

lemma wf_gatesOf {ι : Type} [DecidableEq ι] (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) :
    ∀ g ∈ gatesOf L, g.WellFormed := by
  intro g hg
  obtain ⟨o, ho, hg⟩ := List.mem_flatMap.1 hg
  exact COp.wf_gates o (h o ho) g hg

lemma wf_hadB : ∀ g ∈ (hadB : List (CG (Lw n m r))), g.WellFormed := by
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
  trivial

lemma wf_lcirc (o : GOrc) : ∀ g ∈ lcirc (n := n) (m := m) o, g.WellFormed := by
  cases o
  · exact wf_gatesOf _ (sand_valid cT_valid memD_valid)
  · exact wf_gatesOf _ (sand_valid cS_valid memD_valid)
  · have hmx : ∀ g ∈ (mx : List (CG (Lw n m (m + 1)))), g.WellFormed := by
      intro g hg
      simp only [mx, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact wf_hadB g hg
      · exact wf_gatesOf _ (sand_valid xkC_valid xkD_valid) g hg
      · exact wf_hadB g hg
    have h : ∀ g ∈ (stage0C : List (CG (Lw n m (m + 1)))), g.WellFormed := by
      unfold stage0C
      exact List.forall_mem_append.2 ⟨List.forall_mem_append.2
        ⟨hmx, wf_gatesOf _ (sand_valid cT_valid oD_valid)⟩, hmx⟩
    exact h
  · intro g hg
    exact absurd hg List.not_mem_nil

lemma wf_map {ι ι' κ : Type} {inLen outLen : κ → ℕ} (e : ι → ι') (he : Function.Injective e)
    (g : Gate ι κ inLen outLen) (h : g.WellFormed) : (g.map e).WellFormed := by
  cases g with
  | one => trivial
  | two c₁ c₂ U => exact fun h' => h (he h')
  | query k i o =>
    have : Sum.elim (e ∘ i) (e ∘ o) = e ∘ Sum.elim i o := by
      funext x; cases x <;> rfl
    show Function.Injective (Sum.elim (e ∘ i) (e ∘ o))
    rw [this]
    exact he.comp h

lemma extH_valid (n m : ℕ) : (extH n m).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have := (en n m).injective h
    simpa using this
  · intro a b h
    have := (en n m).injective h
    simpa using this
  · intro o g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    refine wf_map _ ?_ g' (wf_lcirc o g' hg')
    exact Sum.map_injective.2 ⟨Function.injective_id,
      Sum.map_injective.2 ⟨Function.injective_id, (en n m).injective⟩⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g', hg', e⟩ := List.mem_map.1 hg
      cases e
      refine wf_map _ (en n m).injective g' (wf_gatesOf _ ?_ g' hg')
      exact push_valid (ρ := aInv) Sum.inl_injective _ (invOps_valid _ _ _)
    · obtain ⟨j, _, e⟩ := List.mem_map.1 hg
      cases e
      trivial
    · cases hg
  · intro θ inv c hc o g _
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · obtain ⟨g', _, e⟩ := List.mem_map.1 hc
      cases e
    · obtain ⟨j, _, e⟩ := List.mem_map.1 hc
      cases e
    · simp at hc

/-! ### cost -/

lemma length_gatesOf_le {ι : Type} [DecidableEq ι] (L : List (COp ι)) :
    (gatesOf L).length ≤ L.length * 5 := by
  induction L with
  | nil => simp [gatesOf]
  | cons o L ih =>
    have e : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
    rw [e, List.length_append, List.length_cons]
    have := COp.length_gates o
    omega

lemma length_cmp (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
    (idx : Fin n → Fin (dd n)) :
    (cmpOps sh M idx).length ≤ dd n + dd n + dd n * dd n + n + (n + 1) := by
  have h2 : (L2 M).length ≤ dd n * dd n :=
    length_flatMap_finRange_le _ _ fun _ => by simp
  have h1 : (L1 sh).length = dd n + dd n := by simp [L1]
  have h3 : (L3 (m := m) (r := r) idx).length = n := by simp [L3]
  simp only [cmpOps, List.length_append, chain_length, h1, h3]
  omega

lemma length_or : (orOps : List (COp (Lw n m r))).length = m + (m + 1 + 1) := by
  simp [orOps, L5, chain_length]

/-- A common bound on the size of one compute step. -/
def bnd (n m : ℕ) : ℕ :=
  dd n + dd n + dd n * dd n + n + (n + 1) + (m + (m + 1) + 1) + 1

lemma length_sand (C D : List (COp (Lw n m r))) : (sand C D).length = 2 * C.length + D.length := by
  simp only [sand, List.length_append, List.length_reverse]
  omega

lemma length_lcirc (o : GOrc) :
    (lcirc (n := n) (m := m) o).length ≤ 4 * m + 15 * ((2 * bnd n m + (n + m + 2)) * 5) := by
  have hc : ∀ r : ℕ, (cT : List (COp (Lw n m r))).length ≤ bnd n m := by
    intro r
    refine (length_cmp _ _ _).trans ?_
    unfold bnd; omega
  have hs : ∀ r : ℕ, (cS : List (COp (Lw n m r))).length ≤ bnd n m := by
    intro r
    refine (length_cmp _ _ _).trans ?_
    unfold bnd; omega
  have hk : (xkC : List (COp (Lw n m (m + 1)))).length ≤ bnd n m := by
    have := length_cmp (n := n) (m := m) (r := m + 1) wv wUinv j3
    simp only [xkC, List.length_append, length_or, List.length_singleton, cT]
    unfold bnd; omega
  have key : ∀ (r : ℕ) (C D : List (COp (Lw n m r))), C.length ≤ bnd n m → D.length ≤ n + m + 2 →
      (gatesOf (sand C D)).length ≤ (2 * bnd n m + (n + m + 2)) * 5 := by
    intro r C D h1 h2
    refine (length_gatesOf_le _).trans (Nat.mul_le_mul_right 5 ?_)
    rw [length_sand]; omega
  have hm : (memD : List (COp (Lw n m 1))).length ≤ n + m + 2 := by simp [memD]
  have hx : (xkD : List (COp (Lw n m (m + 1)))).length ≤ n + m + 2 := by
    simp only [xkD, List.length_map, List.length_finRange]
    omega
  have ho : (oD : List (COp (Lw n m (m + 1)))).length ≤ n + m + 2 := by
    simp only [oD, List.length_append, List.length_map, List.length_finRange, List.length_cons,
      List.length_nil]
    omega
  cases o
  · exact (key _ _ _ (hc _) hm).trans (by omega)
  · exact (key _ _ _ (hs _) hm).trans (by omega)
  · have h1 := key _ _ _ hk hx
    have h2 := key _ _ _ (hc (m + 1)) ho
    have hh : (hadB : List (CG (Lw n m (m + 1)))).length = m := by simp [hadB]
    change (stage0C : List (CG (Lw n m (m + 1)))).length ≤ _
    simp only [stage0C, mx, List.length_append, hh]
    omega
  · exact Nat.zero_le _

lemma extH_cost (n m : ℕ) : (extH n m).cost ≤
    ((dd n) + ((dd n) * (dd n)) * (2 * ((dd n) * ((dd n) * (dd n))))
      + ((dd n) * (dd n) + (dd n) + (dd n))) * 5 + m + 1 +
    4 * (4 * m + 15 * ((2 * bnd n m + (n + m + 2)) * 5)) := by
  have h1 : (∑ o : GOrc, (implH n m o).length) ≤
      4 * (4 * m + 15 * ((2 * bnd n m + (n + m + 2)) * 5)) := by
    have h : ∀ o ∈ (Finset.univ : Finset GOrc), (implH n m o).length ≤
        4 * m + 15 * ((2 * bnd n m + (n + m + 2)) * 5) := by
      intro o _
      unfold implH
      rw [List.length_map]
      exact length_lcirc o
    have := Finset.sum_le_card_nsmul _ _ _ h
    rwa [show (Finset.univ : Finset GOrc).card = 4 from rfl, smul_eq_mul] at this
  have h2 : (pre n m).length ≤ ((dd n) + ((dd n) * (dd n)) * (2 * ((dd n) * ((dd n) * (dd n))))
      + ((dd n) * (dd n) + (dd n) + (dd n))) * 5 := by
    unfold pre
    rw [List.length_map]
    refine (length_gatesOf_le _).trans (Nat.mul_le_mul_right 5 ?_)
    unfold preOps
    rw [List.length_map]
    exact invOps_length (K := KK n) (d := dd n) _ _ _
  have h3 : (hsteps n m).length = m := by simp [hsteps]
  show (pre n m ++ hsteps n m ++ [ExtStep.call 0 false none]).length + ∑ o : GOrc, (implH n m o).length ≤ _
  rw [List.length_append, List.length_append, h3, List.length_singleton]
  omega

end QubitTracking.Dev.Q713H
end

section
/-! The semantics of the extractor of Lemma 7.1: its run, reduced to the registers `𝐀 W`, `𝐁`, `𝐊`. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-! ### the circuit values -/

section vals

variable {n m r : ℕ}

lemma delta_append {ι : Type} [DecidableEq ι] (L L' : List (COp ι)) (b : Bits ι) (w : ι) :
    delta (L ++ L') b w = delta L b w + delta L' b w := by
  simp [delta]

lemma delta_finRange {ι : Type} [DecidableEq ι] {k : ℕ} (h : Fin k → COp ι) (b : Bits ι) (w : ι) :
    delta ((List.finRange k).map h) b w = ∑ j, if (h j).target = w then (h j).val b else 0 := by
  unfold delta
  rw [List.map_map, sum_map_finRange]
  rfl

lemma delta_flat {ι : Type} [DecidableEq ι] {k : ℕ} (h : Fin k → List (COp ι)) (b : Bits ι) (w : ι) :
    delta ((List.finRange k).flatMap h) b w = ∑ j, delta (h j) b w := by
  unfold delta
  rw [sum_map_flatMap, sum_map_finRange]

lemma exec_delta {ι : Type} [Fintype ι] [DecidableEq ι] (L : List (COp ι))
    (h : ∀ o ∈ L, ∀ o' ∈ L, ¬ o'.Ctl o.target) (b : Bits ι) : exec L b = b + delta L b := by
  rw [exec_sum L h b]
  rfl

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

/-- The coordinates computed by the compare circuit. -/
def wval (b : Bits (Lw n m r)) (i : Fin (dd n)) : ZMod 2 :=
  ∑ j, b (M i j) * (b (zin j) + b (sh j))

lemma cmp_spec (h1 : ∀ j k, sh j ≠ wzv k) (h2 : ∀ i j k, M i j ≠ wwr k)
    (h3 : ∀ i j k, M i j ≠ wzv k) (hidx : Function.Injective idx) (b : Bits (Lw n m r))
    (hz : ∀ j, b (wzv j) = 0) (hw : ∀ j, b (wwr j) = 0) (ha : ∀ j, b (wac j) = 0) :
    (∀ i, (∀ k, idx k ≠ i) → exec (cmpOps sh M idx) b (wwr i) = wval sh M b i) ∧
    exec (cmpOps sh M idx) b wc = ∏ k, (1 + wval sh M b (idx k)) ∧
    (∀ x, (∀ j, x ≠ wzv j) → (∀ j, x ≠ wwr j) → (∀ j, x ≠ wac j) →
      exec (cmpOps sh M idx) b x = b x) := by
  set e1 := exec (L1 sh) b with he1
  set e2 := exec (L2 M) e1 with he2
  set e3 := exec (L3 (m := m) (r := r) idx) e2 with he3
  have ecmp : exec (cmpOps sh M idx) b = exec (chain n wac (fun k => wwr (idx k))) e3 := by
    unfold cmpOps
    rw [exec_append, exec_append, exec_append]
  have t1 : ∀ o ∈ L1 sh, ∃ k, o.target = wzv k := by
    intro o ho
    simp only [L1, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ho
    rcases ho with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨j, rfl⟩
  have t2 : ∀ o ∈ L2 M, ∃ k, o.target = wwr k := by
    intro o ho
    simp only [L2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, j, rfl⟩ := ho
    exact ⟨i, rfl⟩
  have t3 : ∀ o ∈ L3 (m := m) (r := r) idx, ∃ k, o.target = wwr k := by
    intro o ho
    simp only [L3, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    exact ⟨idx k, rfl⟩
  have o1 : ∀ x, (∀ j, x ≠ wzv j) → e1 x = b x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := t1 o ho
    exact hx k (he.symm.trans hk)
  have o2 : ∀ x, (∀ j, x ≠ wwr j) → e2 x = e1 x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := t2 o ho
    exact hx k (he.symm.trans hk)
  have o3 : ∀ x, (∀ j, x ≠ wwr j) → e3 x = e2 x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := t3 o ho
    exact hx k (he.symm.trans hk)
  have v1 : ∀ j, e1 (wzv j) = b (zin j) + b (sh j) := by
    intro j
    have hd : e1 = b + delta (L1 sh) b := by
      refine exec_delta _ (fun o ho o' ho' => ?_) b
      obtain ⟨k, hk⟩ := t1 o ho
      rw [hk]
      simp only [L1, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ho'
      rcases ho' with ⟨j', rfl⟩ | ⟨j', rfl⟩
      · simp [COp.Ctl]
      · exact fun h => h1 _ _ h.symm
    rw [hd, Pi.add_apply, hz, zero_add]
    unfold L1
    rw [delta_append, delta_finRange, delta_finRange]
    simp [COp.target, COp.val]
  have v2 : ∀ i, e2 (wwr i) = wval sh M b i := by
    intro i
    have hd : e2 = e1 + delta (L2 M) e1 := by
      refine exec_delta _ (fun o ho o' ho' => ?_) e1
      obtain ⟨k, hk⟩ := t2 o ho
      rw [hk]
      simp only [L2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho'
      obtain ⟨i', j', rfl⟩ := ho'
      rintro (h | h)
      · exact h2 _ _ _ h.symm
      · simp at h
    have z1 : e1 (wwr i) = 0 := (o1 _ (fun _ => by simp)).trans (hw i)
    rw [hd, Pi.add_apply, z1, zero_add]
    unfold L2
    rw [delta_flat]
    simp_rw [delta_finRange]
    rw [Finset.sum_eq_single i]
    · unfold wval
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [COp.target, if_true, COp.val]
      rw [v1, o1 _ (fun k => h3 _ _ _)]
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]
      simp [COp.target, hi']
    · simp
  have v3 : ∀ i, e3 (wwr i) = wval sh M b i + (if ∃ k, idx k = i then 1 else 0) := by
    intro i
    have hd : e3 = e2 + delta (L3 (m := m) (r := r) idx) e2 := by
      refine exec_delta _ (fun o _ o' ho' => ?_) e2
      simp only [L3, List.mem_map, List.mem_finRange, true_and] at ho'
      obtain ⟨k, rfl⟩ := ho'
      simp [COp.Ctl]
    rw [hd, Pi.add_apply, v2]
    congr 1
    unfold L3
    rw [delta_finRange]
    simp only [COp.target, COp.val, anw, aWk, Sum.inr.injEq, Sum.inl.injEq]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k]
      · rw [if_pos hk]
      · intro k' _ hk'
        rw [if_neg]
        exact fun h => hk' (hidx (h.trans hk.symm))
      · simp
    · exact Finset.sum_eq_zero (fun k _ => if_neg (fun h' => h ⟨k, h'⟩))
  have o4 : ∀ x, (∀ j, x ≠ wac j) → exec (chain n wac (fun k => wwr (idx k))) e3 x = e3 x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := chain_target _ _ _ o ho
    exact hx k (he.symm.trans hk)
  refine ⟨fun i hi => ?_, ?_, fun x x1 x2 x3 => ?_⟩
  · rw [ecmp, o4 _ (fun _ => by simp), v3, if_neg (fun ⟨k, hk⟩ => hi k hk), add_zero]
  · rw [ecmp, chain_val n wac _ wac_inj (fun _ _ => by simp) e3]
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [v3, if_pos ⟨k, rfl⟩]
      have : ∀ z : ZMod 2, z + 1 = 1 + z := fun z => add_comm _ _
      exact this _
    · intro j
      rw [o3 _ (fun _ => by simp), o2 _ (fun _ => by simp), o1 _ (fun _ => by simp), ha]
  · rw [ecmp, o4 x x3, o3 x x2, o2 x x2, o1 x x1]

lemma or_spec (b : Bits (Lw n m r)) (ha : ∀ j, b (wor j) = 0) :
    exec (orOps : List (COp (Lw n m r))) b wnz = (if (fun k => b (wBq k)) = 0 then 0 else 1) ∧
      (∀ x, (∀ j, x ≠ wBq j) → (∀ j, x ≠ wor j) → exec (orOps : List (COp (Lw n m r))) b x = b x) := by
  set e1 := exec (L5 : List (COp (Lw n m r))) b with he1
  set e2 := exec (chain m wor wBq) e1 with he2
  have eor : exec (orOps : List (COp (Lw n m r))) b = (COp.x wnz).act e2 := by
    unfold orOps
    rw [exec_append, exec_append]
    rfl
  have t1 : ∀ o ∈ (L5 : List (COp (Lw n m r))), ∃ k, o.target = wBq k := by
    intro o ho
    simp only [L5, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    exact ⟨k, rfl⟩
  have o1 : ∀ x, (∀ j, x ≠ wBq j) → e1 x = b x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := t1 o ho
    exact hx k (he.symm.trans hk)
  have o2 : ∀ x, (∀ j, x ≠ wor j) → e2 x = e1 x := by
    intro x hx
    refine exec_off _ _ (fun o ho he => ?_) _
    obtain ⟨k, hk⟩ := chain_target _ _ _ o ho
    exact hx k (he.symm.trans hk)
  have v1 : ∀ j, e1 (wBq j) = 1 + b (wBq j) := by
    intro j
    have hd : e1 = b + delta (L5 : List (COp (Lw n m r))) b := by
      refine exec_delta _ (fun o _ o' ho' => ?_) b
      simp only [L5, List.mem_map, List.mem_finRange, true_and] at ho'
      obtain ⟨k, rfl⟩ := ho'
      simp [COp.Ctl]
    rw [hd, Pi.add_apply, add_comm]
    congr 1
    unfold L5
    rw [delta_finRange]
    simp [COp.target, COp.val]
  have v2 : e2 wnz = ∏ k, (1 + b (wBq k)) := by
    show exec (chain m wor wBq) e1 (wor (Fin.last m)) = _
    rw [chain_val m wor wBq wor_inj (fun _ _ => by simp) e1]
    · exact Finset.prod_congr rfl fun k _ => v1 k
    · intro j
      rw [o1 _ (fun _ => by simp), ha]
  constructor
  · rw [eor]
    show Function.update e2 wnz (e2 wnz + 1) wnz = _
    rw [Function.update_self, v2, prod_one_add]
    have : ((fun k => b (wBq k)) = 0) ↔ ∀ k, b (wBq k) = 0 := funext_iff
    simp only [this]
    split_ifs
    · decide
    · decide
  · intro x x1 x2
    rw [eor]
    show Function.update e2 wnz (e2 wnz + 1) x = _
    rw [Function.update_of_ne (x2 _), o2 x x2, o1 x x1]

end vals

/-! ### the classical data -/

section data

variable {n m : ℕ}

lemma expo_lt (d : ℕ) : expo d < 2 ^ (d * d) := by
  have h : Nat.card (GL (Fin d) (ZMod 2)) ≤ Nat.card (Matrix (Fin d) (Fin d) (ZMod 2)) :=
    Nat.card_le_card_of_injective (fun U : GL (Fin d) (ZMod 2) => (U : Matrix (Fin d) (Fin d) (ZMod 2)))
      (fun _ _ h => Units.ext h)
  have h2 : Nat.card (Matrix (Fin d) (Fin d) (ZMod 2)) = 2 ^ (d * d) := by
    show Nat.card (Fin d → Fin d → ZMod 2) = _
    rw [Nat.card_eq_fintype_card]
    simp [pow_mul]
  have h3 : 0 < Nat.card (GL (Fin d) (ZMod 2)) := Nat.card_pos
  unfold expo
  omega

lemma pow_expo (d : ℕ) (U : GL (Fin d) (ZMod 2)) : U ^ expo d = U⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h3 : 0 < Nat.card (GL (Fin d) (ZMod 2)) := Nat.card_pos
  unfold expo
  rw [← pow_succ, Nat.sub_add_cancel h3, pow_card_eq_one']

variable (ω : GSample n n m m)

/-- The inversion circuit's wires after the preprocessing. -/
noncomputable def a1 : Bits (AW (KK n) (dd n)) :=
  exec (invOps (K := KK n) (d := dd n) kk id (expo (dd n))) (St (BBExt.skVal ω) 0 0)

lemma a1_sk (s : SK (dd n)) : a1 ω (.inr (.inl s)) = BBExt.skVal ω s := by
  refine (exec_off _ _ (fun o ho => ?_) _).trans rfl
  simp only [invOps, List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · simp only [initOps, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, rfl⟩ := ho
    simp [COp.target]
  · simp only [mainOps, List.mem_flatMap, List.mem_finRange, true_and] at ho
    obtain ⟨t, ho⟩ := ho
    simp only [stepOps, List.mem_append] at ho
    rcases ho with ho | ho
    · simp only [mulOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
      obtain ⟨i, j, k, rfl⟩ := ho
      simp [COp.target]
    · split_ifs at ho
      · simp only [mulOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
        obtain ⟨i, j, k, rfl⟩ := ho
        simp [COp.target]
      · simp only [copyOps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
        obtain ⟨i, j, rfl⟩ := ho
        simp [COp.target]
  · simp only [outOps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at ho
    rcases ho with (⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> simp [COp.target]

lemma a1_inv (i j : Fin (dd n)) : a1 ω (.inl (kk (.inl (j, i)))) = Ui ω.1 i j := by
  have hsk : BBExt.skVal ω = skf (d := dd n)
      (ω.1 : Matrix (Fin (dd n)) (Fin (dd n)) (ZMod 2))
      (anchorU n n n ω.1 ω.2.1) (anchorV n n n ω.1 ω.2.2.1) := rfl
  have h := (exec_inv (K := KK n) (d := dd n)
    (ω.1 : Matrix (Fin (dd n)) (Fin (dd n)) (ZMod 2))
    (anchorU n n n ω.1 ω.2.1) (anchorV n n n ω.1 ω.2.2.1) (expo (dd n)) kk kk_inj
    id (expo_lt _)).1 (.inl (j, i))
  unfold a1
  rw [hsk]
  refine h.trans ?_
  show ((ω.1 : Matrix (Fin (dd n)) (Fin (dd n)) (ZMod 2)) ^ expo (dd n)) i j = _
  unfold Ui
  rw [← Units.val_pow_eq_pow_val, pow_expo]

/-- The coset condition of the stage-0 oracle. -/
def cc (z : Bits (Fin (dd n))) : Prop := cosetMem ω.1 ω.2.1 ω.2.2.1 0 z

/-- The middle block of `U⁻¹ (z − v)`. -/
def kap (z : Bits (Fin (dd n))) : Bits (Fin n) :=
  fun k => (Ui ω.1 *ᵥ (z - anchorV n n n ω.1 ω.2.2.1)) (j2 k)

lemma bits_sub {ι : Type} (a b : Bits ι) : a - b = a + b := by
  funext i
  exact CharTwo.sub_eq_add _ _

lemma cc_iff (z : Bits (Fin (dd n))) :
    cc ω z ↔ ∀ k : Fin n, (Ui ω.1 *ᵥ (z - anchorV n n n ω.1 ω.2.2.1)) (j3 k) = 0 := by
  unfold cc cosetMem
  rw [if_pos rfl]
  unfold anchorT
  rw [mem_colSpan_iff]
  constructor
  · intro h k
    exact h _ (by simp [j3, i3])
  · intro h i hi
    have hlt : (i : ℕ) < n + n + n := i.2
    have : i = j3 ⟨(i : ℕ) - (n + n), by omega⟩ := by
      apply Fin.ext
      simp only [j3, i3]
      omega
    rw [this]
    exact h _

lemma perp_iff (z : Bits (Fin (dd n))) :
    z ∈ perp (anchorS n ω.1) ↔ ∀ k : Fin n, ((Um ω.1)ᵀ *ᵥ z) (j1 k) = 0 := by
  unfold anchorS
  rw [mem_perp_colSpan_iff]
  constructor
  · intro h k
    exact h _ k.2
  · intro h j hj
    exact h ⟨j, hj⟩

end data

/-! ### the global wires -/

section glob

variable {n m r : ℕ} (A : MSAdv n n m m)

abbrev XW : Type := (Fin n ⊕ A.W) ⊕ Fin (kA n m)

noncomputable abbrev wX (a : Anc n m) : XW A := .inr (en n m a)

noncomputable abbrev gB (i : Fin m) : XW A := wX A (aB i)

noncomputable abbrev gK (i : Fin n) : XW A := wX A (aK i)

abbrev Rest (n m : ℕ) : Type := AW (KK n) (dd n) ⊕ Wk n m

def restA : Rest n m → Anc n m := Sum.elim aInv aWk

abbrev β : Type := Bits (Fin n ⊕ A.W) × Bits (Fin m) × Bits (Fin n)

noncomputable def prj (f : Bits (XW A)) : β (m := m) A :=
  (f ∘ Sum.inl, f ∘ gB A, f ∘ gK A)

noncomputable def rest (f : Bits (XW A)) : Rest n m → ZMod 2 := fun r => f (wX A (restA r))

noncomputable def grest (ω : GSample n n m m) : Rest n m → ZMod 2 := Sum.elim (a1 ω) 0

/-- A state of `𝐀 W 𝐁 𝐊` placed on the global wires, the other ancillas fixed. -/
noncomputable def G (ω : GSample n n m m) (χ : β (m := m) A → ℂ) : Bits (XW A) → ℂ :=
  fun f => χ (prj A f) * (if rest A f = grest ω then 1 else 0)

lemma wX_inj : Function.Injective (wX A) := fun _ _ h => (en n m).injective (Sum.inr_injective h)

lemma gB_inj : Function.Injective (gB (n := n) (m := m) A) := fun a b h => by
  have := wX_inj A h
  simpa using this

/-! operators on the reduced registers -/

def zq (inp : Fin (dd n) → A.W) (f : Bits (Fin n ⊕ A.W)) : Bits (Fin (dd n)) :=
  fun j => f (.inr (inp j))

def xA (f : Bits (Fin n ⊕ A.W)) : Bits (Fin n) := fun i => f (.inl i)

noncomputable def hB (χ : β (m := m) A → ℂ) : β (m := m) A → ℂ :=
  fun p => ∑ b' : Bits (Fin m), hadamard (Fin m) p.2.1 b' * χ (p.1, b', p.2.2)

def xK (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n)) (χ : β (m := m) A → ℂ) :
    β (m := m) A → ℂ :=
  fun p => χ (p.1, p.2.1, p.2.2 + κ p.1 p.2.1)

open Classical in
noncomputable def kR (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (f : Bits (Fin n ⊕ A.W))
    (b : Bits (Fin m)) : Bits (Fin n) :=
  if cc ω (zq A inp f) ∧ b ≠ 0 then kap ω (zq A inp f) else 0

open Classical in
noncomputable def kI (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (f : Bits (Fin n ⊕ A.W))
    (b : Bits (Fin m)) : Bits (Fin n) :=
  if cc ω (zq A inp f) ∧ b ≠ 0 then xA A f else 0

noncomputable def Mr (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) :
    β (m := m) A → ℂ := hB A (xK A (kR A ω inp) (hB A χ))

noncomputable def Mi (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) :
    β (m := m) A → ℂ := hB A (xK A (kI A ω inp) (hB A χ))

open Classical in
/-- The stage-0 oracle with value `b`. -/
noncomputable def ob (ω : GSample n n m m) (b : Bits (Fin m)) :
    Bits (Fin (dd n)) → Bits (Fin (m + 1)) :=
  fun q => encOpt (if cc ω q then some b else none)

def tq (inp : Fin (dd n) → A.W) (out : Fin r → A.W) (h : Bits (Fin (dd n)) → Bits (Fin r))
    (f : Bits (Fin n ⊕ A.W)) : Bits (Fin n ⊕ A.W) :=
  Q713BCore.tau h (Sum.inr ∘ inp) (Sum.inr ∘ out) f

/-- The purified stage-0 query. -/
noncomputable def Ob (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (χ : β (m := m) A → ℂ) : β (m := m) A → ℂ :=
  fun p => χ (tq A inp out (ob ω p.2.1) p.1, p.2)

/-- A matrix on `𝐀 W` acting on the reduced registers. -/
noncomputable def lm (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ)
    (χ : β (m := m) A → ℂ) : β (m := m) A → ℂ :=
  fun p => (M *ᵥ fun f => χ (f, p.2)) p.1

noncomputable def gm (ω : GSample n n m m) (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)) :
    Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ :=
  (g.map Sum.inr).mat (gOrc .search ω)

/-- The action of an adversary gate in the extractor's run. -/
noncomputable def Rg (ω : GSample n n m m) :
    Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m) → (β (m := m) A → ℂ) → β (m := m) A → ℂ
  | .query .stage0 inp out, χ => Mr A ω inp (Ob A ω inp out (Mr A ω inp χ))
  | .query .stage1 _ _, χ => χ
  | g, χ => lm A (gm A ω g) χ

/-! actions of the global circuits -/

lemma ext'_prj_inl (y : Bits (Fin n ⊕ A.W)) (f : Bits (XW A)) :
    prj (m := m) A (ext' Sum.inl y f) = (y, (prj A f).2) ∧
      rest A (ext' Sum.inl y f) = rest A f := by
  have off : ∀ a : Anc n m, ext' Sum.inl y f (wX A a) = f (wX A a) := fun a =>
    ext'_off _ _ _ _ (fun _ h => Sum.inl_ne_inr h)
  refine ⟨?_, funext fun r => off _⟩
  unfold prj
  rw [ext'_comp Sum.inl_injective]
  refine Prod.ext rfl (Prod.ext (funext fun i => off _) (funext fun i => off _))

lemma G_lift (ω : GSample n n m m) (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ)
    (χ : β (m := m) A → ℂ) :
    lift (Sum.inl : Fin n ⊕ A.W → XW (m := m) A) M *ᵥ G A ω χ = G A ω (lm A M χ) := by
  funext f
  rw [lift_mulVec Sum.inl_injective]
  unfold G lm
  simp only [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(ext'_prj_inl A y f).1, (ext'_prj_inl A y f).2, ← mul_assoc]
  rfl

lemma ext'_prj_B (y : Bits (Fin m)) (f : Bits (XW A)) :
    prj A (ext' (gB A) y f) = ((prj A f).1, y, (prj (m := m) A f).2.2) ∧
      rest A (ext' (gB A) y f) = rest A f := by
  unfold prj
  refine ⟨Prod.ext (funext fun x => ext'_off _ _ _ _ (fun _ h => Sum.inr_ne_inl h))
    (Prod.ext (ext'_comp (gB_inj A) _ _) (funext fun i => ext'_off _ _ _ _ (fun j h => ?_))),
    funext fun r => ext'_off _ _ _ _ (fun j h => ?_)⟩
  · have := wX_inj A h
    simp at this
  · have := wX_inj A h
    rcases r with r | r <;> simp [restA] at this

lemma G_had (ω : GSample n n m m) (χ : β (m := m) A → ℂ) :
    onWires (gB A) (hadamard (Fin m)) *ᵥ G A ω χ = G A ω (hB A χ) := by
  funext f
  rw [onWires_eq_lift, lift_mulVec (gB_inj A)]
  unfold G hB
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(ext'_prj_B A y f).1, (ext'_prj_B A y f).2, ← mul_assoc]
  rfl

lemma circ_had (ω : GSample n n m m) (χ : β (m := m) A → ℂ) :
    circMat noOrc ((List.finRange m).map fun j => (Gate.one (gB A j) uH : CG (XW A))) *ᵥ G A ω χ =
      G A ω (hB A χ) := by
  rw [had_layer noOrc (gB A) (gB_inj A), G_had]

/-! classical circuits -/

noncomputable def rho (inp : Fin (dd n) → A.W) (out : Fin r → A.W) : Lw n m r → XW (m := m) A :=
  Sum.elim (fun j => .inl (.inr (inp j))) (Sum.elim (fun j => .inl (.inr (out j))) (wX A))

lemma rho_inj (inp : Fin (dd n) → A.W) (out : Fin r → A.W)
    (h : Function.Injective (Sum.elim inp out)) : Function.Injective (rho (m := m) A inp out) := by
  rintro (a | a | a) (b | b | b) e <;> simp only [rho, Sum.elim_inl, Sum.elim_inr] at e
  · have := @h (Sum.inl a) (Sum.inl b) (by simpa using e)
    simp only [Sum.inl.injEq] at this
    rw [this]
  · have := @h (Sum.inl a) (Sum.inr b) (by simpa using e)
    simp at this
  · exact absurd e Sum.inl_ne_inr
  · have := @h (Sum.inr a) (Sum.inl b) (by simpa using e)
    simp at this
  · have := @h (Sum.inr a) (Sum.inr b) (by simpa using e)
    simp only [Sum.inr.injEq] at this
    rw [this]
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · exact absurd e Sum.inr_ne_inl
  · rw [wX_inj A e]

lemma gatesOf_map {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (ρ : ι → κ)
    (hρ : Function.Injective ρ) (L : List (COp ι)) :
    gatesOf (L.map (COp.map ρ)) = (gatesOf L).map (Gate.map ρ) := by
  unfold gatesOf
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun o _ => COp.gates_map ρ hρ o

lemma circ_cls {ι : Type} [Fintype ι] [DecidableEq ι] (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid)
    (ψ : Bits ι → ℂ) : circMat noOrc (gatesOf L) *ᵥ ψ = fun f => ψ (exec L.reverse f) := by
  rw [circMat_mulVec, run_gatesOf L h]
  funext f
  rw [foldr_act]

/-- A compute–act–uncompute circuit adds the action's increment on the global wires. -/
lemma circ_sand (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin r → A.W)
    (h : Function.Injective (Sum.elim inp out)) (C D : List (COp (Lw n m r)))
    (hC : ∀ o ∈ C, o.Valid) (hD : ∀ o ∈ D, o.Valid)
    (h1 : ∀ o ∈ D, ∀ o' ∈ C ++ D, ¬ o'.Ctl o.target)
    (h2 : ∀ o ∈ D, ∀ o' ∈ C, o'.target ≠ o.target) (χ χ' : β (m := m) A → ℂ)
    (key : ∀ f g : Bits (XW A), rest A f = grest ω →
      g ∘ rho A inp out = f ∘ rho A inp out + delta D (exec C (f ∘ rho A inp out)) →
      (∀ w, (∀ x, rho A inp out x ≠ w) → g w = f w) → χ (prj A g) = χ' (prj A f))
    (hrest : ∀ o ∈ D, ∀ r', rho A inp out o.target ≠ wX A (restA r')) :
    circMat noOrc ((gatesOf (sand C D)).map (Gate.map (rho A inp out))) *ᵥ G A ω χ = G A ω χ' := by
  have hρ := rho_inj (m := m) A inp out h
  rw [← gatesOf_map _ hρ, circ_cls _ (push_valid hρ _ (sand_valid hC hD))]
  funext f
  have erev : ((sand C D).map (COp.map (rho A inp out))).reverse =
      (sand C D.reverse).map (COp.map (rho A inp out)) := by
    rw [← List.map_reverse]
    simp [sand, List.reverse_append, List.append_assoc]
  rw [erev]
  set g := exec ((sand C D.reverse).map (COp.map (rho A inp out))) f with hg
  have g1 : g ∘ rho A inp out = f ∘ rho A inp out + delta D (exec C (f ∘ rho A inp out)) := by
    rw [hg, push_comp hρ]
    unfold sand
    rw [sandwich C D.reverse hC (fun o ho o' ho' => h1 o (List.mem_reverse.1 ho) o' (by
        simpa only [List.mem_append, List.mem_reverse] using ho'))
      (fun o ho => h2 o (List.mem_reverse.1 ho)), delta_reverse]
  have g2 : ∀ w, (∀ x, rho A inp out x ≠ w) → g w = f w := fun w hw => by
    rw [hg, push_off _ _ w hw]
  have g3 : rest A g = rest A f := by
    funext r'
    unfold rest
    by_cases hr : ∃ x, rho A inp out x = wX A (restA r')
    · obtain ⟨x, hx⟩ := hr
      have := congrFun g1 x
      simp only [Function.comp, Pi.add_apply] at this
      rw [hx] at this
      rw [this, delta_off, add_zero]
      intro o ho he
      exact hrest o ho r' (he ▸ hx)
    · exact g2 _ (fun x hx => hr ⟨x, hx⟩)
  unfold G
  rw [g3]
  split_ifs with hf
  · rw [key f g hf g1 g2]
  · rw [mul_zero, mul_zero]

/-! the values read by the circuits -/

section read

variable (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin r → A.W) (f : Bits (XW A))
  (hf : rest A f = grest ω)

lemma rd_zin (j : Fin (dd n)) : (f ∘ rho A inp out) (zin j) = zq A inp (f ∘ Sum.inl) j := rfl

include hf

lemma rd_inv (w : AW (KK n) (dd n)) : (f ∘ rho A inp out) (anw (aInv w)) = a1 ω w :=
  congrFun hf (.inl w)

lemma rd_wk (w : Wk n m) : (f ∘ rho A inp out) (anw (aWk w)) = 0 :=
  congrFun hf (.inr w)

lemma rd_Uinv (i j : Fin (dd n)) : (f ∘ rho A inp out) (wUinv i j) = Ui ω.1 i j := by
  rw [← a1_inv ω i j]
  exact rd_inv A ω inp out f hf _

lemma rd_v (i : Fin (dd n)) :
    (f ∘ rho A inp out) (wv i) = anchorV n n n ω.1 ω.2.2.1 i := by
  refine (rd_inv A ω inp out f hf _).trans ?_
  rw [a1_sk]
  rfl

lemma rd_u (i : Fin (dd n)) :
    (f ∘ rho A inp out) (wu i) = anchorU n n n ω.1 ω.2.1 i := by
  refine (rd_inv A ω inp out f hf _).trans ?_
  rw [a1_sk]
  rfl

lemma rd_Usk (i j : Fin (dd n)) : (f ∘ rho A inp out) (wUsk i j) = Um ω.1 i j := by
  refine (rd_inv A ω inp out f hf _).trans ?_
  rw [a1_sk]
  rfl

lemma cT_spec :
    let z := zq A inp (f ∘ Sum.inl)
    let c := exec (cT : List (COp (Lw n m r))) (f ∘ rho A inp out)
    (∀ k, c (wwr (j2 k)) = kap ω z k) ∧ (c wc = open Classical in if cc ω z then 1 else 0) ∧
      (∀ x, (∀ j, x ≠ wzv j) → (∀ j, x ≠ wwr j) → (∀ j, x ≠ wac j) →
        c x = (f ∘ rho A inp out) x) := by
  intro z c
  have hs := cmp_spec (n := n) (m := m) (r := r) wv wUinv j3 (fun _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) j3_inj (f ∘ rho A inp out)
    (fun _ => rd_wk A ω inp out f hf _) (fun _ => rd_wk A ω inp out f hf _)
    (fun _ => rd_wk A ω inp out f hf _)
  have hw : ∀ i, wval (n := n) (m := m) (r := r) wv wUinv (f ∘ rho A inp out) i =
      (Ui ω.1 *ᵥ (z - anchorV n n n ω.1 ω.2.2.1)) i := by
    intro i
    unfold wval
    rw [bits_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rd_Uinv A ω inp out f hf, rd_v A ω inp out f hf, rd_zin]
    rfl
  refine ⟨fun k => ?_, ?_, hs.2.2⟩
  · refine (hs.1 (j2 k) (fun k' h => ?_)).trans (hw _)
    have := congrArg Fin.val h
    simp only [j2, j3, i2, i3] at this
    have := k.2
    omega
  · refine hs.2.1.trans ?_
    simp_rw [hw]
    rw [prod_one_add]
    simp only [cc_iff]

lemma cS_spec :
    let z := zq A inp (f ∘ Sum.inl)
    let c := exec (cS : List (COp (Lw n m r))) (f ∘ rho A inp out)
    c wc = open Classical in
      if z - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1) then 1 else 0 := by
  intro z c
  have hs := cmp_spec (n := n) (m := m) (r := r) wu (fun i j => wUsk j i) j1 (fun _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) j1_inj (f ∘ rho A inp out)
    (fun _ => rd_wk A ω inp out f hf _) (fun _ => rd_wk A ω inp out f hf _)
    (fun _ => rd_wk A ω inp out f hf _)
  have hw : ∀ i, wval (n := n) (m := m) (r := r) wu (fun i j => wUsk j i) (f ∘ rho A inp out) i =
      ((Um ω.1)ᵀ *ᵥ (z - anchorU n n n ω.1 ω.2.1)) i := by
    intro i
    unfold wval
    rw [bits_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rd_Usk A ω inp out f hf, rd_u A ω inp out f hf, rd_zin]
    rfl
  refine hs.2.1.trans ?_
  simp_rw [hw]
  rw [prod_one_add]
  simp only [perp_iff]

end read

/-! the three kinds of queries -/

lemma rho_yw (inp : Fin (dd n) → A.W) (out : Fin r → A.W) (j : Fin r) :
    rho (m := m) A inp out (yw j) = .inl (.inr (out j)) := rfl

lemma rho_anw (inp : Fin (dd n) → A.W) (out : Fin r → A.W) (a : Anc n m) :
    rho (m := m) A inp out (anw a) = wX A a := rfl

/-- If the increment lives on the query output wires, the circuit is the query unitary. -/
lemma prj_query (inp : Fin (dd n) → A.W) (out : Fin r → A.W)
    (hout : Function.Injective out) (h : Bits (Fin (dd n)) → Bits (Fin r)) (f g : Bits (XW A))
    (Δ : Bits (Lw n m r))
    (g1 : g ∘ rho A inp out = f ∘ rho A inp out + Δ)
    (g2 : ∀ w, (∀ x, rho A inp out x ≠ w) → g w = f w)
    (hy : ∀ j, Δ (yw j) = h (zq A inp (f ∘ Sum.inl)) j)
    (ha : ∀ a : Anc n m, Δ (anw a) = 0) (hz : ∀ j, Δ (zin j) = 0)
    (hρ : Function.Injective (rho (m := m) A inp out)) :
    prj A g = (tq A inp out h (f ∘ Sum.inl), (prj (m := m) A f).2) := by
  have hanc : ∀ a : Anc n m, g (wX A a) = f (wX A a) := by
    intro a
    have := congrFun g1 (anw a)
    simp only [Function.comp, Pi.add_apply, rho_anw, ha, add_zero] at this
    exact this
  refine Prod.ext ?_ (Prod.ext (funext fun i => hanc _) (funext fun i => hanc _))
  funext x
  show g (.inl x) = tq A inp out h (f ∘ Sum.inl) x
  have hq : (f ∘ Sum.inl) ∘ (Sum.inr ∘ inp) = zq A inp (f ∘ Sum.inl) := rfl
  by_cases hx : ∃ j, Sum.inr (out j) = x
  · obtain ⟨j, rfl⟩ := hx
    have e : tq A inp out h (f ∘ Sum.inl) (Sum.inr (out j)) =
        f (.inl (.inr (out j))) + h (zq A inp (f ∘ Sum.inl)) j := by
      unfold tq
      exact Q713BCore.tau_out h _ _ (Sum.inr_injective.comp hout) _ j
    have := congrFun g1 (yw j)
    simp only [Function.comp, Pi.add_apply, rho_yw, hy] at this
    rw [e]
    exact this
  · have e : tq A inp out h (f ∘ Sum.inl) x = f (.inl x) := by
      unfold tq
      exact Q713BCore.tau_off h _ _ _ x (fun j hj => hx ⟨j, hj⟩)
    rw [e]
    by_cases hr : ∃ y, rho (m := m) A inp out y = .inl x
    · obtain ⟨y, hy'⟩ := hr
      rcases y with j | j | a
      · have := congrFun g1 (zin j)
        simp only [Function.comp, Pi.add_apply, hz, add_zero] at this
        rw [hy'] at this
        exact this
      · exact absurd ⟨j, Sum.inl_injective hy'⟩ hx
      · exact absurd hy' Sum.inr_ne_inl
    · exact g2 _ (fun y hy' => hr ⟨y, hy'⟩)

lemma circ_mem (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin 1 → A.W)
    (h : Function.Injective (Sum.elim inp out)) (C : List (COp (Lw n m 1)))
    (hC : ∀ o ∈ C, o.Valid) (hCt : ∀ o ∈ C, ∀ j, o.target ≠ yw j)
    (hCc : ∀ o ∈ C, ∀ j, ¬ o.Ctl (yw j))
    (o : Bits (Fin (dd n)) → Bits (Fin 1))
    (hval : ∀ f : Bits (XW A), rest A f = grest ω →
      exec C (f ∘ rho A inp out) wc = o (zq A inp (f ∘ Sum.inl)) 0)
    (χ : β (m := m) A → ℂ) :
    circMat noOrc ((gatesOf (sand C memD)).map (Gate.map (rho A inp out))) *ᵥ G A ω χ =
      G A ω (lm A (queryMat o (Sum.inr ∘ inp) (Sum.inr ∘ out)) χ) := by
  have hout : Function.Injective out := h.comp (g := Sum.elim inp out) (f := Sum.inr)
    Sum.inr_injective
  have hq : Function.Injective (Sum.elim (Sum.inr ∘ inp : _ → Fin n ⊕ A.W) (Sum.inr ∘ out)) := by
    have : Sum.elim (Sum.inr ∘ inp : _ → Fin n ⊕ A.W) (Sum.inr ∘ out) =
        Sum.inr ∘ Sum.elim inp out := by
      funext x; cases x <;> rfl
    rw [this]
    exact Sum.inr_injective.comp h
  have hD : ∀ o' ∈ (memD : List (COp (Lw n m 1))), o' = .cnot wc (yw 0) := fun o' ho' => by
    simpa [memD] using ho'
  refine circ_sand A ω inp out h C memD hC memD_valid ?_ ?_ χ _ ?_ ?_
  · intro o' ho' o'' ho''
    rw [hD o' ho']
    rcases List.mem_append.1 ho'' with h'' | h''
    · exact hCc o'' h'' 0
    · rw [hD o'' h'']
      simp [COp.Ctl, COp.target]
  · intro o' ho' o'' ho''
    rw [hD o' ho']
    exact hCt o'' ho'' 0
  · intro f g hf g1 g2
    have e : prj A g = (tq A inp out o (f ∘ Sum.inl), (prj (m := m) A f).2) := by
      refine prj_query A inp out hout o f g _ g1 g2 (fun j => ?_) (fun a => ?_) (fun j => ?_)
        (rho_inj A inp out h)
      · rw [Fin.fin_one_eq_zero j, ← hval f hf]
        simp [delta, memD, COp.target, COp.val]
      · exact delta_off _ _ _ (fun o' ho' => by rw [hD o' ho']; simp [COp.target])
      · exact delta_off _ _ _ (fun o' ho' => by rw [hD o' ho']; simp [COp.target])
    rw [e]
    unfold lm
    rw [Q713BCore.queryMat_mulVec _ _ _ hq]
    rfl
  · intro o' ho' r'
    rw [hD o' ho']
    exact Sum.inl_ne_inr

lemma cmp_targets {sh : Fin (dd n) → Lw n m r} {M : Fin (dd n) → Fin (dd n) → Lw n m r}
    {idx : Fin n → Fin (dd n)} : ∀ o ∈ cmpOps sh M idx, ∃ w : Wk n m, o.target = anw (aWk w) := by
  intro o ho
  simp only [cmpOps, List.mem_append] at ho
  rcases ho with ((ho | ho) | ho) | ho
  · simp only [L1, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ho
    rcases ho with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨_, rfl⟩
  · simp only [L2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, j, rfl⟩ := ho
    exact ⟨_, rfl⟩
  · simp only [L3, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    exact ⟨_, rfl⟩
  · obtain ⟨i, hi⟩ := chain_target _ _ _ o ho
    exact ⟨_, hi⟩

lemma cmp_ctls {sh : Fin (dd n) → Lw n m r} {M : Fin (dd n) → Fin (dd n) → Lw n m r}
    {idx : Fin n → Fin (dd n)} (hsh : ∀ j k, sh j ≠ yw k) (hM : ∀ i j k, M i j ≠ yw k)
    (hshK : ∀ j k, sh j ≠ wKq k) (hMK : ∀ i j k, M i j ≠ wKq k) :
    ∀ o ∈ cmpOps sh M idx, (∀ k, ¬ o.Ctl (yw k)) ∧ (∀ k, ¬ o.Ctl (wKq k)) := by
  intro o ho
  simp only [cmpOps, List.mem_append] at ho
  rcases ho with ((ho | ho) | ho) | ho
  · simp only [L1, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ho
    rcases ho with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨fun k => by simp [COp.Ctl], fun k => by simp [COp.Ctl]⟩
    · exact ⟨fun k h => hsh _ _ h.symm, fun k h => hshK _ _ h.symm⟩
  · simp only [L2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨i, j, rfl⟩ := ho
    refine ⟨fun k h => ?_, fun k h => ?_⟩
    · rcases h with h | h
      · exact hM _ _ _ h.symm
      · simp at h
    · rcases h with h | h
      · exact hMK _ _ _ h.symm
      · simp at h
  · simp only [L3, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨k, rfl⟩ := ho
    exact ⟨fun k => by simp [COp.Ctl], fun k => by simp [COp.Ctl]⟩
  · have : ∀ (k : ℕ) (a : Fin (k + 1) → Lw n m r) (s : Fin k → Lw n m r) (w : Lw n m r),
        (∀ i, a i ≠ w) → (∀ i, s i ≠ w) → ∀ o ∈ chain k a s, ¬ o.Ctl w := by
      intro k
      induction k with
      | zero =>
        intro a s w _ _ o ho
        simp only [chain, List.mem_singleton] at ho
        subst ho
        simp [COp.Ctl]
      | succ k ih =>
        intro a s w ha hs o ho
        rcases List.mem_append.1 ho with ho | ho
        · exact ih _ _ w (fun i => ha _) (fun i => hs _) o ho
        · simp only [List.mem_singleton] at ho
          subst ho
          rintro (h | h)
          · exact ha _ h.symm
          · exact hs _ h.symm
    exact ⟨fun k => this _ _ _ _ (fun _ => by simp) (fun _ => by simp) o ho,
      fun k => this _ _ _ _ (fun _ => by simp) (fun _ => by simp) o ho⟩

lemma cT_ctls : ∀ o ∈ (cT : List (COp (Lw n m r))), (∀ k, ¬ o.Ctl (yw k)) ∧
    (∀ k, ¬ o.Ctl (wKq k)) :=
  cmp_ctls (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp)

lemma cS_ctls : ∀ o ∈ (cS : List (COp (Lw n m r))), (∀ k, ¬ o.Ctl (yw k)) ∧
    (∀ k, ¬ o.Ctl (wKq k)) :=
  cmp_ctls (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp)

lemma cT_targets : ∀ o ∈ (cT : List (COp (Lw n m r))), ∃ w : Wk n m, o.target = anw (aWk w) :=
  cmp_targets

lemma cS_targets : ∀ o ∈ (cS : List (COp (Lw n m r))), ∃ w : Wk n m, o.target = anw (aWk w) :=
  cmp_targets

/-- The stage-0 oracle circuit. -/
lemma circ_oracle (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (χ : β (m := m) A → ℂ) :
    circMat noOrc ((gatesOf (sand cT oD)).map (Gate.map (rho A inp out))) *ᵥ G A ω χ =
      G A ω (Ob A ω inp out χ) := by
  have hout : Function.Injective out := h.comp (g := Sum.elim inp out) (f := Sum.inr)
    Sum.inr_injective
  have hD : ∀ o' ∈ (oD : List (COp (Lw n m (m + 1)))), ∃ j, o'.target = yw j := by
    intro o' ho'
    simp only [oD, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ho'
    rcases ho' with ⟨i, rfl⟩ | rfl | rfl <;> exact ⟨_, rfl⟩
  have hDc : ∀ o' ∈ (oD : List (COp (Lw n m (m + 1)))), ∀ j, ¬ o'.Ctl (yw j) := by
    intro o' ho' j
    simp only [oD, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ho'
    rcases ho' with ⟨i, rfl⟩ | rfl | rfl <;> simp [COp.Ctl]
  refine circ_sand A ω inp out h cT oD cT_valid oD_valid ?_ ?_ χ _ ?_ ?_
  · intro o' ho' o'' ho''
    obtain ⟨j, hj⟩ := hD o' ho'
    rw [hj]
    rcases List.mem_append.1 ho'' with h'' | h''
    · exact (cT_ctls o'' h'').1 j
    · exact hDc o'' h'' j
  · intro o' ho' o'' ho''
    obtain ⟨j, hj⟩ := hD o' ho'
    obtain ⟨w, hw⟩ := cT_targets o'' ho''
    rw [hj, hw]
    simp
  · intro f g hf g1 g2
    have e : prj A g = (tq A inp out (ob ω (f ∘ gB A)) (f ∘ Sum.inl), (prj (m := m) A f).2) := by
      refine prj_query A inp out hout _ f g _ g1 g2 (fun j => ?_) (fun a => ?_) (fun j => ?_)
        (rho_inj A inp out h)
      · have hs := cT_spec A ω inp out f hf
        simp only at hs
        set c := exec (cT : List (COp (Lw n m (m + 1)))) (f ∘ rho A inp out) with hc
        have hB' : ∀ k, c (wBq k) = f (gB A k) := fun k =>
          hs.2.2 (wBq k) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
        unfold oD
        rw [delta_append, delta_finRange]
        have h2 : delta [COp.x (yw (Fin.last m)), .cnot wc (yw (Fin.last m))] c (yw j) =
            if j = Fin.last m then 1 + c wc else 0 := by
          by_cases hj : j = Fin.last m
          · subst hj
            simp [delta, COp.target, COp.val]
          · rw [if_neg hj]
            simp [delta, COp.target, Ne.symm hj]
        rw [h2]
        simp only [COp.target, COp.val]
        unfold ob
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [if_pos rfl]
          simp only [yw, Sum.inr.injEq, Sum.inl.injEq, Fin.castSucc_ne_last, if_false,
            Finset.sum_const_zero, zero_add]
          rw [hs.2.1]
          have key : ∀ q : Prop, [Decidable q] → (1 : ZMod 2) + (if q then 1 else 0) =
              encOpt (if q then some (f ∘ gB A) else none) (Fin.last m) := by
            intro q _
            split_ifs
            · simp only [encOpt, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
              decide
            · simp only [encOpt, Fin.val_last, lt_irrefl, if_false]
              rw [add_zero]
          classical exact key _
        · rw [if_neg (Fin.castSucc_ne_last i), add_zero]
          simp only [yw, Sum.inr.injEq, Sum.inl.injEq, Fin.castSucc_inj, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          rw [hB', hs.2.1]
          have key : ∀ q : Prop, [Decidable q] → (if q then (1 : ZMod 2) else 0) * f (gB A i) =
              encOpt (if q then some (f ∘ gB A) else none) i.castSucc := by
            intro q _
            split_ifs
            · simp [encOpt, i.2]
            · simp [encOpt, i.2]
          classical exact key _
      · refine delta_off _ _ _ (fun o' ho' => ?_)
        obtain ⟨j, hj⟩ := hD o' ho'
        rw [hj]; simp
      · refine delta_off _ _ _ (fun o' ho' => ?_)
        obtain ⟨j', hj⟩ := hD o' ho'
        rw [hj]; simp
    rw [e]
    rfl
  · intro o' ho' r'
    obtain ⟨j, hj⟩ := hD o' ho'
    rw [hj]
    exact Sum.inl_ne_inr

/-- The circuit writing `κ` into the key register. -/
lemma circ_xk (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (χ : β (m := m) A → ℂ) :
    circMat noOrc ((gatesOf (sand xkC xkD)).map (Gate.map (rho A inp out))) *ᵥ G A ω χ =
      G A ω (xK A (kR A ω inp) χ) := by
  have hρ := rho_inj (m := m) A inp out h
  have hD : ∀ o' ∈ (xkD : List (COp (Lw n m (m + 1)))), ∃ i : Fin n,
      o' = .toff we (wwr (j2 i)) (wKq i) := by
    intro o' ho'
    simp only [xkD, List.mem_map, List.mem_finRange, true_and] at ho'
    obtain ⟨i, rfl⟩ := ho'
    exact ⟨i, rfl⟩
  have hCt : ∀ o' ∈ (xkC : List (COp (Lw n m (m + 1)))),
      (∀ i, o'.target ≠ wKq i) ∧ ∀ i, ¬ o'.Ctl (wKq i) := by
    intro o' ho'
    simp only [xkC, List.mem_append, List.mem_singleton] at ho'
    rcases ho' with (ho' | ho') | rfl
    · obtain ⟨w, hw⟩ := cT_targets o' ho'
      exact ⟨fun i => by rw [hw]; simp, (cT_ctls o' ho').2⟩
    · simp only [orOps, List.mem_append, List.mem_singleton] at ho'
      rcases ho' with (ho' | ho') | rfl
      · simp only [L5, List.mem_map, List.mem_finRange, true_and] at ho'
        obtain ⟨k, rfl⟩ := ho'
        exact ⟨fun i => by simp [COp.target], fun i => by simp [COp.Ctl]⟩
      · obtain ⟨k, hk⟩ := chain_target _ _ _ o' ho'
        refine ⟨fun i => by rw [hk]; simp, fun i => ?_⟩
        have : ∀ (k : ℕ) (a : Fin (k + 1) → Lw n m (m + 1)) (s : Fin k → Lw n m (m + 1))
            (w : Lw n m (m + 1)), (∀ i, a i ≠ w) → (∀ i, s i ≠ w) → ∀ o ∈ chain k a s,
              ¬ o.Ctl w := by
          intro k
          induction k with
          | zero =>
            intro a s w _ _ o ho
            simp only [chain, List.mem_singleton] at ho
            subst ho
            simp [COp.Ctl]
          | succ k ih =>
            intro a s w ha hs o ho
            rcases List.mem_append.1 ho with ho | ho
            · exact ih _ _ w (fun i => ha _) (fun i => hs _) o ho
            · simp only [List.mem_singleton] at ho
              subst ho
              rintro (h | h)
              · exact ha _ h.symm
              · exact hs _ h.symm
        exact this _ _ _ _ (fun _ => by simp) (fun _ => by simp) o' ho'
      · exact ⟨fun i => by simp [COp.target], fun i => by simp [COp.Ctl]⟩
    · exact ⟨fun i => by simp [COp.target], fun i => by simp [COp.Ctl]⟩
  refine circ_sand A ω inp out h xkC xkD xkC_valid xkD_valid ?_ ?_ χ _ ?_ ?_
  · intro o' ho' o'' ho''
    obtain ⟨i, rfl⟩ := hD o' ho'
    rcases List.mem_append.1 ho'' with h'' | h''
    · exact (hCt o'' h'').2 i
    · obtain ⟨i', rfl⟩ := hD o'' h''
      simp [COp.Ctl, COp.target]
  · intro o' ho' o'' ho''
    obtain ⟨i, rfl⟩ := hD o' ho'
    exact (hCt o'' ho'').1 i
  · intro f g hf g1 g2
    set b := f ∘ rho A inp out with hb
    set c := exec (xkC : List (COp (Lw n m (m + 1)))) b with hc
    have hs := cT_spec A ω inp out f hf
    simp only [← hb] at hs
    set c1 := exec (cT : List (COp (Lw n m (m + 1)))) b with hc1
    set c2 := exec (orOps : List (COp (Lw n m (m + 1)))) c1 with hc2
    have ec : c = (COp.toff wc wnz we).act c2 := by
      rw [hc]
      unfold xkC
      rw [exec_append, exec_append]
      rfl
    have hor := or_spec (n := n) (m := m) (r := m + 1) c1 (fun j => by
      rw [hs.2.2 (wor j) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)]
      exact rd_wk A ω inp out f hf _)
    have hB' : (fun k => c1 (wBq k)) = f ∘ gB A := by
      funext k
      exact hs.2.2 (wBq k) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    have hwe : c2 we = 0 := by
      rw [show c2 we = c1 we from hor.2 we (fun _ => by simp) (fun _ => by simp),
        hs.2.2 we (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)]
      exact rd_wk A ω inp out f hf _
    have hcwc : c2 wc = c1 wc := hor.2 wc (fun _ => by simp) (fun _ => by simp)
    have hce : c we = c1 wc * (if f ∘ gB A = 0 then 0 else 1) := by
      rw [ec]
      show Function.update c2 we (c2 we + c2 wc * c2 wnz) we = _
      rw [Function.update_self, hwe, zero_add, hcwc, show c2 wnz = _ from hor.1, hB']
    have hcw : ∀ i, c (wwr i) = c1 (wwr i) := by
      intro i
      rw [ec]
      show Function.update c2 we (c2 we + c2 wc * c2 wnz) (wwr i) = _
      rw [Function.update_of_ne (by simp)]
      exact hor.2 (wwr i) (fun _ => by simp) (fun _ => by simp)
    have hdk : ∀ i, delta xkD c (wKq i) = kR A ω inp (f ∘ Sum.inl) (f ∘ gB A) i := by
      intro i
      unfold xkD
      rw [delta_finRange, Finset.sum_eq_single i]
      · simp only [COp.target, if_true, COp.val]
        rw [hce, hcw, hs.1, hs.2.1]
        unfold kR
        by_cases h1 : cc ω (zq A inp (f ∘ Sum.inl))
        · by_cases h2 : f ∘ gB A = 0
          · rw [if_pos h1, if_pos h2, if_neg (fun h' : _ ∧ f ∘ gB A ≠ 0 => h'.2 h2)]
            simp
          · rw [if_pos h1, if_neg h2, if_pos ⟨h1, h2⟩]
            simp
        · rw [if_neg h1, if_neg (fun h' : cc ω (zq A inp (f ∘ Sum.inl)) ∧ f ∘ gB A ≠ 0 => h1 h'.1)]
          simp
      · intro k _ hk
        rw [if_neg]
        simp [COp.target, hk]
      · simp
    have hdo : ∀ x, (∀ i, x ≠ wKq i) → delta xkD c x = 0 := by
      intro x hx
      refine delta_off _ _ _ (fun o' ho' => ?_)
      obtain ⟨i, rfl⟩ := hD o' ho'
      exact (hx i).symm
    have hsame : ∀ x : Lw n m (m + 1), (∀ i, x ≠ wKq i) → g (rho A inp out x) = f (rho A inp out x) := by
      intro x hx
      have := congrFun g1 x
      rw [Pi.add_apply, hdo x hx, add_zero] at this
      exact this
    have e : prj A g = ((prj A f).1, (prj A f).2.1,
        (prj A f).2.2 + kR A ω inp (prj (m := m) A f).1 (prj (m := m) A f).2.1) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · funext x
        show g (.inl x) = f (.inl x)
        by_cases hr : ∃ y, rho (m := m) A inp out y = .inl x
        · obtain ⟨y, hy⟩ := hr
          rw [← hy]
          refine hsame y (fun i h => ?_)
          rw [h] at hy
          exact Sum.inr_ne_inl hy
        · exact g2 _ (fun y hy => hr ⟨y, hy⟩)
      · exact hsame (wBq i) (fun _ => by simp)
      · have := congrFun g1 (wKq i)
        rw [Pi.add_apply, hdk] at this
        exact this
    rw [e]
    rfl
  · intro o' ho' r'
    obtain ⟨i, rfl⟩ := hD o' ho'
    intro h
    have := wX_inj A h
    rcases r' with r' | r' <;> simp [restA] at this

lemma circ_mx (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (χ : β (m := m) A → ℂ) :
    circMat noOrc ((mx : List (CG (Lw n m (m + 1)))).map (Gate.map (rho A inp out))) *ᵥ G A ω χ =
      G A ω (Mr A ω inp χ) := by
  have hh : (hadB : List (CG (Lw n m (m + 1)))).map (Gate.map (rho A inp out)) =
      (List.finRange m).map fun j => (Gate.one (gB A j) uH : CG (XW A)) := by
    unfold hadB
    rw [List.map_map]
    rfl
  unfold mx Mr
  rw [List.map_append, List.map_append, circMat_append, circMat_append, ← mulVec_mulVec,
    ← mulVec_mulVec, hh, circ_had, circ_xk A ω inp out h, circ_had]

lemma map_impl (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
    (out : Fin (gOutLen m m o) → A.W) :
    ((extH n m).impl o).map (Gate.map
      (Sum.elim (fun j => Sum.inl (Sum.inr (inp j)))
        (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr))) =
      (lcirc (n := n) (m := m) o).map (Gate.map (rho A inp out)) := by
  show ((lcirc o).map (Gate.map (Sum.map id (Sum.map id (en n m))))).map _ = _
  refine (List.map_map ..).trans (List.map_congr_left fun g _ => ?_)
  have hf : ∀ x : Lw n m (gOutLen m m o),
      (Sum.elim (fun j => (Sum.inl (Sum.inr (inp j)) : XW (m := m) A))
        (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr))
        (Sum.map id (Sum.map id (en n m)) x) = rho A inp out x := by
    rintro (x | x | x) <;> rfl
  cases g with
  | one c U => exact congrArg (fun w => Gate.one w U) (hf c)
  | two c₁ c₂ U => exact congrArg₂ (fun a b => Gate.two a b U) (hf c₁) (hf c₂)
  | query k i o' => exact k.elim

lemma circ_stage0 (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (χ : β (m := m) A → ℂ) :
    circMat noOrc ((stage0C : List (CG (Lw n m (m + 1)))).map (Gate.map (rho A inp out))) *ᵥ
      G A ω χ = G A ω (Mr A ω inp (Ob A ω inp out (Mr A ω inp χ))) := by
  unfold stage0C
  rw [List.map_append, List.map_append, circMat_append, circMat_append, ← mulVec_mulVec,
    ← mulVec_mulVec, circ_mx A ω inp out h, circ_oracle A ω inp out h, circ_mx A ω inp out h]

/-- The substituted circuit of one adversary gate. -/
noncomputable def subg (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)) :
    List (CG (XW (m := m) A)) :=
  match g with
    | .one c U => [.one (Sum.inl (Sum.inr c)) U]
    | .two c₁ c₂ U => [.two (Sum.inl (Sum.inr c₁)) (Sum.inl (Sum.inr c₂)) U]
    | .query o inp out =>
        ((extH n m).impl o).map (Gate.map
          (Sum.elim (fun j => Sum.inl (Sum.inr (inp j)))
            (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr)))

lemma substCirc_eq (θ : ZMod 2) : (extH n m).substCirc A θ = (A.g1M θ).flatMap (subg A) := by
  unfold BBExt.substCirc
  refine List.flatMap_congr fun g _ => ?_
  cases g <;> rfl

lemma circ_gate (ω : GSample n n m m) (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m))
    (hg : g.WellFormed) (hq : ¬ g.Queries .stage1) (χ : β (m := m) A → ℂ) :
    circMat noOrc (subg A g) *ᵥ G A ω χ = G A ω (Rg A ω g χ) := by
  have single : ∀ g' : CG (XW (m := m) A), circMat noOrc [g'] = g'.mat noOrc := fun g' => by
    rw [circMat_cons, circMat_nil, one_mul]
  cases g with
  | one c U =>
    have e : (Gate.one (Sum.inl (Sum.inr c)) U : CG (XW (m := m) A)).mat noOrc =
        lift Sum.inl (gm A ω (.one c U)) :=
      gate_map_mat (ρ := (Sum.inl : Fin n ⊕ A.W → XW (m := m) A)) Sum.inl_injective (gOrc .search ω)
        (.one (Sum.inr c) U)
    exact (congrArg (fun M => M *ᵥ G A ω χ) ((single _).trans e)).trans (G_lift A ω _ χ)
  | two c₁ c₂ U =>
    have e : (Gate.two (Sum.inl (Sum.inr c₁)) (Sum.inl (Sum.inr c₂)) U :
          CG (XW (m := m) A)).mat noOrc = lift Sum.inl (gm A ω (.two c₁ c₂ U)) :=
      gate_map_mat (ρ := (Sum.inl : Fin n ⊕ A.W → XW (m := m) A)) Sum.inl_injective (gOrc .search ω)
        (.two (Sum.inr c₁) (Sum.inr c₂) U)
    exact (congrArg (fun M => M *ᵥ G A ω χ) ((single _).trans e)).trans (G_lift A ω _ χ)
  | query o inp out =>
    have h : Function.Injective (Sum.elim inp out) := hg
    show circMat noOrc (((extH n m).impl o).map _) *ᵥ G A ω χ = _
    rw [map_impl]
    cases o with
    | memT =>
      refine circ_mem A ω inp out h cT cT_valid (fun o ho j => ?_) (fun o ho => (cT_ctls o ho).1)
        (gOrc .search ω .memT) (fun f hf => ?_) χ
      · obtain ⟨w, hw⟩ := cT_targets o ho
        rw [hw]; simp
      · have hs := cT_spec (r := 1) A ω inp out f hf
        refine hs.2.1.trans ?_
        classical
        show _ = if zq A inp (f ∘ Sum.inl) - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1
          then (1 : ZMod 2) else 0
        refine if_congr ?_ rfl rfl
        unfold cc cosetMem
        rw [if_pos rfl]
    | memS =>
      refine circ_mem A ω inp out h cS cS_valid (fun o ho j => ?_) (fun o ho => (cS_ctls o ho).1)
        (gOrc .search ω .memS) (fun f hf => ?_) χ
      · obtain ⟨w, hw⟩ := cS_targets o ho
        rw [hw]; simp
      · have hs := cS_spec (r := 1) A ω inp out f hf
        refine hs.trans ?_
        classical
        show _ = if zq A inp (f ∘ Sum.inl) - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)
          then (1 : ZMod 2) else 0
        exact if_congr Iff.rfl rfl rfl
    | stage0 =>
      exact circ_stage0 A ω inp out h χ
    | stage1 => exact absurd rfl hq

lemma circ_all (ω : GSample n n m m) (L : GCirc A.W (n + n + n) m m)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) (χ : β (m := m) A → ℂ) :
    circMat noOrc (L.flatMap (subg A)) *ᵥ G A ω χ =
      G A ω (L.foldl (fun χ g => Rg A ω g χ) χ) := by
  induction L generalizing χ with
  | nil => simp [circMat_nil]
  | cons g L ih =>
    rw [List.flatMap_cons, circMat_append, ← mulVec_mulVec,
      circ_gate A ω g (hL g (by simp)).1 (hL g (by simp)).2,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    rfl

end glob

end QubitTracking.Dev.Q713H
end

section
/-! The hybrid argument for the extractor of Lemma 7.1, and the reduction. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D QubitTracking.Dev.F45

open QubitTracking.Dev.Q713BCore (nv res nv_nonneg nv_sq nv_add_le)

section ops

variable {n m : ℕ} (A : MSAdv n n m m)

lemma normSq_beta (χ : β (m := m) A → ℂ) :
    normSq χ = ∑ f, ∑ b, ∑ k, Complex.normSq (χ (f, b, k)) := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

lemma normSq_beta' (χ : β (m := m) A → ℂ) :
    normSq χ = ∑ f, ∑ k, ∑ b, Complex.normSq (χ (f, b, k)) := by
  rw [normSq_beta]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-! #### the Hadamard transform on `𝐁` -/

lemma had_iso (v : Bits (Fin m) → ℂ) :
    ∑ b, Complex.normSq ((hadamard (Fin m) *ᵥ v) b) = ∑ b, Complex.normSq (v b) :=
  Q713BCore.iso_of_conjTranspose_mul (hadamard (Fin m)) (by rw [had_star, had_mul_had]) v

lemma hB_hB (χ : β (m := m) A → ℂ) : hB A (hB A χ) = χ := by
  funext p
  obtain ⟨f, b, k⟩ := p
  have h : hadamard (Fin m) *ᵥ (hadamard (Fin m) *ᵥ fun b' => χ (f, b', k)) =
      fun b' => χ (f, b', k) := by
    rw [mulVec_mulVec, had_mul_had, one_mulVec]
  exact congrFun h b

lemma hB_slice (χ : β (m := m) A → ℂ) (f : Bits (Fin n ⊕ A.W)) (k : Bits (Fin n)) :
    ∑ b, Complex.normSq (hB A χ (f, b, k)) = ∑ b, Complex.normSq (χ (f, b, k)) :=
  had_iso (fun b => χ (f, b, k))

lemma hB_iso (χ : β (m := m) A → ℂ) : normSq (hB A χ) = normSq χ := by
  rw [normSq_beta', normSq_beta']
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => hB_slice A χ f k

lemma hB_sub (χ χ' : β (m := m) A → ℂ) : hB A (χ - χ') = hB A χ - hB A χ' := by
  funext p
  simp only [hB, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! #### the key-register shift -/

lemma shift_shift (a b : Bits (Fin n)) : a + b + b = a := by
  funext i
  simp only [Pi.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma xK_xK (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n)) (χ : β (m := m) A → ℂ) :
    xK A κ (xK A κ χ) = χ := by
  funext p
  simp only [xK, shift_shift]

lemma xK_iso (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n)) (χ : β (m := m) A → ℂ) :
    normSq (xK A κ χ) = normSq χ := by
  rw [normSq_beta, normSq_beta]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
  exact Equiv.sum_comp (Equiv.addRight (κ f b)) (fun k => Complex.normSq (χ (f, b, k)))

lemma xK_sub (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n)) (χ χ' : β (m := m) A → ℂ) :
    xK A κ (χ - χ') = xK A κ χ - xK A κ χ' := rfl

/-! #### the oracle -/

lemma sumElim_inr {a r : ℕ} (inp : Fin a → A.W) (out : Fin r → A.W)
    (h : Function.Injective (Sum.elim inp out)) :
    Function.Injective (Sum.elim (Sum.inr ∘ inp : _ → Fin n ⊕ A.W) (Sum.inr ∘ out)) := by
  have : Sum.elim (Sum.inr ∘ inp : _ → Fin n ⊕ A.W) (Sum.inr ∘ out) =
      Sum.inr ∘ Sum.elim inp out := by
    funext x; cases x <;> rfl
  rw [this]
  exact Sum.inr_injective.comp h

variable (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
  (h : Function.Injective (Sum.elim inp out))

include h

lemma zq_tq (o : Bits (Fin (dd n)) → Bits (Fin (m + 1))) (f : Bits (Fin n ⊕ A.W)) :
    zq A inp (tq A inp out o f) = zq A inp f :=
  Q713BCore.tau_inp o _ _ (sumElim_inr A inp out h) f

omit h in
lemma xA_tq (o : Bits (Fin (dd n)) → Bits (Fin (m + 1))) (f : Bits (Fin n ⊕ A.W)) :
    xA A (tq A inp out o f) = xA A f := by
  funext i
  exact Q713BCore.tau_off o _ _ f (.inl i) (fun j => Sum.inr_ne_inl)

lemma tq_tq (o : Bits (Fin (dd n)) → Bits (Fin (m + 1))) (f : Bits (Fin n ⊕ A.W)) :
    tq A inp out o (tq A inp out o f) = f :=
  Q713BCore.tau_tau o _ _ (sumElim_inr A inp out h) f

lemma Ob_iso (χ : β (m := m) A → ℂ) : normSq (Ob A ω inp out χ) = normSq χ := by
  let e : β (m := m) A → β (m := m) A := fun p => (tq A inp out (ob ω p.2.1) p.1, p.2)
  have he : Function.Involutive e := fun p => by
    simp only [e, tq_tq A inp out h]
  exact Q713BCore.normSq_comp_equiv he.toPerm χ

end ops

section run

variable {n m : ℕ} (A : MSAdv n n m m) (ω : GSample n n m m)

abbrev AG : Type := Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)

/-- The purified action of an adversary gate: the value of `b₀` is read from `𝐁`. -/
noncomputable def Pg : AG (n := n) (m := m) A → (β (m := m) A → ℂ) → β (m := m) A → ℂ
  | .query .stage0 inp out, χ => Ob A ω inp out χ
  | .query .stage1 _ _, χ => χ
  | g, χ => lm A (gm A ω g) χ

/-- The idealized action: the key register is written with the anchor value `x`. -/
noncomputable def Qg : AG (n := n) (m := m) A → (β (m := m) A → ℂ) → β (m := m) A → ℂ
  | .query .stage0 inp out, χ => Mi A ω inp (Ob A ω inp out (Mi A ω inp χ))
  | .query .stage1 _ _, χ => χ
  | g, χ => lm A (gm A ω g) χ

lemma lm_iso (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ) (hM : Q713BCore.Iso M)
    (χ : β (m := m) A → ℂ) : normSq (lm A M χ) = normSq χ := by
  exact (Fintype.sum_prod_type_right _).trans
    ((Finset.sum_congr rfl fun y _ => hM (fun f => χ (f, y))).trans
      (Fintype.sum_prod_type_right (fun p : β (m := m) A => Complex.normSq (χ p))).symm)

lemma lm_sub (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ) (χ χ' : β (m := m) A → ℂ) :
    lm A M (χ - χ') = lm A M χ - lm A M χ' := by
  funext p
  show (M *ᵥ ((fun f => χ (f, p.2)) - fun f => χ' (f, p.2))) p.1 = _
  rw [mulVec_sub]
  rfl

lemma gm_iso (g : AG (n := n) (m := m) A) (hg : g.WellFormed) (orc) :
    Q713BCore.Iso ((g.map (Sum.inr : A.W → Fin n ⊕ A.W)).mat orc) :=
  Q713BCore.gate_iso orc _ (wf_map _ Sum.inr_injective g hg)

lemma Mr_iso (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) : normSq (Mr A ω inp χ) = normSq χ := by
  unfold Mr
  rw [hB_iso, xK_iso, hB_iso]

lemma Mi_iso (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) : normSq (Mi A ω inp χ) = normSq χ := by
  unfold Mi
  rw [hB_iso, xK_iso, hB_iso]

lemma Mr_sub (inp : Fin (dd n) → A.W) (χ χ' : β (m := m) A → ℂ) :
    Mr A ω inp (χ - χ') = Mr A ω inp χ - Mr A ω inp χ' := by
  unfold Mr
  rw [hB_sub, xK_sub, hB_sub]

lemma Mi_sub (inp : Fin (dd n) → A.W) (χ χ' : β (m := m) A → ℂ) :
    Mi A ω inp (χ - χ') = Mi A ω inp χ - Mi A ω inp χ' := by
  unfold Mi
  rw [hB_sub, xK_sub, hB_sub]

lemma Rg_iso (g : AG (n := n) (m := m) A) (hg : g.WellFormed) (χ : β (m := m) A → ℂ) :
    normSq (Rg A ω g χ) = normSq χ := by
  cases g with
  | one c U => exact lm_iso A _ (gm_iso A _ hg _) χ
  | two c₁ c₂ U => exact lm_iso A _ (gm_iso A _ hg _) χ
  | query o inp out =>
    cases o with
    | memT => exact lm_iso A _ (gm_iso A _ hg _) χ
    | memS => exact lm_iso A _ (gm_iso A _ hg _) χ
    | stage0 =>
      show normSq (Mr A ω inp (Ob A ω inp out (Mr A ω inp χ))) = _
      rw [Mr_iso, Ob_iso A ω inp out hg, Mr_iso]
    | stage1 => rfl

lemma Rg_sub (g : AG (n := n) (m := m) A) (χ χ' : β (m := m) A → ℂ) :
    Rg A ω g (χ - χ') = Rg A ω g χ - Rg A ω g χ' := by
  cases g with
  | one c U => exact lm_sub A _ χ χ'
  | two c₁ c₂ U => exact lm_sub A _ χ χ'
  | query o inp out =>
    cases o with
    | memT => exact lm_sub A _ χ χ'
    | memS => exact lm_sub A _ χ χ'
    | stage0 =>
      show Mr A ω inp (Ob A ω inp out (Mr A ω inp (χ - χ'))) =
        Mr A ω inp (Ob A ω inp out (Mr A ω inp χ)) - Mr A ω inp (Ob A ω inp out (Mr A ω inp χ'))
      rw [Mr_sub]
      exact Mr_sub A ω inp (Ob A ω inp out (Mr A ω inp χ)) (Ob A ω inp out (Mr A ω inp χ'))
    | stage1 => rfl

lemma Qg_iso (g : AG (n := n) (m := m) A) (hg : g.WellFormed) (χ : β (m := m) A → ℂ) :
    normSq (Qg A ω g χ) = normSq χ := by
  cases g with
  | one c U => exact lm_iso A _ (gm_iso A _ hg _) χ
  | two c₁ c₂ U => exact lm_iso A _ (gm_iso A _ hg _) χ
  | query o inp out =>
    cases o with
    | memT => exact lm_iso A _ (gm_iso A _ hg _) χ
    | memS => exact lm_iso A _ (gm_iso A _ hg _) χ
    | stage0 =>
      show normSq (Mi A ω inp (Ob A ω inp out (Mi A ω inp χ))) = _
      rw [Mi_iso, Ob_iso A ω inp out hg, Mi_iso]
    | stage1 => rfl

/-! #### the isometry writing the key -/

open Classical in
noncomputable def kJ (f : Bits (Fin n ⊕ A.W)) (b : Bits (Fin m)) : Bits (Fin n) :=
  if b ≠ 0 then xA A f else 0

noncomputable def Jm (χ : β (m := m) A → ℂ) : β (m := m) A → ℂ :=
  hB A (xK A (kJ A) (hB A χ))

lemma Jm_Jm (χ : β (m := m) A → ℂ) : Jm A (Jm A χ) = χ := by
  unfold Jm
  rw [hB_hB, xK_xK, hB_hB]

lemma Jm_iso (χ : β (m := m) A → ℂ) : normSq (Jm A χ) = normSq χ := by
  unfold Jm
  rw [hB_iso, xK_iso, hB_iso]

/-- `J` only looks at the fibre over the same `𝐀 W` basis state. -/
lemma Jm_fibre (χ χ' : β (m := m) A → ℂ) (p : β (m := m) A)
    (h : ∀ b k, χ (p.1, b, k) = χ' (p.1, b, k)) : Jm A χ p = Jm A χ' p := by
  unfold Jm hB xK
  refine Finset.sum_congr rfl fun b' _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b'' _ => ?_
  rw [h]

open Classical in
lemma Mi_eq (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) (p : β (m := m) A) :
    Mi A ω inp χ p = if cc ω (zq A inp p.1) then Jm A χ p else χ p := by
  split_ifs with h
  · have e : ∀ b, kI A ω inp p.1 b = kJ A p.1 b := by
      intro b
      unfold kI kJ
      simp only [h, true_and]
    show (∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2 + kI A ω inp p.1 b')) =
      ∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2 + kJ A p.1 b')
    simp only [e]
  · have e : ∀ b, kI A ω inp p.1 b = 0 := by
      intro b
      unfold kI
      rw [if_neg (fun h' => h h'.1)]
    have : Mi A ω inp χ p = hB A (hB A χ) p := by
      show (∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2 + kI A ω inp p.1 b')) =
        ∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2)
      simp only [e, add_zero]
    rw [this, hB_hB]

lemma Q_J_stage0 (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (χ : β (m := m) A → ℂ) :
    Mi A ω inp (Ob A ω inp out (Mi A ω inp (Jm A χ))) = Jm A (Ob A ω inp out χ) := by
  classical
  have h1 : ∀ p, Mi A ω inp (Jm A χ) p =
      if cc ω (zq A inp p.1) then χ p else Jm A χ p := by
    intro p
    rw [Mi_eq, Jm_Jm]
  set χ2 := Ob A ω inp out (Mi A ω inp (Jm A χ)) with hχ2
  have h2 : ∀ p, χ2 p = if cc ω (zq A inp p.1) then Ob A ω inp out χ p
      else Jm A χ (tq A inp out (ob ω p.2.1) p.1, p.2) := by
    intro p
    rw [hχ2]
    show Mi A ω inp (Jm A χ) (tq A inp out (ob ω p.2.1) p.1, p.2) = _
    rw [h1]
    simp only [zq_tq A inp out h]
    rfl
  funext p
  rw [Mi_eq]
  split_ifs with hc
  · refine Jm_fibre A _ _ p (fun b k => ?_)
    rw [h2, if_pos hc]
  · rw [h2, if_neg hc]
    have hob : ∀ b : Bits (Fin m), tq A inp out (ob ω b) p.1 =
        tq A inp out (ob ω p.2.1) p.1 := by
      intro b
      have : ob ω b (zq A inp p.1) = ob ω p.2.1 (zq A inp p.1) := by
        unfold ob
        rw [if_neg hc, if_neg hc]
      unfold tq Q713BCore.tau
      have e : p.1 ∘ (Sum.inr ∘ inp) = zq A inp p.1 := rfl
      rw [e, this]
    unfold Jm hB xK
    refine Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun b'' _ => ?_
    congr 1
    have hk : kJ A (tq A inp out (ob ω p.2.1) p.1) b' = kJ A p.1 b' := by
      unfold kJ
      rw [xA_tq]
    show χ (tq A inp out (ob ω p.2.1) p.1, b'', _) = χ (tq A inp out (ob ω b'') p.1, b'', _)
    rw [hob b'', hk]

lemma lm_hB (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ) (χ : β (m := m) A → ℂ) :
    lm A M (hB A χ) = hB A (lm A M χ) := by
  funext p
  simp only [lm, hB, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => ?_
  ring

lemma lm_xK (M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ)
    (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n))
    (hM : ∀ f g, M f g ≠ 0 → κ f = κ g) (χ : β (m := m) A → ℂ) :
    lm A M (xK A κ χ) = xK A κ (lm A M χ) := by
  funext p
  simp only [lm, xK, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h0 : M p.1 g = 0
  · simp [h0]
  · rw [hM p.1 g h0]

lemma map_touches' {ι ι' κ : Type} {inLen outLen : κ → ℕ} (e : ι → ι') (g : Gate ι κ inLen outLen)
    (i : ι') (h : (g.map e).Touches i) : ∃ w, e w = i := by
  cases g with
  | one c U => exact ⟨c, h.symm⟩
  | two c₁ c₂ U =>
    rcases h with h | h
    · exact ⟨c₁, h.symm⟩
    · exact ⟨c₂, h.symm⟩
  | query k inp out =>
    rcases h with ⟨j, h⟩ | ⟨j, h⟩
    · exact ⟨inp j, h⟩
    · exact ⟨out j, h⟩

lemma gm_xA (g : AG (n := n) (m := m) A) (f f' : Bits (Fin n ⊕ A.W))
    (h : gm A ω g f f' ≠ 0) : xA A f = xA A f' := by
  funext i
  refine (Q713BCore.gate_loc _ _).supp f f' h (.inl i) (fun ht => ?_)
  obtain ⟨w, hw⟩ := map_touches' _ _ _ ht
  exact Sum.inr_ne_inl hw

lemma lm_J (g : AG (n := n) (m := m) A) (χ : β (m := m) A → ℂ) :
    lm A (gm A ω g) (Jm A χ) = Jm A (lm A (gm A ω g) χ) := by
  unfold Jm
  rw [lm_hB, lm_xK, lm_hB]
  intro f f' h
  funext b
  unfold kJ
  rw [gm_xA A ω g f f' h]

lemma Q_J (g : AG (n := n) (m := m) A) (hg : g.WellFormed) (χ : β (m := m) A → ℂ) :
    Qg A ω g (Jm A χ) = Jm A (Pg A ω g χ) := by
  cases g with
  | one c U => exact lm_J A ω _ χ
  | two c₁ c₂ U => exact lm_J A ω _ χ
  | query o inp out =>
    cases o with
    | memT => exact lm_J A ω _ χ
    | memS => exact lm_J A ω _ χ
    | stage0 => exact Q_J_stage0 A ω inp out hg χ
    | stage1 => rfl

noncomputable def runR (L : List (AG (n := n) (m := m) A)) (χ : β (m := m) A → ℂ) :=
  L.foldl (fun χ g => Rg A ω g χ) χ
noncomputable def runP (L : List (AG (n := n) (m := m) A)) (χ : β (m := m) A → ℂ) :=
  L.foldl (fun χ g => Pg A ω g χ) χ
noncomputable def runQ (L : List (AG (n := n) (m := m) A)) (χ : β (m := m) A → ℂ) :=
  L.foldl (fun χ g => Qg A ω g χ) χ

lemma runR_concat (L : List (AG (n := n) (m := m) A)) (g) (χ : β (m := m) A → ℂ) :
    runR A ω (L ++ [g]) χ = Rg A ω g (runR A ω L χ) := by simp [runR]
lemma runP_concat (L : List (AG (n := n) (m := m) A)) (g) (χ : β (m := m) A → ℂ) :
    runP A ω (L ++ [g]) χ = Pg A ω g (runP A ω L χ) := by simp [runP]
lemma runQ_concat (L : List (AG (n := n) (m := m) A)) (g) (χ : β (m := m) A → ℂ) :
    runQ A ω (L ++ [g]) χ = Qg A ω g (runQ A ω L χ) := by simp [runQ]

lemma runQ_J (L : List (AG (n := n) (m := m) A)) (hL : ∀ g ∈ L, g.WellFormed)
    (χ : β (m := m) A → ℂ) : runQ A ω L (Jm A χ) = Jm A (runP A ω L χ) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L g ih =>
    rw [runQ_concat, runP_concat, ih (fun x hx => hL x (List.mem_append_left _ hx)),
      Q_J A ω g (hL g (by simp))]

lemma runQ_iso (L : List (AG (n := n) (m := m) A)) (hL : ∀ g ∈ L, g.WellFormed)
    (χ : β (m := m) A → ℂ) : normSq (runQ A ω L χ) = normSq χ := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L g ih =>
    rw [runQ_concat, Qg_iso A ω g (hL g (by simp)),
      ih (fun x hx => hL x (List.mem_append_left _ hx))]

lemma iso_nv {γ : Type} [Fintype γ] {a b : γ → ℂ} (h : normSq a = normSq b) : nv a = nv b := by
  rw [Q713BCore.nv_eq_sqrt, Q713BCore.nv_eq_sqrt, h]

lemma hybrid (L : List (AG (n := n) (m := m) A)) (hL : ∀ g ∈ L, g.WellFormed)
    (χ : β (m := m) A → ℂ) (e : ℕ → ℝ)
    (he : ∀ i, (hi : i < L.length) →
      nv (Rg A ω L[i] (runQ A ω (L.take i) χ) - Qg A ω L[i] (runQ A ω (L.take i) χ)) ≤ e i) :
    nv (runR A ω L χ - runQ A ω L χ) ≤ ∑ i ∈ Finset.range L.length, e i := by
  induction L using List.reverseRecOn with
  | nil => simp [runR, runQ, Q713BCore.nv_zero]
  | append_singleton L g ih =>
    have hlen : (L ++ [g]).length = L.length + 1 := by simp
    rw [hlen, Finset.sum_range_succ]
    have key : runR A ω (L ++ [g]) χ - runQ A ω (L ++ [g]) χ =
        Rg A ω g (runR A ω L χ - runQ A ω L χ) +
          (Rg A ω g (runQ A ω L χ) - Qg A ω g (runQ A ω L χ)) := by
      rw [runR_concat, runQ_concat, Rg_sub]; abel
    rw [key]
    refine le_trans (nv_add_le _ _) (add_le_add ?_ ?_)
    · rw [iso_nv (Rg_iso A ω g (hL g (by simp)) _)]
      refine ih (fun x hx => hL x (List.mem_append_left _ hx)) (fun i hi => ?_)
      have := he i (by rw [hlen]; omega)
      simpa [List.getElem_append_left hi, List.take_append_of_le_length (le_of_lt hi)] using this
    · have := he L.length (by rw [hlen]; omega)
      simpa using this

/-! #### off-coset components -/

/-- The query point lies in `T+v` but in the wrong coset of `S`. -/
def off (inp : Fin (dd n) → A.W) (f : Bits (Fin n ⊕ A.W)) : Prop :=
  cc ω (zq A inp f) ∧ kap ω (zq A inp f) ≠ xA A f

noncomputable instance (inp : Fin (dd n) → A.W) : DecidablePred (off A ω inp) :=
  Classical.decPred _

noncomputable def ro (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) : β (m := m) A → ℂ :=
  open Classical in fun p => if off A ω inp p.1 then χ p else 0

lemma ro_hB (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) :
    ro A ω inp (hB A χ) = hB A (ro A ω inp χ) := by
  classical
  funext p
  unfold ro hB
  dsimp only
  split_ifs
  · rfl
  · simp

lemma ro_xK (inp : Fin (dd n) → A.W) (κ : Bits (Fin n ⊕ A.W) → Bits (Fin m) → Bits (Fin n))
    (χ : β (m := m) A → ℂ) : ro A ω inp (xK A κ χ) = xK A κ (ro A ω inp χ) := rfl

lemma ro_J (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ) :
    ro A ω inp (Jm A χ) = Jm A (ro A ω inp χ) := by
  unfold Jm
  rw [ro_hB, ro_xK, ro_hB]

/-- On states without off-coset components the real and idealized key writings agree. -/
lemma Mr_eq_Mi (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ)
    (hχ : ∀ p, off A ω inp p.1 → χ p = 0) : Mr A ω inp χ = Mi A ω inp χ := by
  classical
  funext p
  show (∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2 + kR A ω inp p.1 b')) =
    ∑ b', hadamard (Fin m) p.2.1 b' * hB A χ (p.1, b', p.2.2 + kI A ω inp p.1 b')
  by_cases h : off A ω inp p.1
  · have : ∀ b k, hB A χ (p.1, b, k) = 0 := by
      intro b k
      unfold hB
      exact Finset.sum_eq_zero fun b' _ => by rw [hχ (p.1, b', k) h, mul_zero]
    simp only [this]
  · have : ∀ b, kR A ω inp p.1 b = kI A ω inp p.1 b := by
      intro b
      unfold kR kI
      by_cases hc : cc ω (zq A inp p.1) ∧ b ≠ 0
      · rw [if_pos hc, if_pos hc]
        by_contra hne
        exact h ⟨hc.1, hne⟩
      · rw [if_neg hc, if_neg hc]
    simp only [this]

lemma vanish_hB (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ)
    (hχ : ∀ p, off A ω inp p.1 → χ p = 0) : ∀ p, off A ω inp p.1 → hB A χ p = 0 := by
  intro p hp
  unfold hB
  exact Finset.sum_eq_zero fun b' _ => by rw [hχ (p.1, b', p.2.2) hp, mul_zero]

lemma vanish_Mi (inp : Fin (dd n) → A.W) (χ : β (m := m) A → ℂ)
    (hχ : ∀ p, off A ω inp p.1 → χ p = 0) : ∀ p, off A ω inp p.1 → Mi A ω inp χ p = 0 := by
  unfold Mi
  refine vanish_hB A ω inp _ (fun p hp => ?_)
  exact vanish_hB A ω inp χ hχ (p.1, p.2.1, _) hp

lemma stage0_diff (inp : Fin (dd n) → A.W) (out : Fin (m + 1) → A.W)
    (h : Function.Injective (Sum.elim inp out)) (ψ : β (m := m) A → ℂ) :
    nv (Rg A ω (.query .stage0 inp out) ψ - Qg A ω (.query .stage0 inp out) ψ) ≤
      2 * nv (ro A ω inp ψ) := by
  classical
  set r := ro A ω inp ψ with hr
  have hwf : (Gate.query GOrc.stage0 inp out : AG (n := n) (m := m) A).WellFormed := h
  have hrest : Rg A ω (.query .stage0 inp out) (ψ - r) = Qg A ω (.query .stage0 inp out) (ψ - r) := by
    have hv : ∀ p, off A ω inp p.1 → (ψ - r) p = 0 := by
      intro p hp
      rw [Pi.sub_apply, hr]
      unfold ro
      rw [if_pos hp, sub_self]
    show Mr A ω inp (Ob A ω inp out (Mr A ω inp (ψ - r))) =
      Mi A ω inp (Ob A ω inp out (Mi A ω inp (ψ - r)))
    rw [Mr_eq_Mi A ω inp _ hv]
    refine Mr_eq_Mi A ω inp _ (fun p hp => ?_)
    show Mi A ω inp (ψ - r) (tq A inp out (ob ω p.2.1) p.1, p.2) = 0
    refine vanish_Mi A ω inp _ hv _ ?_
    unfold off at hp ⊢
    rw [zq_tq A inp out h, xA_tq]
    exact hp
  have key : Rg A ω (.query .stage0 inp out) ψ - Qg A ω (.query .stage0 inp out) ψ =
      Rg A ω (.query .stage0 inp out) r - Qg A ω (.query .stage0 inp out) r := by
    have hQ : ∀ a b : β (m := m) A → ℂ, Qg A ω (.query .stage0 inp out) (a - b) =
        Qg A ω (.query .stage0 inp out) a - Qg A ω (.query .stage0 inp out) b := by
      intro a b
      show Mi A ω inp (Ob A ω inp out (Mi A ω inp (a - b))) =
        Mi A ω inp (Ob A ω inp out (Mi A ω inp a)) - Mi A ω inp (Ob A ω inp out (Mi A ω inp b))
      rw [Mi_sub]
      exact Mi_sub A ω inp (Ob A ω inp out (Mi A ω inp a)) (Ob A ω inp out (Mi A ω inp b))
    rw [Rg_sub, hQ] at hrest
    linear_combination (norm := module) hrest
  rw [key, sub_eq_add_neg]
  refine le_trans (nv_add_le _ _) ?_
  have hneg : ∀ v : β (m := m) A → ℂ, nv (-v) = nv v := fun v => by
    simp [Q713BCore.nv, WithLp.toLp_neg]
  rw [hneg, iso_nv (Rg_iso A ω _ hwf r), iso_nv (Qg_iso A ω _ hwf r)]
  linarith

/-! #### the purified run -/

/-- The sample with stage-0 value `b`. -/
def wb (b : Bits (Fin m)) : GSample n n m m :=
  (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2)

noncomputable def phi (L : List (AG (n := n) (m := m) A)) (v : Bits (Fin n ⊕ A.W) → ℂ)
    (b : Bits (Fin m)) : Bits (Fin n ⊕ A.W) → ℂ :=
  A.gmat (gOrc .search (wb ω b)) L *ᵥ v

lemma gmat_concat (orc) (L : List (AG (n := n) (m := m) A)) (g) :
    A.gmat orc (L ++ [g]) = (g.map Sum.inr).mat orc * A.gmat orc L := by
  unfold MSAdv.gmat
  rw [List.map_append, circMat_append]
  congr 1
  rw [List.map_cons, List.map_nil, circMat_cons, circMat_nil, one_mul]

noncomputable def chi0 (v : Bits (Fin n ⊕ A.W) → ℂ) : β (m := m) A → ℂ :=
  fun p => if p.2.1 = 0 ∧ p.2.2 = 0 then v p.1 else 0

noncomputable def sc (m : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ m)⁻¹

lemma had_zero_right (b : Bits (Fin m)) : hadamard (Fin m) b 0 = sc m := by
  simp [hadamard, sc, sgn_zero]

lemma had_zero_left (b : Bits (Fin m)) : hadamard (Fin m) 0 b = sc m := by
  simp [hadamard, sc, sgn_zero]

lemma sc_sq (m : ℕ) : sc m * sc m = ((2 : ℂ) ^ m)⁻¹ := by
  unfold sc
  rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

lemma normSq_sc (m : ℕ) : Complex.normSq (sc m) = ((2 : ℝ) ^ m)⁻¹ := by
  unfold sc
  rw [map_inv₀, map_pow, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

lemma Phi0_apply (v : Bits (Fin n ⊕ A.W) → ℂ) (p : β (m := m) A) :
    hB A (chi0 A v) p = if p.2.2 = 0 then sc m * v p.1 else 0 := by
  unfold hB chi0
  rw [Finset.sum_eq_single 0]
  · dsimp only
    simp only [true_and]
    rw [had_zero_right]
    split_ifs <;> simp
  · intro b _ hb
    rw [if_neg (fun h => hb h.1), mul_zero]
  · simp

lemma J_Phi0 (v : Bits (Fin n ⊕ A.W) → ℂ) :
    Jm A (hB A (chi0 (m := m) A v)) = hB A (chi0 A v) := by
  classical
  unfold Jm
  rw [hB_hB]
  have : xK A (kJ A) (chi0 (m := m) A v) = chi0 A v := by
    funext p
    unfold xK chi0 kJ
    dsimp only
    by_cases h : p.2.1 = 0
    · rw [if_neg (not_not_intro h), add_zero]
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  rw [this]

lemma Pg_prod (g : AG (n := n) (m := m) A) (hg : g.WellFormed) (hq : ¬ g.Queries .stage1)
    (F : Bits (Fin m) → Bits (Fin n ⊕ A.W) → ℂ) :
    Pg A ω g (fun p => if p.2.2 = 0 then sc m * F p.2.1 p.1 else 0) =
      fun p => if p.2.2 = 0 then
        sc m * ((g.map Sum.inr).mat (gOrc .search (wb ω p.2.1)) *ᵥ F p.2.1) p.1 else 0 := by
  have lin : ∀ M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ,
      lm A M (fun p : β (m := m) A => if p.2.2 = 0 then sc m * F p.2.1 p.1 else 0) =
        fun p => if p.2.2 = 0 then sc m * (M *ᵥ F p.2.1) p.1 else 0 := by
    intro M
    funext p
    unfold lm
    dsimp only
    split_ifs with h
    · simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [mulVec, dotProduct]
  cases g with
  | one c U => exact lin _
  | two c₁ c₂ U => exact lin _
  | query o inp out =>
    cases o with
    | memT => exact lin _
    | memS => exact lin _
    | stage0 =>
      funext p
      show (if p.2.2 = 0 then sc m * F p.2.1 (tq A inp out (ob ω p.2.1) p.1) else 0) = _
      have : (Gate.map (Sum.inr : A.W → Fin n ⊕ A.W) (.query GOrc.stage0 inp out)).mat
          (gOrc .search (wb ω p.2.1)) *ᵥ F p.2.1 =
          fun f => F p.2.1 (tq A inp out (ob ω p.2.1) f) := by
        have e : gOrc .search (wb ω p.2.1) .stage0 = ob ω p.2.1 := rfl
        show queryMat (gOrc .search (wb ω p.2.1) .stage0) (Sum.inr ∘ inp) (Sum.inr ∘ out) *ᵥ
          F p.2.1 = _
        rw [e]
        exact Q713BCore.queryMat_mulVec _ _ _ (sumElim_inr A inp out hg) _
      rw [this]
    | stage1 => exact absurd rfl hq

lemma runP_Phi0 (v : Bits (Fin n ⊕ A.W) → ℂ) (L : List (AG (n := n) (m := m) A))
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) :
    runP A ω L (hB A (chi0 A v)) =
      fun p => if p.2.2 = 0 then sc m * phi A ω L v p.2.1 p.1 else 0 := by
  induction L using List.reverseRecOn with
  | nil =>
    funext p
    show hB A (chi0 A v) p = _
    rw [Phi0_apply]
    have : phi A ω [] v p.2.1 = v := by
      unfold phi MSAdv.gmat
      rw [List.map_nil, circMat_nil, one_mulVec]
    rw [this]
  | append_singleton L g ih =>
    rw [runP_concat, ih (fun x hx => hL x (List.mem_append_left _ hx)),
      Pg_prod A ω g (hL g (by simp)).1 (hL g (by simp)).2]
    funext p
    unfold phi
    rw [gmat_concat, ← mulVec_mulVec]

lemma phi_iso (v : Bits (Fin n ⊕ A.W) → ℂ) (L : List (AG (n := n) (m := m) A))
    (hL : ∀ g ∈ L, g.WellFormed) (b : Bits (Fin m)) : normSq (phi A ω L v b) = normSq v := by
  unfold phi
  induction L using List.reverseRecOn with
  | nil => unfold MSAdv.gmat; rw [List.map_nil, circMat_nil, one_mulVec]
  | append_singleton L g ih =>
    rw [gmat_concat, ← mulVec_mulVec, gm_iso A g (hL g (by simp)),
      ih (fun x hx => hL x (List.mem_append_left _ hx))]

lemma card_B (m : ℕ) : (Fintype.card (Bits (Fin m)) : ℝ) = 2 ^ m := by
  simp [Fintype.card_fun, ZMod.card]

/-- Squared norm of the purified product state, restricted by a predicate on `𝐀 W`. -/
lemma normSq_prod (F : Bits (Fin m) → Bits (Fin n ⊕ A.W) → ℂ) :
    normSq (fun p : β (m := m) A => if p.2.2 = 0 then sc m * F p.2.1 p.1 else 0) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ b, normSq (F b) := by
  rw [normSq_beta]
  have : ∀ f b, (∑ k : Bits (Fin n),
      Complex.normSq (if k = 0 then sc m * F b f else 0)) = ((2 : ℝ) ^ m)⁻¹ *
        Complex.normSq (F b f) := by
    intro f b
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl, map_mul, normSq_sc]
    · intro k _ hk
      rw [if_neg hk, map_zero]
    · simp
  simp only [this]
  unfold normSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-! #### the success probability -/

open Classical in
noncomputable def Suc (χ : β (m := m) A → ℂ) : ℝ :=
  ∑ p, if xA A p.1 = p.2.2 then Complex.normSq (χ p) else 0

open Classical in
lemma Suc_eq (χ : β (m := m) A → ℂ) :
    Suc A χ = normSq (res (fun p : β (m := m) A => xA A p.1 = p.2.2) χ) := by
  rw [Q713BCore.normSq_res]
  unfold Suc
  exact Finset.sum_congr rfl fun _ _ => by congr

lemma Suc_perturb (a b : β (m := m) A → ℂ) :
    Suc A b - 2 * nv b * nv (a - b) ≤ Suc A a := by
  classical
  set S : β (m := m) A → Prop := fun p => xA A p.1 = p.2.2 with hS
  rw [Suc_eq, Suc_eq, ← nv_sq, ← nv_sq]
  have h1 : nv (res S b) ≤ nv b := by
    have := Q713BCore.normSq_res_le S b
    rw [← nv_sq, ← nv_sq] at this
    exact le_of_sq_le_sq this (nv_nonneg _)
  have h2 : nv (res S b) ≤ nv (res S a) + nv (a - b) := by
    have e : res S b = res S a + res S (b - a) := by
      funext p
      simp only [res, Pi.add_apply, Pi.sub_apply]
      split_ifs <;> ring
    have h3 : nv (res S (b - a)) ≤ nv (a - b) := by
      have := Q713BCore.normSq_res_le S (b - a)
      rw [← nv_sq, ← nv_sq] at this
      refine (le_of_sq_le_sq this (nv_nonneg _)).trans_eq (iso_nv ?_)
      unfold normSq
      exact Finset.sum_congr rfl fun p _ => by
        rw [Pi.sub_apply, Pi.sub_apply, ← Complex.normSq_neg, neg_sub]
    rw [e]
    exact (nv_add_le _ _).trans (add_le_add le_rfl h3)
  have h4 := nv_nonneg (res S a)
  have h5 := nv_nonneg (res S b)
  have h6 := nv_nonneg (a - b)
  have h7 : nv (res S b) * nv (a - b) ≤ nv b * nv (a - b) := mul_le_mul_of_nonneg_right h1 h6
  change nv (res S b) ^ 2 - 2 * nv b * nv (a - b) ≤ nv (res S a) ^ 2
  by_cases h : nv (a - b) ≤ nv (res S b)
  · have : (nv (res S b) - nv (a - b)) ^ 2 ≤ nv (res S a) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg (nv (a - b))]
  · push Not at h
    have : nv (res S b) * nv (res S b) ≤ nv (res S b) * nv (a - b) :=
      mul_le_mul_of_nonneg_left h.le h5
    nlinarith [sq_nonneg (nv (res S a)), mul_nonneg h5 h6]

lemma Suc_hB (χ : β (m := m) A → ℂ) : Suc A (hB A χ) = Suc A χ := by
  classical
  have key : ∀ χ' : β (m := m) A → ℂ, Suc A χ' =
      ∑ f, ∑ k, if xA A f = k then ∑ b, Complex.normSq (χ' (f, b, k)) else 0 := by
    intro χ'
    unfold Suc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  rw [key, key]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hB_slice]

lemma ideal_success (v : Bits (Fin n ⊕ A.W) → ℂ) (F : Bits (Fin m) → Bits (Fin n ⊕ A.W) → ℂ)
    (hF : ∀ b, normSq (F b) = normSq v) :
    normSq v - normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, F b f) ≤
      Suc A (Jm A (fun p : β (m := m) A => if p.2.2 = 0 then sc m * F p.2.1 p.1 else 0)) := by
  classical
  set Φ : β (m := m) A → ℂ := fun p => if p.2.2 = 0 then sc m * F p.2.1 p.1 else 0 with hΦ
  set Ψ := hB A Φ with hΨ
  have hΨ0 : ∀ f b k, k ≠ 0 → Ψ (f, b, k) = 0 := by
    intro f b k hk
    rw [hΨ]
    unfold hB
    exact Finset.sum_eq_zero fun b' _ => by
      rw [hΦ]
      simp only [if_neg hk, mul_zero]
  have hnΨ : normSq Ψ = normSq v := by
    rw [hΨ, hB_iso, hΦ, normSq_prod]
    simp only [hF]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_B, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  have hsum : normSq Ψ = ∑ f, ∑ b, Complex.normSq (Ψ (f, b, 0)) := by
    rw [normSq_beta]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single 0]
    · intro k _ hk
      rw [hΨ0 f b k hk, map_zero]
    · simp
  have hz : ∀ f, Ψ (f, 0, 0) = ((2 : ℂ) ^ m)⁻¹ * ∑ b, F b f := by
    intro f
    rw [hΨ]
    unfold hB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hΦ]
    simp only [if_true]
    rw [had_zero_left, ← mul_assoc, sc_sq]
  have hS : Suc A (Jm A Φ) = ∑ f, ∑ b, Complex.normSq (Ψ (f, b, xA A f + kJ A f b)) := by
    unfold Jm
    rw [Suc_hB, ← hΨ]
    unfold Suc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rfl
  have hle : ∀ f, (∑ b, Complex.normSq (Ψ (f, b, 0))) - Complex.normSq (Ψ (f, 0, 0)) ≤
      ∑ b, Complex.normSq (Ψ (f, b, xA A f + kJ A f b)) := by
    intro f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Bits (Fin m))),
      ← Finset.sum_erase_add (f := fun b => Complex.normSq (Ψ (f, b, xA A f + kJ A f b))) _
        (Finset.mem_univ (0 : Bits (Fin m))), add_sub_cancel_right]
    have e : ∀ b ∈ Finset.univ.erase (0 : Bits (Fin m)),
        Complex.normSq (Ψ (f, b, xA A f + kJ A f b)) = Complex.normSq (Ψ (f, b, 0)) := by
      intro b hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      have : xA A f + kJ A f b = 0 := by
        unfold kJ
        rw [if_pos hb0]
        funext i
        exact CharTwo.add_self_eq_zero _
      rw [this]
    rw [Finset.sum_congr rfl e]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun f _ => hle f
  rw [Finset.sum_sub_distrib, ← hsum, hnΨ] at h
  have e2 : (∑ f, Complex.normSq (Ψ (f, 0, 0))) =
      normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, F b f) := by
    unfold normSq
    exact Finset.sum_congr rfl fun f _ => by rw [hz]
  rw [e2, ← hS] at h
  exact h

/-! #### the per-sample bound -/

open Classical in
/-- The weight of the `i`-th query off the right coset, averaged over `b₀`. -/
noncomputable def Wt (v : Bits (Fin n ⊕ A.W) → ℂ) (L : List (AG (n := n) (m := m) A)) (i : ℕ) :
    ℝ :=
  match L[i]? with
  | some (.query .stage0 inp _) =>
      ((2 : ℝ) ^ m)⁻¹ * ∑ b, normSq (res (off A ω inp) (phi A ω (L.take i) v b))
  | _ => 0

lemma Wt_nonneg (v : Bits (Fin n ⊕ A.W) → ℂ) (L : List (AG (n := n) (m := m) A)) (i : ℕ) :
    0 ≤ Wt A ω v L i := by
  unfold Wt
  split
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => ?_)
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · exact le_rfl

set_option maxHeartbeats 2000000 in
lemma sample_bound (v : Bits (Fin n ⊕ A.W) → ℂ) (L : List (AG (n := n) (m := m) A))
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) :
    normSq v - normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, phi A ω L v b f) -
        4 * ∑ i ∈ Finset.range L.length, nv v * Real.sqrt (Wt A ω v L i) ≤
      Suc A (runR A ω L (hB A (chi0 A v))) := by
  classical
  set Φ0 := hB A (chi0 (m := m) A v) with hΦ0
  have hwf : ∀ g ∈ L, g.WellFormed := fun g hg => (hL g hg).1
  have hQ : ∀ i, runQ A ω (L.take i) Φ0 = Jm A (runP A ω (L.take i) Φ0) := by
    intro i
    have := runQ_J A ω (L.take i) (fun g hg => hwf g (List.mem_of_mem_take hg)) Φ0
    rwa [hΦ0, J_Phi0] at this
  have hQL : runQ A ω L Φ0 = Jm A (runP A ω L Φ0) := by
    have := hQ L.length
    rwa [List.take_length] at this
  have hΦn : normSq Φ0 = normSq v := by
    rw [hΦ0, hB_iso, normSq_beta]
    unfold normSq
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [chi0]
    · intro k _ hk
      simp [chi0, hk]
    · simp
    · intro b _ hb
      simp [chi0, hb]
    · simp
  have hI : nv (runQ A ω L Φ0) = nv v := by
    rw [Q713BCore.nv_eq_sqrt, Q713BCore.nv_eq_sqrt, (runQ_iso A ω L hwf Φ0).trans hΦn]
  have hhyb : nv (runR A ω L Φ0 - runQ A ω L Φ0) ≤
      ∑ i ∈ Finset.range L.length, 2 * Real.sqrt (Wt A ω v L i) := by
    refine hybrid A ω L hwf Φ0 _ (fun i hi => ?_)
    have hget : L[i]? = some L[i] := List.getElem?_eq_getElem hi
    have hmem : L[i] ∈ L := List.getElem_mem hi
    have other : (∀ ψ, Rg A ω L[i] ψ = Qg A ω L[i] ψ) →
        nv (Rg A ω L[i] (runQ A ω (L.take i) Φ0) - Qg A ω L[i] (runQ A ω (L.take i) Φ0)) ≤
          2 * Real.sqrt (Wt A ω v L i) := by
      intro h
      rw [h, sub_self, Q713BCore.nv_zero]
      positivity
    rcases hg : L[i] with ⟨c, U⟩ | ⟨c₁, c₂, U⟩ | ⟨o, inp, out⟩
    · rw [hg] at other; exact other (fun _ => rfl)
    · rw [hg] at other; exact other (fun _ => rfl)
    · rw [hg] at other hmem hget
      cases o with
      | memT => exact other (fun _ => rfl)
      | memS => exact other (fun _ => rfl)
      | stage1 => exact other (fun _ => rfl)
      | stage0 =>
        have h : Function.Injective (Sum.elim inp out) := hwf _ hmem
        refine (stage0_diff A ω inp out h _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have hW : Wt A ω v L i = normSq (ro A ω inp (runP A ω (L.take i) Φ0)) := by
          have e : ro A ω inp (runP A ω (L.take i) Φ0) =
              fun p => if p.2.2 = 0 then
                sc m * res (off A ω inp) (phi A ω (L.take i) v p.2.1) p.1 else 0 := by
            rw [hΦ0, runP_Phi0 A ω v _ (fun g hg => hL g (List.mem_of_mem_take hg))]
            funext p
            unfold ro res
            by_cases ho : off A ω inp p.1
            · rw [if_pos ho, if_pos ho]
            · rw [if_neg ho, if_neg ho, mul_zero, ite_self]
          rw [e, normSq_prod A (fun b => res (off A ω inp) (phi A ω (L.take i) v b))]
          unfold Wt
          rw [hget]
        rw [hW, ← Q713BCore.nv_eq_sqrt, hQ i, ro_J]
        exact le_of_eq (iso_nv (Jm_iso A _))
  have hP := Suc_perturb A (runR A ω L Φ0) (runQ A ω L Φ0)
  have hid : normSq v - normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, phi A ω L v b f) ≤
      Suc A (runQ A ω L Φ0) := by
    rw [hQL, hΦ0, runP_Phi0 A ω v L hL]
    exact ideal_success A v (phi A ω L v) (phi_iso A ω v L hwf)
  have h2 : 2 * nv v * nv (runR A ω L Φ0 - runQ A ω L Φ0) ≤
      4 * ∑ i ∈ Finset.range L.length, nv v * Real.sqrt (Wt A ω v L i) := by
    refine (mul_le_mul_of_nonneg_left hhyb (mul_nonneg (by norm_num) (nv_nonneg v))).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hI] at hP
  linarith

end run

/-! ### the extractor's output -/

section out

variable {n m : ℕ} (A : MSAdv n n m m) (ω : GSample n n m m)

lemma step_gate (g : CG (Anc n m)) :
    (extH n m).stepMat A (.gate (g.map (en n m))) = (g.map (wX A)).mat noOrc := by
  have e : (g.map (en n m)).map (Sum.inr : Fin (kA n m) → XW (m := m) A) = g.map (wX A) := by
    cases g <;> rfl
  show ((g.map (en n m)).map Sum.inr).mat _ = _
  rw [e]

lemma run_pre (v : Bits (Fin n ⊕ A.W) → ℂ) :
    Q713BCore.run ((extH n m).stepMat A) (pre n m)
        (fun f : Bits (XW (m := m) A) => v (f ∘ Sum.inl) *
          (if f ∘ Sum.inr = fun a => Sum.elim (St (BBExt.skVal ω) 0 0) 0 ((en n m).symm a)
            then 1 else 0)) =
      fun f => v (f ∘ Sum.inl) *
        (if f ∘ Sum.inr = fun a => Sum.elim (a1 ω) 0 ((en n m).symm a) then 1 else 0) := by
  classical
  set σ : AW (KK n) (dd n) → XW (m := m) A := fun w => wX A (aInv w) with hσ
  have hσi : Function.Injective σ := fun a b h => Sum.inl_injective (wX_inj A h)
  set ops := invOps (K := KK n) (d := dd n) kk id (expo (dd n)) with hops
  set L := ops.map (COp.map σ) with hL
  have hv : ∀ o ∈ L, o.Valid := push_valid hσi _ (invOps_valid _ _ _)
  have hrun : ∀ ψ : Bits (XW (m := m) A) → ℂ,
      Q713BCore.run ((extH n m).stepMat A) (pre n m) ψ = circMat noOrc (gatesOf L) *ᵥ ψ := by
    intro ψ
    have e : gatesOf L = (gatesOf (preOps n m)).map (Gate.map (wX A)) := by
      rw [← gatesOf_map _ (wX_inj A)]
      unfold preOps
      rw [hL, List.map_map]
      refine congrArg gatesOf (List.map_congr_left fun o _ => ?_)
      cases o <;> rfl
    rw [circMat_mulVec, e]
    unfold pre Q713BCore.run
    rw [List.foldl_map, List.foldl_map]
    refine congrArg (fun F => List.foldl F ψ (gatesOf (preOps n m))) ?_
    funext w g
    rw [step_gate]
  rw [hrun, circ_cls L hv]
  funext f
  set g := exec L.reverse f with hg
  have g1 : g ∘ Sum.inl = f ∘ Sum.inl := by
    funext x
    show g (.inl x) = f (.inl x)
    rw [hg, hL, ← List.map_reverse]
    exact push_off _ _ _ (fun y => Sum.inr_ne_inl)
  show v (g ∘ Sum.inl) * _ = _
  rw [g1]
  refine congrArg (v (f ∘ Sum.inl) * ·) (if_congr ?_ rfl rfl)
  set a0 : Bits (Fin (kA n m)) :=
    fun a => Sum.elim (St (BBExt.skVal ω) 0 0) 0 ((en n m).symm a) with ha0
  set a1' : Bits (Fin (kA n m)) := fun a => Sum.elim (a1 ω) 0 ((en n m).symm a) with ha1
  set t : Bits (XW (m := m) A) := Sum.elim (f ∘ Sum.inl) a0 with ht
  have h1 : g ∘ Sum.inr = a0 ↔ g = t := by
    constructor
    · intro h
      funext x
      rcases x with x | x
      · exact congrFun g1 x
      · exact congrFun h x
    · intro h
      rw [h]
      rfl
  have h2 : exec L t = Sum.elim (f ∘ Sum.inl) a1' := by
    funext x
    rcases x with x | x
    · exact (push_off _ _ _ (fun y => Sum.inr_ne_inl)).trans rfl
    · obtain ⟨y, rfl⟩ := (en n m).surjective x
      show exec L t (wX A y) = a1' (en n m y)
      have e1 : a1' (en n m y) = Sum.elim (a1 ω) 0 y := by
        rw [ha1]
        simp only [Equiv.symm_apply_apply]
      have e0 : ∀ y, t (wX A y) = Sum.elim (St (BBExt.skVal ω) 0 0) 0 y := by
        intro y
        show a0 (en n m y) = _
        rw [ha0]
        simp only [Equiv.symm_apply_apply]
      rw [e1]
      rcases y with w | w
      · have := congrFun (push_comp hσi ops t) w
        refine this.trans ?_
        have : t ∘ σ = St (BBExt.skVal ω) 0 0 := funext fun w => e0 (.inl w)
        rw [this]
        rfl
      · refine (push_off _ _ _ (fun y h => ?_)).trans (e0 (.inr w))
        have := wX_inj A h
        simp at this
  have h3 : g = t ↔ f = exec L t := by
    rw [hg, ← foldr_act]
    exact foldr_eq_iff L hv f t
  rw [h1, h3, h2]
  constructor
  · intro h
    funext x
    exact congrFun h (.inr x)
  · intro h
    funext x
    rcases x with x | x
    · rfl
    · exact congrFun h x

lemma anc_G (v : Bits (Fin n ⊕ A.W) → ℂ) :
    (fun f : Bits (XW (m := m) A) => v (f ∘ Sum.inl) *
        (if f ∘ Sum.inr = fun a => Sum.elim (a1 ω) 0 ((en n m).symm a) then 1 else 0)) =
      G A ω (chi0 A v) := by
  classical
  funext f
  unfold G chi0 prj
  dsimp only
  have iff : (f ∘ Sum.inr = fun a => Sum.elim (a1 ω) 0 ((en n m).symm a)) ↔
      (f ∘ gB A = 0 ∧ f ∘ gK A = 0) ∧ rest A f = grest ω := by
    have get : (f ∘ Sum.inr = fun a => Sum.elim (a1 ω) 0 ((en n m).symm a)) ↔
        ∀ y : Anc n m, f (wX A y) = Sum.elim (a1 ω) 0 y := by
      constructor
      · intro h y
        have := congrFun h (en n m y)
        simpa only [Function.comp, Equiv.symm_apply_apply] using this
      · intro h
        funext x
        obtain ⟨y, rfl⟩ := (en n m).surjective x
        simp only [Function.comp, Equiv.symm_apply_apply]
        exact h y
    rw [get]
    constructor
    · intro h
      refine ⟨⟨funext fun i => h (aB i), funext fun i => h (aK i)⟩, funext fun r => ?_⟩
      rcases r with r | r
      · exact h (aInv r)
      · exact h (aWk r)
    · rintro ⟨⟨hb, hk⟩, hr⟩ y
      rcases y with w | i | i | w
      · exact congrFun hr (.inl w)
      · exact congrFun hb i
      · exact congrFun hk i
      · exact congrFun hr (.inr w)
  simp only [iff, ite_and]
  split_ifs <;> simp_all

lemma output_eq (hq : ∀ g ∈ A.g1M 0, g.WellFormed ∧ ¬ g.Queries .stage1) :
    (extH n m).output A .search ω =
      G A ω (runR A ω (A.g1M 0) (hB A (chi0 A (A.afterM0 .search ω)))) := by
  classical
  set v := A.afterM0 .search ω with hv
  have h0 : (extH n m).output A .search ω =
      Q713BCore.run ((extH n m).stepMat A) (extH n m).prog
        (fun f : Bits (XW (m := m) A) => v (f ∘ Sum.inl) *
          (if f ∘ Sum.inr = fun a => Sum.elim (St (BBExt.skVal ω) 0 0) 0 ((en n m).symm a)
            then 1 else 0)) := by
    unfold BBExt.output BBExt.progMat
    rw [Q713BCore.foldl_mul_mulVec, one_mulVec]
    refine congrArg (Q713BCore.run _ _) (funext fun f => ?_)
    refine congrArg (v (f ∘ Sum.inl) * ·) (if_congr ?_ rfl rfl)
    set a0 : Bits (Fin (kA n m)) :=
      fun a => Sum.elim (St (BBExt.skVal ω) 0 0) 0 ((en n m).symm a) with ha0
    have e0 : ∀ y : Anc n m, a0 (en n m y) = Sum.elim (St (BBExt.skVal ω) 0 0) 0 y := by
      intro y
      rw [ha0]
      simp only [Equiv.symm_apply_apply]
    have hsk : ∀ j, a0 ((extH n m).skW j) = BBExt.skVal ω j := fun j => e0 _
    have hz : ∀ x, (∀ j, (extH n m).skW j ≠ x) → a0 x = 0 := by
      intro x hx
      obtain ⟨y, rfl⟩ := (en n m).surjective x
      rw [e0]
      rcases y with w | w
      · rcases w with k | s | ⟨b, t, i, j⟩
        · rfl
        · exact absurd rfl (hx s)
        · cases b <;> rfl
      · rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hx : ∃ s, (extH n m).skW s = x
      · obtain ⟨s, rfl⟩ := hx
        exact (h1 s).trans (hsk s).symm
      · have hx' : ∀ s, (extH n m).skW s ≠ x := fun s h => hx ⟨s, h⟩
        exact (h2 x hx').trans (hz x hx').symm
    · intro h
      exact ⟨fun j => (congrFun h _).trans (hsk j), fun a ha => (congrFun h a).trans (hz a ha)⟩
  have hprog : (extH n m).prog = pre n m ++ hsteps n m ++ [.call 0 false none] := rfl
  rw [h0, hprog, Q713BCore.run_append, Q713BCore.run_append, run_pre, anc_G]
  have hh : Q713BCore.run ((extH n m).stepMat A) (hsteps n m) (G A ω (chi0 A v)) =
      G A ω (hB A (chi0 A v)) := by
    rw [← circ_had A ω (chi0 A v), circMat_mulVec]
    unfold hsteps Q713BCore.run
    rw [List.foldl_map, List.foldl_map]
    rfl
  rw [hh]
  show (extH n m).stepMat A (.call 0 false none) *ᵥ G A ω (hB A (chi0 A v)) = _
  have hc : (extH n m).stepMat A (.call 0 false none) =
      circMat noOrc ((A.g1M 0).flatMap (subg A)) := by
    show circMat _ ((extH n m).substCirc A 0) = _
    rw [substCirc_eq]
  rw [hc, circ_all A ω _ hq]
  rfl

lemma sum_G (χ : β (m := m) A → ℂ) :
    (open Classical in ∑ f : Bits (XW (m := m) A),
      if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr ((extH n m).out i))
      then Complex.normSq (G A ω χ f) else 0) = Suc A χ := by
  classical
  let mk : β (m := m) A → Bits (XW (m := m) A) := fun p =>
    Sum.elim p.1 (fun a => Sum.elim (a1 ω) (Sum.elim p.2.1 (Sum.elim p.2.2 0)) ((en n m).symm a))
  have e0 : ∀ p (y : Anc n m), mk p (wX A y) =
      Sum.elim (a1 ω) (Sum.elim p.2.1 (Sum.elim p.2.2 0)) y := by
    intro p y
    simp only [mk, Sum.elim_inr, Equiv.symm_apply_apply]
  have hprj : ∀ p, prj A (mk p) = p := by
    intro p
    exact Prod.ext rfl (Prod.ext (funext fun i => e0 p _) (funext fun i => e0 p _))
  have hrest : ∀ p, rest A (mk p) = grest ω := by
    intro p
    funext r
    rcases r with r | r
    · exact e0 p _
    · exact e0 p _
  have hmk : ∀ f, rest A f = grest ω → mk (prj A f) = f := by
    intro f hf
    funext x
    rcases x with x | x
    · rfl
    · obtain ⟨y, rfl⟩ := (en n m).surjective x
      show mk (prj A f) (wX A y) = f (wX A y)
      rw [e0]
      rcases y with w | i | i | w
      · exact (congrFun hf (.inl w)).symm
      · rfl
      · rfl
      · exact (congrFun hf (.inr w)).symm
  have hinj : Function.Injective mk := fun a b h => by
    rw [← hprj a, ← hprj b, h]
  unfold Suc
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => mk p) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => hinj h) (fun f _ hf => ?_) (fun p _ _ => ?_)
  · split_ifs at hf with h
    swap
    · exact absurd rfl hf
    have hr : rest A f = grest ω := by
      by_contra hr
      apply hf
      unfold G
      rw [if_neg hr, mul_zero, map_zero]
    have hne : (if xA A (prj (m := m) A f).1 = (prj (m := m) A f).2.2
        then Complex.normSq (χ (prj A f)) else 0) ≠ 0 := by
      have hx : xA A (prj (m := m) A f).1 = (prj (m := m) A f).2.2 := funext h
      rw [if_pos hx]
      unfold G at hf
      rwa [if_pos hr, mul_one] at hf
    exact ⟨prj A f, Finset.mem_univ _, hne, hmk f hr⟩
  · have hx : (xA A p.1 = p.2.2) ↔
        ∀ i, mk p (Sum.inl (Sum.inl i)) = mk p (Sum.inr ((extH n m).out i)) := by
      have : ∀ i, mk p (Sum.inr ((extH n m).out i)) = p.2.2 i := fun i => e0 p (aK i)
      simp only [this]
      exact funext_iff
    refine if_congr hx ?_ rfl
    unfold G
    rw [hrest, if_pos rfl, mul_one, hprj]

end out

/-! ### negligible functions -/

open PPADSIS.SubexpSIS Filter

lemma negl_add {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun l => f l + g l) := by
  refine ⟨fun l => add_nonneg (hf.1 l) (hg.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + 1) (by linarith)
  obtain ⟨b, hb⟩ := hg.2 (c + 1) (by linarith)
  refine ⟨max (max a b) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have e : (l : ℝ) ^ (-(c + 1)) = (l : ℝ) ^ (-c) * (l : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add hl0, Real.rpow_neg_one]
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 := hb l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl)
  have h5 : (l : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2'
  have h6 : 0 ≤ (l : ℝ) ^ (-c) := Real.rpow_nonneg hl0.le _
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  show f l + g l ≤ (l : ℝ) ^ (-c)
  rw [e] at h3 h4
  linarith

lemma negl_poly {q : ℕ → ℕ} {f : ℕ → ℝ} (hq : PolyBounded q) (hf : Negligible f) :
    Negligible (fun l => (q l : ℝ) * f l) := by
  obtain ⟨k, hk⟩ := hq
  refine ⟨fun l => mul_nonneg (by positivity) (hf.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + (k + 1 : ℕ)) (by positivity)
  refine ⟨max (max a (2 ^ k)) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 : 2 ^ k ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have h5 : q l ≤ l ^ (k + 1) := by
    calc q l ≤ (l + 2) ^ k := hk l
      _ ≤ (2 * l) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * l ^ k := mul_pow _ _ _
      _ ≤ l * l ^ k := Nat.mul_le_mul_right _ h4
      _ = l ^ (k + 1) := (pow_succ' _ _).symm
  have h6 : (q l : ℝ) ≤ (l : ℝ) ^ (k + 1) := by exact_mod_cast h5
  show (q l : ℝ) * f l ≤ (l : ℝ) ^ (-c)
  refine (mul_le_mul h6 h3 (hf.1 l) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast (l : ℝ) (k + 1), ← Real.rpow_add hl0]
  congr 1
  ring

lemma negl_sqrt {f : ℕ → ℝ} (hf : Negligible f) : Negligible (fun l => Real.sqrt (f l)) := by
  refine ⟨fun l => Real.sqrt_nonneg _, fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (2 * c) (by linarith)
  refine ⟨a, fun l hl => ?_⟩
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  refine (Real.sqrt_le_sqrt (ha l hl)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  congr 1
  ring

lemma negl_half : Negligible (fun l => ((2 : ℝ) ^ l)⁻¹) := by
  refine ⟨fun l => by positivity, fun c _ => ?_⟩
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c (Real.log 2) (Real.log_pos (by norm_num))
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have := h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [eventually_atTop] at this
  obtain ⟨a, ha⟩ := this
  refine ⟨max a 1, fun l hl => ?_⟩
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast le_trans (le_max_right _ _) hl
  have hl0 : (0 : ℝ) < l := by linarith
  have h2 := ha l (le_trans (le_max_left _ _) hl)
  simp only [Function.comp] at h2
  have e : Real.exp (-Real.log 2 * l) = ((2 : ℝ) ^ l)⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e] at h2
  show ((2 : ℝ) ^ l)⁻¹ ≤ (l : ℝ) ^ (-c)
  have h3 : 0 < (l : ℝ) ^ c := Real.rpow_pos_of_pos hl0 _
  rw [Real.rpow_neg hl0.le, ← one_div ((l : ℝ) ^ c), le_div_iff₀ h3, mul_comm]
  exact h2.le

/-! ### polynomial bounds -/

open PPADSIS.SubexpSIS in
lemma pb_const (k : ℕ) : PolyBounded (fun _ => k) := by
  refine ⟨k, fun l => ?_⟩
  calc k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    _ ≤ (l + 2) ^ k := Nat.pow_le_pow_left (by omega) _

open PPADSIS.SubexpSIS in
lemma pb_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun l => ?_⟩
  have h1 : (l + 2) ^ a ≤ (l + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (l + 2) ^ b ≤ (l + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  calc f l + g l ≤ (l + 2) ^ (a + b) + (l + 2) ^ (a + b) :=
        add_le_add ((ha l).trans h1) ((hb l).trans h2)
    _ = (l + 2) ^ (a + b) * 2 := by ring
    _ ≤ (l + 2) ^ (a + b) * (l + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (l + 2) ^ (a + b + 1) := (pow_succ _ _).symm

open PPADSIS.SubexpSIS in
lemma pb_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun l => by rw [pow_add]; exact Nat.mul_le_mul (ha l) (hb l)⟩

/-! ### assembling -/

lemma kap_off (n m : ℕ) (A : MSAdv n n m m) (ω : GSample n n m m) (inp : Fin (dd n) → A.W)
    (f : Bits (Fin n ⊕ A.W)) :
    off A ω inp f ↔
      cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
        (fun j => f (Sum.inr (inp j))) -
            (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
              blk (nh := n) (ns := n) 0 (fun j => f (Sum.inl j)) 0 -
            anchorV n n n ω.1 ω.2.2.1 ∉ anchorS n ω.1 := by
  unfold off
  refine and_congr_right fun hc => not_congr ?_
  set z := zq A inp f with hz
  have hz' : (fun j => f (Sum.inr (inp j))) = z := rfl
  have hx : (fun j => f (Sum.inl j)) = xA A f := rfl
  rw [hz', hx]
  set w := Ui ω.1 *ᵥ (z - anchorV n n n ω.1 ω.2.2.1) with hw
  have hs : Ui ω.1 *ᵥ (z - (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) 0 (xA A f) 0 - anchorV n n n ω.1 ω.2.2.1) =
      w - blk (nh := n) (ns := n) 0 (xA A f) 0 := by
    have h2 : (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) = Um ω.1 := rfl
    rw [sub_right_comm, Matrix.mulVec_sub, h2, Ui_mulVec_Um, hw]
  have h3 : ∀ k : Fin n, w (j3 k) = 0 := (cc_iff ω z).1 hc
  unfold anchorS
  rw [mem_colSpan_iff, hs]
  constructor
  · intro h i hi
    rcases blocks_cases n n n rfl i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [i1] at hi
      have := j.2
      omega
    · rw [Pi.sub_apply, blk_i2]
      have : w (i2 n n n rfl j) = xA A f j := congrFun h j
      rw [this, sub_self]
    · rw [Pi.sub_apply, blk_i3]
      have : w (i3 n n n rfl j) = 0 := h3 j
      rw [this]
      simp
  · intro h
    funext k
    have := h (j2 k) (by simp [j2, i2])
    rw [Pi.sub_apply, show j2 k = i2 n n n rfl k from rfl, blk_i2, sub_eq_zero] at this
    exact this

variable {n m : ℕ}

lemma gmat_congr (A : MSAdv n n m m) (orc orc' : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m))
    (L : List (AG (n := n) (m := m) A)) (h : ∀ g ∈ L, ∀ o, g.Queries o → orc o = orc' o) :
    A.gmat orc L = A.gmat orc' L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L g ih =>
    rw [gmat_concat, gmat_concat, ih (fun x hx => h x (List.mem_append_left _ hx))]
    congr 1
    cases g with
    | one => rfl
    | two => rfl
    | query o inp out =>
      show queryMat (orc o) _ _ = queryMat (orc' o) _ _
      rw [h (Gate.query o inp out) (List.mem_append_right _ (List.mem_singleton.2 rfl)) o rfl]

lemma afterM0_wb (A : MSAdv n n m m) (hA : A.Valid .search) (ω : GSample n n m m)
    (b : Bits (Fin m)) : A.afterM0 .search (wb ω b) = A.afterM0 .search ω := by
  have h : A.gmat (gOrc .search (wb ω b)) A.g0M = A.gmat (gOrc .search ω) A.g0M := by
    refine gmat_congr A _ _ _ (fun g hg o ho => ?_)
    rcases hA.c0M.2 g hg o ho with rfl | rfl <;> rfl
  have hi : A.init (wb ω b) = A.init ω := rfl
  unfold MSAdv.afterM0
  rw [h, hi]

lemma avg_wb (g : GSample n n m m → ℝ) :
    avg (fun ω => ((2 : ℝ) ^ m)⁻¹ * ∑ b, g (wb ω b)) = avg g := by
  unfold avg
  congr 1
  let e : GSample n n m m × Bits (Fin m) → GSample n n m m × Bits (Fin m) :=
    fun p => (wb p.1 p.2, p.1.2.2.2.2.2.1)
  have he : Function.Involutive e := fun p => rfl
  have h1 : (∑ ω, ∑ b, g (wb ω b)) = ∑ ω : GSample n n m m, ∑ _b : Bits (Fin m), g ω := by
    rw [← Fintype.sum_prod_type' (f := fun ω b => g (wb ω b)),
      ← Fintype.sum_prod_type' (f := fun (ω : GSample n n m m) (_ : Bits (Fin m)) => g ω)]
    exact Equiv.sum_comp he.toPerm (fun p => g p.1)
  rw [← Finset.mul_sum, h1]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, card_B, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

lemma avg_le_avg {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

lemma avg_cs {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) :
    avg (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) ≤ Real.sqrt (avg f * avg g) := by
  unfold avg
  set c : ℝ := (Fintype.card Ω : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  refine (mul_le_mul_of_nonneg_left h hc0).trans_eq ?_
  rw [show (c * ∑ i, f i) * (c * ∑ i, g i) = c ^ 2 * ((∑ i, f i) * ∑ i, g i) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0,
    Real.sqrt_mul (Finset.sum_nonneg fun i _ => hf i)]

set_option maxHeartbeats 2000000 in
lemma plusOverlap_eq (A : MSAdv n n m m) (hA : A.Valid .search) :
    A.plusOverlap = (avg fun ω : GSample n n m m =>
      normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, phi A ω (A.g1M 0) (A.afterM0 .search ω) b f)) /
        A.notAbortProb .search := by
  have e : ∀ (ω : GSample n n m m) (b : Bits (Fin m)),
      A.beforeSplit .search (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2) =
        phi A ω (A.g1M 0) (A.afterM0 .search ω) b := by
    intro ω b
    show A.gmat (gOrc .search (wb ω b)) (A.g1M 0) *ᵥ A.afterM0 .search (wb ω b) = _
    rw [afterM0_wb A hA]
    rfl
  unfold MSAdv.plusOverlap
  simp only [e]

set_option maxHeartbeats 2000000 in
open Classical in
/-- The success probability of the extractor, up to the off-coset query weight `ν`. -/
lemma main_bound (A : MSAdv n n m m) (hA : A.Valid .search) (p : ℕ)
    (hp : (1 : ℝ) ≤ (p : ℝ) * A.notAbortProb .search) (ν : ℝ)
    (hleaf : ∀ (i : ℕ) (inp : Fin (n + n + n) → A.W) (out : Fin (m + 1) → A.W),
      (A.g1M 0)[i]? = some (Gate.query GOrc.stage0 inp out) →
      (avg fun ω : GSample n n m m =>
        ∑ f : Bits (Fin n ⊕ A.W),
          if cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
              (fun j => f (Sum.inr (inp j))) -
                  (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
                    blk (nh := n) (ns := n) 0 (fun j => f (Sum.inl j)) 0 -
                  anchorV n n n ω.1 ω.2.2.1 ∉ anchorS n ω.1
          then Complex.normSq
            ((A.gmat (gOrc .search ω) ((A.g1M 0).take i) *ᵥ A.afterM0 .search ω) f)
          else 0) ≤ ν) (hν : 0 ≤ ν) :
    1 - A.plusOverlap - 4 * ((A.g1M 0).length : ℝ) * Real.sqrt ((p : ℝ) * ν) ≤
      (extH n m).stdSucc A .search := by
  obtain ⟨L, hLdef⟩ : ∃ L : List (AG (n := n) (m := m) A), L = A.g1M 0 := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1 := by
    intro g hg
    rw [hLdef] at hg
    exact ⟨((hA.c1M 0).1 g hg).1, fun h => (hA.c1M 0).2 g hg _ h rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = A.notAbortProb .search := ⟨_, rfl⟩
  rw [← hN] at hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hN0 : 0 < N := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hp0 h
    linarith
  let v : GSample n n m m → Bits (Fin n ⊕ A.W) → ℂ := fun ω => A.afterM0 .search ω
  let Z : GSample n n m m → ℝ := fun ω =>
    normSq (fun f => ((2 : ℂ) ^ m)⁻¹ * ∑ b, phi A ω L (v ω) b f)
  have hZ : A.plusOverlap = avg Z / N := by
    rw [plusOverlap_eq A hA, hN, ← hLdef]
  have hv : N = avg (fun ω => normSq (v ω)) := by
    rw [hN]
    rfl
  have hnum : ∀ ω, normSq (v ω) - Z ω -
      4 * ∑ i ∈ Finset.range L.length, nv (v ω) * Real.sqrt (Wt A ω (v ω) L i) ≤
      ∑ f : Bits ((extH n m).XW A),
        if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr ((extH n m).out i))
        then Complex.normSq ((extH n m).output A .search ω f) else 0 := by
    intro ω
    refine (sample_bound A ω (v ω) L hL).trans_eq ?_
    rw [← sum_G A ω, output_eq A ω (hLdef ▸ hL), ← hLdef]
  have hW : ∀ i, avg (fun ω => Wt A ω (v ω) L i) ≤ ν := by
    intro i
    by_cases hi : ∃ inp out, L[i]? = some (Gate.query GOrc.stage0 inp out)
    · obtain ⟨inp, out, hi⟩ := hi
      let g : GSample n n m m → ℝ := fun ω =>
        normSq (res (off A ω inp) (A.gmat (gOrc .search ω) (L.take i) *ᵥ A.afterM0 .search ω))
      have e : (fun ω => Wt A ω (v ω) L i) =
          fun ω => ((2 : ℝ) ^ m)⁻¹ * ∑ b, g (wb ω b) := by
        funext ω
        unfold Wt
        rw [hi]
        refine congrArg (((2 : ℝ) ^ m)⁻¹ * ·) (Finset.sum_congr rfl fun b _ => ?_)
        show normSq (res (off A ω inp) (phi A ω (L.take i) (v ω) b)) =
          normSq (res (off A (wb ω b) inp)
            (A.gmat (gOrc .search (wb ω b)) (L.take i) *ᵥ A.afterM0 .search (wb ω b)))
        rw [afterM0_wb A hA]
        have : off A (wb ω b) inp = off A ω inp := rfl
        unfold phi
        congr 1
      rw [e, avg_wb]
      refine le_trans (le_of_eq ?_) (hleaf i inp out (hLdef ▸ hi))
      refine congrArg avg (funext fun ω => ?_)
      show normSq (res (off A ω inp) (A.gmat (gOrc .search ω) (L.take i) *ᵥ A.afterM0 .search ω)) = _
      rw [Q713BCore.normSq_res, hLdef]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact if_congr (kap_off n m A ω inp f) rfl rfl
    · have : ∀ ω, Wt A ω (v ω) L i = 0 := by
        intro ω
        unfold Wt
        split
        · rename_i inp out heq
          exact absurd ⟨inp, out, heq⟩ hi
        · rfl
      simp only [this]
      simpa [avg] using hν
  have hcs : ∀ i, avg (fun ω => nv (v ω) * Real.sqrt (Wt A ω (v ω) L i)) ≤ Real.sqrt (N * ν) := by
    intro i
    have e : (fun ω => nv (v ω) * Real.sqrt (Wt A ω (v ω) L i)) =
        fun ω => Real.sqrt (normSq (v ω)) * Real.sqrt (Wt A ω (v ω) L i) := by
      funext ω
      rw [Q713BCore.nv_eq_sqrt]
    rw [e]
    refine (avg_cs (fun ω => normSq (v ω)) (fun ω => Wt A ω (v ω) L i)
      (fun ω => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (fun ω => Wt_nonneg A ω _ L i)).trans (Real.sqrt_le_sqrt ?_)
    rw [← hv]
    exact mul_le_mul_of_nonneg_left (hW i) hN0.le
  have havg : N - avg Z - 4 * ((L.length : ℝ) * Real.sqrt (N * ν)) ≤
      avg (fun ω => ∑ f : Bits ((extH n m).XW A),
        if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr ((extH n m).out i))
        then Complex.normSq ((extH n m).output A .search ω f) else 0) := by
    refine le_trans ?_ (avg_le_avg _ _ hnum)
    have lin : avg (fun ω => normSq (v ω) - Z ω -
          4 * ∑ i ∈ Finset.range L.length, nv (v ω) * Real.sqrt (Wt A ω (v ω) L i)) =
        N - avg Z - 4 * ∑ i ∈ Finset.range L.length,
          avg (fun ω => nv (v ω) * Real.sqrt (Wt A ω (v ω) L i)) := by
      rw [hv]
      unfold avg
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm]
      ring
    rw [lin]
    have : (∑ i ∈ Finset.range L.length,
        avg (fun ω => nv (v ω) * Real.sqrt (Wt A ω (v ω) L i))) ≤
        (L.length : ℝ) * Real.sqrt (N * ν) := by
      refine (Finset.sum_le_sum fun i _ => hcs i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hsq : Real.sqrt (N * ν) / N ≤ Real.sqrt ((p : ℝ) * ν) := by
    rw [div_le_iff₀ hN0]
    have h1 : N * ν ≤ (p : ℝ) * ν * N ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp (mul_nonneg hN0.le hν)
      nlinarith
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hp0 hν), Real.sqrt_sq hN0.le]
  rw [hN] at havg hsq hN0
  have hfin : (extH n m).stdSucc A .search =
      avg (fun ω => ∑ f : Bits ((extH n m).XW A),
        if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr ((extH n m).out i))
        then Complex.normSq ((extH n m).output A .search ω f) else 0) / N := by
    rw [hN]
    rfl
  rw [hfin, hZ]
  rw [← hN] at havg hsq hN0
  refine le_trans ?_ (div_le_div_of_nonneg_right havg hN0.le)
  have e : (N - avg Z - 4 * ((L.length : ℝ) * Real.sqrt (N * ν))) / N =
      1 - avg Z / N - 4 * (L.length : ℝ) * (Real.sqrt (N * ν) / N) := by
    have : N / N = 1 := div_self hN0.ne'
    rw [sub_div, sub_div, this]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 * (L.length : ℝ) by positivity)
  linarith

end QubitTracking.Dev.Q713H

namespace QubitTracking

open Dev.Q713H PPADSIS.SubexpSIS in
theorem chk_lemma_7_1 (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l) :
    ∃ E : (l : ℕ) → BBExt (n l) (n l) (m l) (m l) (n l), BBEfficient E ∧
      ∀ A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l), MSEfficient A .search →
        (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
          ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) →
        ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
          ∀ l, 1 - 2 * Real.sqrt 2 * Real.sqrt ((A l).lossGivenNotAbort .search) - ν l ≤
            (E l).stdSucc (A l) .search := by
  refine ⟨fun l => extH (n l) (m l), ?_, ?_⟩
  · have hd : PolyBounded (fun l => dd (n l)) := pb_add (pb_add hn hn) hn
    have hdd := pb_mul hd hd
    have hddd := pb_mul hd hdd
    have hb : PolyBounded (fun l => bnd (n l) (m l)) :=
      pb_add (pb_add (pb_add (pb_add (pb_add (pb_add hd hd) hdd) hn) (pb_add hn (pb_const 1)))
        (pb_add (pb_add hm (pb_add hm (pb_const 1))) (pb_const 1))) (pb_const 1)
    have hbig := pb_add (pb_add (pb_add (pb_mul (pb_add (pb_add hd
        (pb_mul hdd (pb_mul (pb_const 2) hddd))) (pb_add (pb_add hdd hd) hd)) (pb_const 5)) hm)
        (pb_const 1))
      (pb_mul (pb_const 4) (pb_add (pb_mul (pb_const 4) hm)
        (pb_mul (pb_const 15) (pb_mul (pb_add (pb_mul (pb_const 2) hb)
          (pb_add (pb_add hn hm) (pb_const 2))) (pb_const 5)))))
    exact ⟨_, hbig, fun l => ⟨extH_valid (n l) (m l), extH_cost (n l) (m l)⟩⟩
  · intro A hA hnab
    have hA' := hA
    obtain ⟨q, hq, hAq⟩ := hA'
    obtain ⟨p, hp, hpl⟩ := hnab
    obtain ⟨ν1, hν1, h1⟩ := lemma_7_1_offcoset n m hn hm hnl A hA
    obtain ⟨ν2, hν2, h2⟩ := lemma_6_20_repaired n n m m hn hn hm hm (fun l => (hnl l).1)
      (fun l hl => le_trans hl (hnl l).2) A hA ⟨p, hp, hpl⟩
    refine ⟨fun l => ((2 : ℝ) ^ l)⁻¹ + ν2 l +
      ((4 * q l : ℕ) : ℝ) * Real.sqrt ((p l : ℝ) * ν1 l), ?_, fun l => ?_⟩
    · exact negl_add (negl_add negl_half hν2)
        (negl_poly (pb_mul (pb_const 4) hq) (negl_sqrt (negl_poly hp hν1)))
    · have hV := (hAq l).1
      have h3 := main_bound (A l) hV (p l) (hpl l) (ν1 l) (fun i inp out h => h1 l i inp out h)
        (hν1.1 l)
      have h4 := h2 l
      have hm' : 1 / (2 : ℝ) ^ (m l) ≤ ((2 : ℝ) ^ l)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hnl l).2)
      have hlen : ((A l).g1M 0).length ≤ q l := by
        refine le_trans ?_ (hAq l).2
        unfold MSAdv.size
        omega
      have h5 : 4 * (((A l).g1M 0).length : ℝ) * Real.sqrt ((p l : ℝ) * ν1 l) ≤
          ((4 * q l : ℕ) : ℝ) * Real.sqrt ((p l : ℝ) * ν1 l) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) (by norm_num)
      linarith

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_7_1 := @QubitTracking.chk_lemma_7_1
