-- Prove2me | solution 1 for QubitTracking.corollary_7_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:48:19.129244+00:00
-- url     : https://prove2.me/submissions/9c674d47-6e05-4049-8bf6-9cc838249a40

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Theorems.hex_97.hex_01.Thm_QubitTracking_lemma_7_1

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

/-- Restriction of a vector to the basis states satisfying `S`. -/
def res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) : β → ℂ := fun f => if S f then ψ f else 0

lemma normSq_res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) :
    normSq (res S ψ) = ∑ f, if S f then Complex.normSq (ψ f) else 0 := by
  unfold normSq res
  refine Finset.sum_congr rfl (fun f _ => ?_)
  split_ifs <;> simp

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

lemma Loc.commute {T₁ T₂ : ι → Prop} {A B : Matrix (Bits ι) (Bits ι) ℂ}
    (hA : Loc T₁ A) (hB : Loc T₂ B) (hd : ∀ i, T₁ i → ¬ T₂ i) : A * B = B * A := by
  classical
  ext f h
  rw [mul_apply, mul_apply]
  by_cases hfh : ∀ i, ¬ T₁ i → ¬ T₂ i → f i = h i
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hB.supp _ _ (left_ne_zero_of_mul hne) i h2, hA.supp _ _ (right_ne_zero_of_mul hne) i h1]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hA.supp _ _ (left_ne_zero_of_mul hne) i h1, hB.supp _ _ (right_ne_zero_of_mul hne) i h2]
  · set g₁ : Bits ι := fun i => if T₁ i then h i else f i with hg₁
    set g₂ : Bits ι := fun i => if T₂ i then h i else f i with hg₂
    rw [Finset.sum_eq_single g₁, Finset.sum_eq_single g₂]
    · have e1 : A f g₁ = A g₂ h := by
        refine hA.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · simp [hg₁, hi]
        · by_cases h2 : T₂ i
          · simp [hg₂, h2]
          · simp [hg₂, h2, hfh i hi h2]
        · simp [hg₂, hd i hi]
        · simp [hg₁, hi]
      have e2 : B g₁ h = B f g₂ := by
        refine hB.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · by_cases h1 : T₁ i
          · simp [hg₁, h1]
          · simp [hg₁, h1, hfh i h1 hi]
        · simp [hg₂, hi]
        · have : ¬ T₁ i := fun h1 => hd i h1 hi
          simp [hg₁, this]
        · simp [hg₂, hi]
      rw [e1, e2, mul_comm]
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h2 : T₂ i
      · have h1 : ¬ T₁ i := fun h1 => hd i h1 h2
        simp only [hg₂, if_pos h2]
        exact hA.supp _ _ (right_ne_zero_of_mul hne) i h1
      · simp only [hg₂, if_neg h2]
        exact (hB.supp _ _ (left_ne_zero_of_mul hne) i h2).symm
    · simp
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h1 : T₁ i
      · simp only [hg₁, if_pos h1]
        exact hB.supp _ _ (right_ne_zero_of_mul hne) i (hd i h1)
      · simp only [hg₁, if_neg h1]
        exact (hA.supp _ _ (left_ne_zero_of_mul hne) i h1).symm
    · simp

lemma Loc.res_comm {T : ι → Prop} {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : Loc T M)
    (S : Bits ι → Prop) [DecidablePred S]
    (hS : ∀ f g : Bits ι, (∀ i, ¬ T i → f i = g i) → (S f ↔ S g)) (ψ : Bits ι → ℂ) :
    res S (M *ᵥ ψ) = M *ᵥ res S ψ := by
  funext f
  simp only [res, mulVec, dotProduct]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases h0 : M f g = 0
    · simp [h0]
    · rw [if_pos ((hS f g (hM.supp f g h0)).1 h)]
  · symm
    refine Finset.sum_eq_zero (fun g _ => ?_)
    by_cases h0 : M f g = 0
    · simp [h0]
    · rw [if_neg (fun hg => h ((hS f g (hM.supp f g h0)).2 hg)), mul_zero]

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

end Gates

end QubitTracking.Dev.Q713BCore
end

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

lemma U2_inv_apply (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) (w : Bits (Fin d)) (j : Fin d) :
    (Ui (U2 U π) *ᵥ w) j = ((Um U)ᵀ *ᵥ w) (π j) := by
  simp [Ui_U2, Mi, Matrix.mulVec, dotProduct, mul_comm]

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

/-- The tensor lemma: `lift ρ M` acts on the `ρ`-part of a product vector. -/
lemma lift_tensor {ρ : α → β} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (χ : Bits α → ℂ) (G : Bits β → ℂ)
    (hG : ∀ f g : Bits β, (∀ i, (∀ j, ρ j ≠ i) → f i = g i) → G f = G g) :
    lift ρ M *ᵥ (fun f => χ (f ∘ ρ) * G f) = fun f => (M *ᵥ χ) (f ∘ ρ) * G f := by
  funext f
  rw [lift_mulVec hρ]
  simp only [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ext'_comp hρ, hG (ext' ρ y f) f (fun i hi => ext'_off ρ y f i hi)]
  ring

lemma lift_one {ρ : α → β} (hρ : Function.Injective ρ) : lift ρ (1 : Matrix (Bits α) (Bits α) ℂ) = 1 := by
  classical
  ext f g
  unfold lift
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      rw [← ext'_eq_of hρ g f (fun i hi => (hc i hi).symm), he,
        ext'_eq_of hρ g g (fun _ _ => rfl)]
    · rfl

lemma lift_add (ρ : α → β) (M N : Matrix (Bits α) (Bits α) ℂ) :
    lift ρ (M + N) = lift ρ M + lift ρ N := by
  ext f g
  simp only [lift, Matrix.add_apply]
  split_ifs <;> simp

lemma lift_conjTranspose (ρ : α → β) (M : Matrix (Bits α) (Bits α) ℂ) :
    (lift ρ M)ᴴ = lift ρ Mᴴ := by
  classical
  ext f g
  simp only [conjTranspose_apply, lift]
  by_cases h : ∀ i, (∀ j, ρ j ≠ i) → f i = g i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

lemma lift_mul {ρ : α → β} (hρ : Function.Injective ρ) (M N : Matrix (Bits α) (Bits α) ℂ) :
    lift ρ (M * N) = lift ρ M * lift ρ N := by
  classical
  ext f h
  have e : (lift ρ M * lift ρ N) f h = (lift ρ M *ᵥ (fun g => lift ρ N g h)) f := rfl
  rw [e, lift_mulVec hρ]
  by_cases hfh : ∀ i, (∀ j, ρ j ≠ i) → f i = h i
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = N y (h ∘ ρ) := by
      intro y
      unfold lift
      rw [if_pos (fun i hi => (ext'_off ρ y f i hi).trans (hfh i hi)), ext'_comp hρ]
    simp_rw [e1]
    unfold lift
    rw [if_pos hfh, mul_apply]
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = 0 := by
      intro y
      unfold lift
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (ext'_off ρ y f i hi).symm.trans (hc i hi))
    simp_rw [e1, mul_zero, Finset.sum_const_zero]
    unfold lift
    rw [if_neg hfh]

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

lemma circMat_map {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (gs : List (Gate α κ inLen outLen)) :
    circMat orc (gs.map (Gate.map ρ)) = lift ρ (circMat orc gs) := by
  induction gs with
  | nil => rw [List.map_nil, circMat_nil, circMat_nil, lift_one hρ]
  | cons g gs ih =>
    rw [List.map_cons, circMat_cons, circMat_cons, ih, gate_map_mat hρ, lift_mul hρ]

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

noncomputable def uHn (n : ℕ) : Matrix.unitaryGroup (Bits (Fin n)) ℂ :=
  ⟨hadamard (Fin n), by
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
/-! The Hadamard-dual adversary: an adversary of the dual game gives one of the search game with
the same abort and winning probabilities. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

open QubitTracking.Dev.F45

/-! ### swapping the membership oracles -/

def swapO : GOrc → GOrc
  | .memT => .memS
  | .memS => .memT
  | .stage0 => .stage0
  | .stage1 => .stage1

lemma swapO_swapO (o : GOrc) : swapO (swapO o) = o := by cases o <;> rfl

section swap

variable {ι ι' : Type} {d m0 m1 : ℕ}

def swapG : Gate ι GOrc (gInLen d) (gOutLen m0 m1) → Gate ι GOrc (gInLen d) (gOutLen m0 m1)
  | .one c U => .one c U
  | .two c₁ c₂ U => .two c₁ c₂ U
  | .query .memT i o => .query .memS i o
  | .query .memS i o => .query .memT i o
  | .query .stage0 i o => .query .stage0 i o
  | .query .stage1 i o => .query .stage1 i o

lemma swapG_map (e : ι → ι') (g : Gate ι GOrc (gInLen d) (gOutLen m0 m1)) :
    (swapG g).map e = swapG (g.map e) := by
  cases g with
  | one => rfl
  | two => rfl
  | query k i o => cases k <;> rfl

lemma swapG_wf (g : Gate ι GOrc (gInLen d) (gOutLen m0 m1)) : (swapG g).WellFormed ↔ g.WellFormed := by
  cases g with
  | one => rfl
  | two => rfl
  | query k i o => cases k <;> rfl

lemma swapG_touches (g : Gate ι GOrc (gInLen d) (gOutLen m0 m1)) (w : ι) :
    (swapG g).Touches w ↔ g.Touches w := by
  cases g with
  | one => rfl
  | two => rfl
  | query k i o => cases k <;> rfl

lemma swapG_queries (g : Gate ι GOrc (gInLen d) (gOutLen m0 m1)) (o : GOrc) :
    (swapG g).Queries o → g.Queries (swapO o) := by
  cases g with
  | one => exact id
  | two => exact id
  | query k i out =>
    cases k <;> intro h <;>
      · simp only [swapG, Gate.Queries] at h ⊢
        subst h; rfl

lemma circOn_swap {W : Type} {d m0 m1 : ℕ} (S : Finset W) (gs : GCirc W d m0 m1)
    (h : MSAdv.CircOn S gs) : MSAdv.CircOn S (gs.map swapG) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact ⟨(swapG_wf _).2 (h g' hg').1, fun w hw => (h g' hg').2 w ((swapG_touches _ _).1 hw)⟩

lemma circQueries_swap {W : Type} {d m0 m1 : ℕ} (ok ok' : GOrc → Prop) (gs : GCirc W d m0 m1)
    (h : MSAdv.CircQueries ok gs) (hok : ∀ o, ok (swapO o) → ok' o) :
    MSAdv.CircQueries ok' (gs.map swapG) := by
  intro g hg o ho
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact hok o (h g' hg' _ (swapG_queries _ _ ho))

end swap

/-! ### the dual sample -/

section dual

variable (n m : ℕ)

def pin : Fin (n + n + n) ≃ Fin (n + n + n) := piF n n n rfl

def dualS (ω : GSample n n m m) : GSample n n m m :=
  (U2 ω.1 (pin n), ω.2.2.1, ω.2.1, ω.2.2.2)

lemma dualS_bijective : Function.Bijective (dualS n m) := by
  refine Finite.injective_iff_bijective.1 ?_
  rintro ⟨U1, a1, b1, c1⟩ ⟨U2', a2, b2, c2⟩ h
  simp only [dualS, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := U2_injective (pin n) h1
  subst this; subst h2; subst h3; subst h4; rfl

lemma avg_dualS (F : GSample n n m m → ℝ) : avg (fun ω => F (dualS n m ω)) = avg F := by
  unfold avg
  congr 1
  exact (dualS_bijective n m).sum_comp F

variable {n m}

lemma anchorT_dual (U : GL (Fin (n + n + n)) (ZMod 2)) :
    anchorT n n (U2 U (pin n)) = perp (anchorS n U) := by
  ext z
  unfold anchorT anchorS
  rw [mem_perp_colSpan_iff, mem_colSpan_iff]
  simp only [U2_inv_apply]
  have key : ∀ i : Fin (n + n + n), (n + n ≤ (i : ℕ) ↔ ((pin n i : Fin (n + n + n)) : ℕ) < n) := by
    intro i
    have := i.isLt
    simp only [pin, piF, Equiv.coe_fn_mk]
    split_ifs <;> omega
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := (pin n).surjective j
    exact h i ((key i).2 hj)
  · intro h i hi
    exact h _ ((key i).1 hi)

lemma coset_dual0 (ω : GSample n n m m) (z : Bits (Fin (n + n + n))) :
    cosetMem (dualS n m ω).1 (dualS n m ω).2.1 (dualS n m ω).2.2.1 0 z ↔
      cosetMem ω.1 ω.2.1 ω.2.2.1 1 z := by
  unfold cosetMem dualS
  rw [if_pos rfl, if_neg (one_ne_zero)]
  rw [show anchorV n n n (U2 ω.1 (pin n)) ω.2.1 = anchorU n n n ω.1 ω.2.1 from T3 n n n rfl ω.1 ω.2.1,
    anchorT_dual]

lemma coset_dual1 (ω : GSample n n m m) (z : Bits (Fin (n + n + n))) :
    cosetMem (dualS n m ω).1 (dualS n m ω).2.1 (dualS n m ω).2.2.1 1 z ↔
      cosetMem ω.1 ω.2.1 ω.2.2.1 0 z := by
  unfold cosetMem dualS
  rw [if_pos rfl, if_neg (one_ne_zero)]
  rw [show anchorU n n n (U2 ω.1 (pin n)) ω.2.2.1 = anchorV n n n ω.1 ω.2.2.1 from
      T4 n n n rfl ω.1 ω.2.2.1,
    show perp (anchorS n (U2 ω.1 (pin n))) = anchorT n n ω.1 from T2 n n n rfl ω.1]

open Classical in
lemma orc_memS (ω : GSample n n m m) :
    gOrc .search (dualS n m ω) .memS = gOrc .dual ω .memT := by
  funext (z : Bits (Fin (n + n + n))) i
  show (if z - anchorU n n n (U2 ω.1 (pin n)) ω.2.2.1 ∈ perp (anchorS n (U2 ω.1 (pin n)))
      then (1 : ZMod 2) else 0) = if z - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1 then 1 else 0
  rw [show anchorU n n n (U2 ω.1 (pin n)) ω.2.2.1 = anchorV n n n ω.1 ω.2.2.1 from
      T4 n n n rfl ω.1 ω.2.2.1,
    show perp (anchorS n (U2 ω.1 (pin n))) = anchorT n n ω.1 from T2 n n n rfl ω.1]

open Classical in
lemma orc_memT (ω : GSample n n m m) :
    gOrc .search (dualS n m ω) .memT = gOrc .dual ω .memS := by
  funext (z : Bits (Fin (n + n + n))) i
  show (if z - anchorV n n n (U2 ω.1 (pin n)) ω.2.1 ∈ anchorT n n (U2 ω.1 (pin n))
      then (1 : ZMod 2) else 0) =
    if z - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1) then 1 else 0
  rw [show anchorV n n n (U2 ω.1 (pin n)) ω.2.1 = anchorU n n n ω.1 ω.2.1 from
      T3 n n n rfl ω.1 ω.2.1, anchorT_dual]

open Classical in
lemma orc_stage0 (ω : GSample n n m m) :
    gOrc .search (dualS n m ω) .stage0 = gOrc .dual ω .stage0 := by
  funext z
  show encOpt (if cosetMem (dualS n m ω).1 (dualS n m ω).2.1 (dualS n m ω).2.2.1 0 z
      then some ω.2.2.2.2.2.1 else none) =
    encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 1 z then some ω.2.2.2.2.2.1 else none)
  exact congrArg encOpt (if_congr (coset_dual0 ω z) rfl rfl)

open Classical in
lemma orc_stage1 (ω : GSample n n m m) :
    gOrc .search (dualS n m ω) .stage1 = gOrc .dual ω .stage1 := by
  funext z
  show encOpt (if cosetMem (dualS n m ω).1 (dualS n m ω).2.1 (dualS n m ω).2.2.1 1 z
      then some ω.2.2.2.2.2.2 else none) =
    encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 0 z then some ω.2.2.2.2.2.2 else none)
  exact congrArg encOpt (if_congr (coset_dual1 ω z) rfl rfl)

lemma swapG_mat_gen {ι : Type} [Fintype ι] [DecidableEq ι] {d m0 m1 : ℕ}
    (orc orc' : OracleAssign GOrc (gInLen d) (gOutLen m0 m1))
    (h1 : orc' .memS = orc .memT) (h2 : orc' .memT = orc .memS)
    (h3 : orc' .stage0 = orc .stage0) (h4 : orc' .stage1 = orc .stage1)
    (g : Gate ι GOrc (gInLen d) (gOutLen m0 m1)) :
    (swapG g).mat orc' = g.mat orc := by
  cases g with
  | one => rfl
  | two => rfl
  | query k i o =>
    cases k
    · exact congrArg (fun h => queryMat h i o) h1
    · exact congrArg (fun h => queryMat h i o) h2
    · exact congrArg (fun h => queryMat h i o) h3
    · exact congrArg (fun h => queryMat h i o) h4

lemma swapG_mat {ι : Type} [Fintype ι] [DecidableEq ι] (ω : GSample n n m m)
    (g : Gate ι GOrc (gInLen (n + n + n)) (gOutLen m m)) :
    (swapG g).mat (gOrc .search (dualS n m ω)) = g.mat (gOrc .dual ω) :=
  swapG_mat_gen _ _ (orc_memS ω) (orc_memT ω) (orc_stage0 ω) (orc_stage1 ω) g

lemma swap_circ_gen {ι : Type} [Fintype ι] [DecidableEq ι] {d m0 m1 : ℕ}
    (orc orc' : OracleAssign GOrc (gInLen d) (gOutLen m0 m1))
    (h : ∀ g : Gate ι GOrc (gInLen d) (gOutLen m0 m1), (swapG g).mat orc' = g.mat orc)
    (gs : List (Gate ι GOrc (gInLen d) (gOutLen m0 m1))) :
    circMat orc' (gs.map swapG) = circMat orc gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons, circMat_cons, circMat_cons, ih, h]

lemma swap_circ {ι : Type} [Fintype ι] [DecidableEq ι] (ω : GSample n n m m)
    (gs : List (Gate ι GOrc (gInLen (n + n + n)) (gOutLen m m))) :
    circMat (gOrc .search (dualS n m ω)) (gs.map swapG) = circMat (gOrc .dual ω) gs :=
  swap_circ_gen _ _ (swapG_mat ω) gs

/-! ### the dual adversary -/

noncomputable def hl (A : MSAdv n n m m) : GCirc A.W (n + n + n) m m :=
  (List.finRange (n + n + n)).map fun j => Gate.one (A.vin j) uH

noncomputable def dualA (A : MSAdv n n m m) : MSAdv n n m m :=
  { A with
    g0M := hl A ++ A.g0M.map swapG
    g1M := fun θ => (A.g1M (θ + 1)).map swapG
    g0L := A.g0L.map swapG
    g0R := A.g0R.map swapG
    g2M := fun θ => (A.g2M (θ + 1)).map swapG
    g1L := A.g1L.map swapG
    g1R := A.g1R.map swapG }

lemma dualA_size (A : MSAdv n n m m) : (dualA A).size = A.size + (n + n + n) := by
  have h2 : ∀ a b : ℕ, max a b = max b a := fun a b => max_comm a b
  unfold MSAdv.size dualA hl
  simp only [List.length_append, List.length_map, List.length_finRange, zero_add,
    show (1 : ZMod 2) + 1 = 0 by decide]
  rw [h2 (A.g1M 1).length, h2 (A.g2M 1).length]
  omega

lemma dualA_valid (A : MSAdv n n m m) (h : A.Valid .dual) : (dualA A).Valid .search where
  vin_inj := h.vin_inj
  abort_out := h.abort_out
  split0 := h.split0
  split1 := h.split1
  split2 := h.split2
  ans0 := h.ans0
  ans1 := h.ans1
  c0M := by
    constructor
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
        exact ⟨trivial, fun w _ => Finset.mem_univ w⟩
      · exact circOn_swap _ _ h.c0M.1 g hg
    · intro g hg o ho
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
        exact ho.elim
      · refine circQueries_swap _ (fun o => o = .memT ∨ o = .memS) _ h.c0M.2 (fun o ho => ?_) g hg o ho
        cases o <;> simp [swapO] at ho ⊢
  c1M := fun θ => ⟨circOn_swap _ _ (h.c1M _).1, circQueries_swap _ _ _ (h.c1M _).2 (fun o ho => by
    cases o <;> simp [swapO] at ho ⊢)⟩
  c0L := ⟨circOn_swap _ _ h.c0L.1, circQueries_swap _ _ _ h.c0L.2 (fun o ho => by
    cases o <;> simp [swapO] at ho ⊢)⟩
  c0R := ⟨circOn_swap _ _ h.c0R.1, circQueries_swap _ _ _ h.c0R.2 (fun o ho => by
    cases o <;> simp [swapO] at ho ⊢)⟩
  c2M := fun θ => circOn_swap _ _ (h.c2M _)
  c1L := circOn_swap _ _ h.c1L
  c1R := circOn_swap _ _ h.c1R
  noTheta := fun _ => by
    have := h.noTheta (Or.inr rfl)
    have e1 : (0 : ZMod 2) + 1 = 1 := by decide
    have e2 : (1 : ZMod 2) + 1 = 0 := by decide
    constructor
    · show (A.g1M (0 + 1)).map swapG = (A.g1M (1 + 1)).map swapG
      rw [e1, e2, this.1]
    · show (A.g2M (0 + 1)).map swapG = (A.g2M (1 + 1)).map swapG
      rw [e1, e2, this.2]

/-- `H^{⊗n}` on the anchor. -/
noncomputable def Ha (A : MSAdv n n m m) : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ :=
  onWires (fun i : Fin n => (Sum.inl i : Fin n ⊕ A.W)) (hadamard (Fin n))

lemma Ha_iso (A : MSAdv n n m m) (ψ : Bits (Fin n ⊕ A.W) → ℂ) : normSq (Ha A *ᵥ ψ) = normSq ψ :=
  Q713BCore.onWires_iso _ Sum.inl_injective (uHn n) ψ

lemma map_touches {ι ι' κ : Type} {inLen outLen : κ → ℕ} (e : ι → ι') (g : Gate ι κ inLen outLen)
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

lemma Ha_comm_gmat (A : MSAdv n n m m) (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m))
    (gs : GCirc A.W (n + n + n) m m) (ψ : Bits (Fin n ⊕ A.W) → ℂ) :
    A.gmat orc gs *ᵥ (Ha A *ᵥ ψ) = Ha A *ᵥ (A.gmat orc gs *ᵥ ψ) := by
  have h : Commute (A.gmat orc gs) (Ha A) := by
    unfold MSAdv.gmat
    induction gs with
    | nil => exact Commute.one_left _
    | cons g gs ih =>
      rw [List.map_cons, circMat_cons]
      refine Commute.mul_left ih ?_
      refine Q713BCore.Loc.commute (Q713BCore.gate_loc orc _) (Q713BCore.onWires_loc _ _) ?_
      intro i hi
      obtain ⟨w, rfl⟩ := map_touches _ _ _ hi
      rintro ⟨j, hj⟩
      exact Sum.inl_ne_inr hj
  rw [mulVec_mulVec, mulVec_mulVec, h.eq]

lemma had_init (A : MSAdv n n m m) (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    onWires (Sum.inr ∘ A.vin) (hadamard (Fin (n + n + n))) *ᵥ (dualA A).init (dualS n m ω) =
      Ha A *ᵥ A.init ω := by
  classical
  funext f
  have hw : Function.Injective (Sum.inr ∘ A.vin : Fin (n + n + n) → Fin n ⊕ A.W) :=
    Sum.inr_injective.comp hv
  unfold Ha
  rw [onWires_eq_lift, onWires_eq_lift]
  refine (lift_mulVec hw _ _ f).trans (Eq.trans ?_ (lift_mulVec Sum.inl_injective _ _ f).symm)
  set Z : ℂ := if ∀ w, (∀ j, A.vin j ≠ w) → f (Sum.inr w) = 0 then 1 else 0 with hZ
  set a : Bits (Fin n) := f ∘ Sum.inl with ha
  set b : Bits (Fin (n + n + n)) := f ∘ (Sum.inr ∘ A.vin) with hb
  have e1 : ∀ y : Bits (Fin (n + n + n)),
      (dualA A).init (dualS n m ω) (ext' (Sum.inr ∘ A.vin) y f) =
        anchorVec n n n (U2 ω.1 (pin n)) ω.2.2.1 ω.2.1 (a, y) * Z := by
    intro y
    unfold MSAdv.init
    refine congrArg₂ (· * ·) (congrArg (anchorVec n n n (U2 ω.1 (pin n)) ω.2.2.1 ω.2.1)
      (Prod.ext ?_ ?_)) ?_
    · funext j
      exact ext'_off _ _ _ _ (fun i => Sum.inr_ne_inl)
    · funext j
      exact ext'_at hw y f j
    · rw [hZ]
      refine if_congr (forall_congr' fun w => imp_congr_right fun h => ?_) rfl rfl
      have : ext' (Sum.inr ∘ A.vin) y f (Sum.inr w) = f (Sum.inr w) :=
        ext'_off _ _ _ _ (fun j hj => h j (Sum.inr_injective hj))
      exact Eq.congr_left this
  have e2 : ∀ x : Bits (Fin n),
      A.init ω (ext' (Sum.inl : Fin n → Fin n ⊕ A.W) x f) =
        anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (x, b) * Z := by
    intro x
    unfold MSAdv.init
    refine congrArg₂ (· * ·) (congrArg (anchorVec n n n ω.1 ω.2.1 ω.2.2.1) (Prod.ext ?_ ?_)) ?_
    · funext j
      exact ext'_at Sum.inl_injective x f j
    · funext j
      exact ext'_off _ _ _ _ (fun i => Sum.inl_ne_inr)
    · rw [hZ]
      refine if_congr (forall_congr' fun w => imp_congr_right fun _ => ?_) rfl rfl
      have : ext' (Sum.inl : Fin n → Fin n ⊕ A.W) x f (Sum.inr w) = f (Sum.inr w) :=
        ext'_off _ _ _ _ (fun j => Sum.inl_ne_inr)
      exact Eq.congr_left this
  refine (Finset.sum_congr rfl fun y _ => (congrArg _ (e1 y)).trans (mul_assoc _ _ _).symm).trans
    (Eq.trans ?_ (Finset.sum_congr rfl fun x _ =>
      (congrArg _ (e2 x)).trans (mul_assoc _ _ _).symm).symm)
  refine (Finset.sum_mul _ _ _).symm.trans (Eq.trans ?_ (Finset.sum_mul _ _ _))
  refine congrArg (· * Z) ?_
  have t5 : ∀ x : Bits (Fin n), anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (x, b) =
      ∑ z : Bits (Fin n), hadamard (Fin n) x z *
        ∑ y : Bits (Fin (n + n + n)), hadamard (Fin (n + n + n)) b y *
          anchorVec n n n (U2 ω.1 (pin n)) ω.2.2.1 ω.2.1 (z, y) := by
    intro x
    refine ((T5 n n n rfl ω.1 ω.2.1 ω.2.2.1 x b).symm.trans (kron_apply _ _ _ _)).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc]
    rfl
  simp_rw [t5]
  set g : Bits (Fin n) → ℂ := fun z => ∑ y : Bits (Fin (n + n + n)),
    hadamard (Fin (n + n + n)) b y * anchorVec n n n (U2 ω.1 (pin n)) ω.2.2.1 ω.2.1 (z, y)
  show g a = (hadamard (Fin n) *ᵥ (hadamard (Fin n) *ᵥ g)) a
  rw [mulVec_mulVec, had_mul_had, one_mulVec]

variable (A : MSAdv n n m m)

lemma gmat_swap (ω : GSample n n m m) (gs : GCirc A.W (n + n + n) m m) :
    circMat (gOrc .search (dualS n m ω)) ((gs.map swapG).map (Gate.map (Sum.inr : A.W → Fin n ⊕ A.W))) =
      circMat (gOrc .dual ω) (gs.map (Gate.map (Sum.inr : A.W → Fin n ⊕ A.W))) := by
  have : (gs.map swapG).map (Gate.map (Sum.inr : A.W → Fin n ⊕ A.W)) =
      (gs.map (Gate.map Sum.inr)).map swapG := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun g _ => swapG_map _ g
  exact (congrArg (circMat _) this).trans (swap_circ ω _)

lemma gmat_swap' (ω : GSample n n m m) (gs : GCirc A.W (n + n + n) m m) (ψ : Bits (Fin n ⊕ A.W) → ℂ) :
    (dualA A).gmat (gOrc .search (dualS n m ω)) (gs.map swapG) *ᵥ ψ =
      A.gmat (gOrc .dual ω) gs *ᵥ ψ :=
  congrArg (fun M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ => M *ᵥ ψ) (gmat_swap A ω gs)

lemma g0M_dual (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    (dualA A).gmat (gOrc .search (dualS n m ω)) (dualA A).g0M *ᵥ (dualA A).init (dualS n m ω) =
      Ha A *ᵥ (A.gmat (gOrc .dual ω) A.g0M *ᵥ A.init ω) := by
  have e : circMat (gOrc .search (dualS n m ω))
      ((hl A ++ A.g0M.map swapG).map (Gate.map (Sum.inr : A.W → Fin n ⊕ A.W))) =
      A.gmat (gOrc .dual ω) A.g0M * onWires (Sum.inr ∘ A.vin) (hadamard (Fin (n + n + n))) := by
    rw [List.map_append, circMat_append, ← had_layer (gOrc .search (dualS n m ω)) (Sum.inr ∘ A.vin)
      (Sum.inr_injective.comp hv)]
    refine congrArg₂ (· * ·) (gmat_swap A ω A.g0M) (congrArg (circMat _) ?_)
    unfold hl
    rw [List.map_map]
    rfl
  refine (congrArg (fun M : Matrix (Bits (Fin n ⊕ A.W)) (Bits (Fin n ⊕ A.W)) ℂ =>
    M *ᵥ (dualA A).init (dualS n m ω)) e).trans ?_
  refine (mulVec_mulVec _ _ _).symm.trans ?_
  exact (congrArg (fun v => A.gmat (gOrc .dual ω) A.g0M *ᵥ v) (had_init A hv ω)).trans
    (Ha_comm_gmat A _ _ _)

lemma afterM0_dual (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    (dualA A).afterM0 .search (dualS n m ω) = Ha A *ᵥ A.afterM0 .dual ω := by
  classical
  have e : ∀ (B : MSAdv n n m m) (mode : GameMode) (ω : GSample n n m m),
      B.afterM0 mode ω = Q713BCore.res (fun f => f (Sum.inr B.abortW) = 0)
        (B.gmat (gOrc mode ω) B.g0M *ᵥ B.init ω) := by
    intro B mode ω
    funext f
    unfold MSAdv.afterM0 Q713BCore.res
    congr
  rw [e, e A, g0M_dual A hv]
  refine Q713BCore.Loc.res_comm (Q713BCore.onWires_loc _ _) (fun f => f (Sum.inr A.abortW) = 0) ?_ _
  intro f g h
  show f (Sum.inr A.abortW) = 0 ↔ g (Sum.inr A.abortW) = 0
  rw [h _ (fun ⟨j, hj⟩ => Sum.inl_ne_inr hj)]

lemma beforeSplit_dual (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    (dualA A).beforeSplit .search (dualS n m ω) = Ha A *ᵥ A.beforeSplit .dual ω := by
  unfold MSAdv.beforeSplit
  have e : (dualA A).g1M (GameMode.search.thetas (dualS n m ω).2.2.2.1 (dualS n m ω).2.2.2.2.1).1 =
      (A.g1M (GameMode.dual.thetas ω.2.2.2.1 ω.2.2.2.2.1).1).map swapG := by
    show (A.g1M (0 + 1)).map swapG = (A.g1M 1).map swapG
    rw [zero_add]
  refine (congrArg (fun gs => (dualA A).gmat (gOrc .search (dualS n m ω)) gs *ᵥ
    (dualA A).afterM0 .search (dualS n m ω)) e).trans ?_
  refine (gmat_swap' A ω _ _).trans ?_
  exact (congrArg (fun v => A.gmat (gOrc .dual ω) _ *ᵥ v) (afterM0_dual A hv ω)).trans
    (Ha_comm_gmat A _ _ _)

lemma finalSt_dual (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    (dualA A).finalSt .search (dualS n m ω) = Ha A *ᵥ A.finalSt .dual ω := by
  unfold MSAdv.finalSt
  have e : (dualA A).g2M (GameMode.search.thetas (dualS n m ω).2.2.2.1 (dualS n m ω).2.2.2.2.1).2 =
      (A.g2M (GameMode.dual.thetas ω.2.2.2.1 ω.2.2.2.2.1).2).map swapG := by
    show (A.g2M (1 + 1)).map swapG = (A.g2M 0).map swapG
    rw [show (1 : ZMod 2) + 1 = 0 by decide]
  have step : ∀ (gs gs' : GCirc A.W (n + n + n) m m) (v w), gs' = gs.map swapG → v = Ha A *ᵥ w →
      (dualA A).gmat (gOrc .search (dualS n m ω)) gs' *ᵥ v =
        Ha A *ᵥ (A.gmat (gOrc .dual ω) gs *ᵥ w) := by
    intro gs gs' v w h1 h2
    subst h1 h2
    exact (gmat_swap' A ω _ _).trans (Ha_comm_gmat A _ _ _)
  exact step _ _ _ _ rfl (step _ _ _ _ rfl (step _ _ _ _ e (step _ _ _ _ rfl
    (step _ _ _ _ rfl (beforeSplit_dual A hv ω)))))

lemma avg_dual_congr (F G : GSample n n m m → ℝ) (h : ∀ ω, F (dualS n m ω) = G ω) :
    avg F = avg G := by
  rw [← avg_dualS n m F]
  exact congrArg avg (funext h)

lemma normSq_afterM0_dual (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    normSq ((dualA A).afterM0 .search (dualS n m ω)) = normSq (A.afterM0 .dual ω) :=
  (congrArg (fun v : Bits (Fin n ⊕ A.W) → ℂ => normSq v) (afterM0_dual A hv ω)).trans (Ha_iso A _)

lemma notAbort_dual (hv : Function.Injective A.vin) :
    (dualA A).notAbortProb .search = A.notAbortProb .dual :=
  avg_dual_congr (n := n) (m := m)
    (fun ω => normSq (β := Bits (Fin n ⊕ A.W)) ((dualA A).afterM0 .search ω))
    (fun ω => normSq (A.afterM0 .dual ω)) (normSq_afterM0_dual A hv)

/-- The winning event. -/
def winS (ω : GSample n n m m) (f : Bits (Fin n ⊕ A.W)) : Prop :=
  (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
    (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)

noncomputable instance (ω : GSample n n m m) : DecidablePred (winS A ω) := Classical.decPred _

lemma win_term (hv : Function.Injective A.vin) (ω : GSample n n m m) :
    normSq (Q713BCore.res (winS A ω) ((dualA A).finalSt .search (dualS n m ω) : Bits (Fin n ⊕ A.W) → ℂ)) =
      normSq (Q713BCore.res (winS A ω) (A.finalSt .dual ω)) := by
  have e1 : Q713BCore.res (winS A ω) ((dualA A).finalSt .search (dualS n m ω) : Bits (Fin n ⊕ A.W) → ℂ) =
      Q713BCore.res (winS A ω) (Ha A *ᵥ A.finalSt .dual ω) :=
    congrArg (fun v : Bits (Fin n ⊕ A.W) → ℂ => Q713BCore.res (winS A ω) v) (finalSt_dual A hv ω)
  have e2 : Q713BCore.res (winS A ω) (Ha A *ᵥ A.finalSt .dual ω) =
      Ha A *ᵥ Q713BCore.res (winS A ω) (A.finalSt .dual ω) := by
    refine Q713BCore.Loc.res_comm (Q713BCore.onWires_loc _ _) (winS A ω) ?_ _
    intro f g h
    have h' : ∀ w : A.W, f (Sum.inr w) = g (Sum.inr w) :=
      fun w => h _ (fun ⟨j, hj⟩ => Sum.inl_ne_inr hj)
    simp only [winS, h']
  rw [e1, e2]
  exact Ha_iso A _

lemma win_eq (B : MSAdv n n m m) (mode : GameMode) :
    B.winProb mode = avg fun ω : GSample n n m m =>
      normSq (Q713BCore.res (winS B ω) (B.finalSt mode ω)) := by
  classical
  unfold MSAdv.winProb
  refine congrArg avg (funext fun ω => ?_)
  rw [Q713BCore.normSq_res]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact if_congr Iff.rfl rfl rfl

lemma win_dual (hv : Function.Injective A.vin) :
    (dualA A).winProb .search = A.winProb .dual := by
  rw [win_eq, win_eq]
  exact avg_dual_congr (n := n) (m := m)
    (fun ω => normSq (Q713BCore.res (winS A ω) ((dualA A).finalSt .search ω : Bits (Fin n ⊕ A.W) → ℂ)))
    (fun ω => normSq (Q713BCore.res (winS A ω) (A.finalSt .dual ω))) (win_term A hv)

end dual

end QubitTracking.Dev.Q713D
end

section
/-! The Hadamard extractor built from the standard-basis extractor, and Corollary 7.5 as a
reduction to Lemma 7.1. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

open QubitTracking.Dev.F45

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

/-! ### the extractor -/

section ext

variable {n m : ℕ}

/-- The exponent with `U ^ e = U⁻¹`. -/
noncomputable def expo (d : ℕ) : ℕ := Nat.card (GL (Fin d) (ZMod 2)) - 1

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

variable (E : BBExt n n m m n)

abbrev AE : Type := AW E.k (n + n + n)

noncomputable def en : AE E ≃ Fin (Fintype.card (AE E)) := Fintype.equivFin _

noncomputable def emb : Fin E.k → Fin (Fintype.card (AE E)) := fun a => en E (.inl a)

lemma emb_inj : Function.Injective (emb E) := fun _ _ h => Sum.inl_injective ((en E).injective h)

noncomputable def ops : List (COp (AE E)) :=
  invOps (K := E.k) (d := n + n + n) E.skW (pin n) (expo (n + n + n))

noncomputable def pre : List (ExtStep (Fintype.card (AE E))) :=
  (gatesOf (ops E)).map fun g => .gate (g.map (en E))

noncomputable def liftStep : ExtStep E.k → ExtStep (Fintype.card (AE E))
  | .gate g => .gate (g.map (emb E))
  | .call θ inv c => .call (θ + 1) inv (c.map (emb E))

noncomputable def implE : (o : GOrc) →
    List (Gate (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin (Fintype.card (AE E)))
      Empty Empty.elim Empty.elim)
  | .memT => (E.impl .memS).map (Gate.map (Sum.map id (Sum.map id (emb E))))
  | .memS => (E.impl .memT).map (Gate.map (Sum.map id (Sum.map id (emb E))))
  | .stage0 => (E.impl .stage0).map (Gate.map (Sum.map id (Sum.map id (emb E))))
  | .stage1 => (E.impl .stage1).map (Gate.map (Sum.map id (Sum.map id (emb E))))

@[reducible] noncomputable def extE : BBExt n n m m n where
  k := Fintype.card (AE E)
  skW := fun j => en E (.inr (.inl j))
  out := fun i => emb E (E.out i)
  impl := implE E
  prog := pre E ++ E.prog.map (liftStep E)

lemma implE_length (o : GOrc) : (implE E o).length = (E.impl (swapO o)).length := by
  cases o <;> exact List.length_map _

lemma sum_gorc (F : GOrc → ℕ) : ∑ o, F (swapO o) = ∑ o, F o :=
  Equiv.sum_comp (⟨swapO, swapO, swapO_swapO, swapO_swapO⟩ : GOrc ≃ GOrc) F

lemma extE_cost : (extE E).cost ≤ E.cost +
    ((n + n + n) + ((n + n + n) * (n + n + n)) * (2 * ((n + n + n) * ((n + n + n) * (n + n + n))))
      + ((n + n + n) * (n + n + n) + (n + n + n) + (n + n + n))) * 5 := by
  have h1 : (∑ o : GOrc, (implE E o).length) = ∑ o : GOrc, (E.impl o).length := by
    simp_rw [implE_length]
    exact sum_gorc fun o => (E.impl o).length
  have h2 : (gatesOf (ops E)).length ≤ (ops E).length * 5 := by
    have : ∀ L : List (COp (AE E)), (gatesOf L).length ≤ L.length * 5 := by
      intro L
      induction L with
      | nil => simp [gatesOf]
      | cons o L ih =>
        have e : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
        rw [e, List.length_append, List.length_cons]
        have := COp.length_gates o
        omega
    exact this _
  have h3 : (gatesOf (ops E)).length ≤
      ((n + n + n) + ((n + n + n) * (n + n + n)) * (2 * ((n + n + n) * ((n + n + n) * (n + n + n))))
      + ((n + n + n) * (n + n + n) + (n + n + n) + (n + n + n))) * 5 :=
    h2.trans (Nat.mul_le_mul_right 5 (invOps_length (K := E.k) (d := n + n + n) E.skW (pin n) _))
  show (pre E ++ E.prog.map (liftStep E)).length + (∑ o : GOrc, (implE E o).length) ≤ _
  rw [h1, List.length_append, List.length_map]
  unfold pre BBExt.cost
  rw [List.length_map]
  omega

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

lemma touches_map_inj {ι ι' κ : Type} {inLen outLen : κ → ℕ} (e : ι → ι') (he : Function.Injective e)
    (g : Gate ι κ inLen outLen) (w : ι) (h : (g.map e).Touches (e w)) : g.Touches w := by
  cases g with
  | one c U => exact he h
  | two c₁ c₂ U =>
    rcases h with h | h
    · exact Or.inl (he h)
    · exact Or.inr (he h)
  | query k i o =>
    rcases h with ⟨j, h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨j, he h⟩
    · exact Or.inr ⟨j, he h⟩

lemma extE_valid (h : E.Valid) : (extE E).Valid := by
  have hm : Function.Injective
      (Sum.map id (Sum.map id (emb E)) : Fin (n + n + n) ⊕ Fin 1 ⊕ Fin E.k → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2 ⟨Function.injective_id, emb_inj E⟩⟩
  have hm' : ∀ a : ℕ, Function.Injective
      (Sum.map id (Sum.map id (emb E)) : Fin (n + n + n) ⊕ Fin a ⊕ Fin E.k → _) := fun a =>
    Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2 ⟨Function.injective_id, emb_inj E⟩⟩
  have himpl : ∀ o : GOrc, ∀ g ∈ implE E o, ∃ g' ∈ E.impl (swapO o),
      ∀ (_ : g'.WellFormed), g.WellFormed := by
    intro o g hg
    cases o <;>
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      exact ⟨g', hg', wf_map _ (hm' _) g'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Sum.inl_injective (Sum.inr_injective ((en E).injective hab))
  · exact (emb_inj E).comp h.out_inj
  · intro o g hg
    obtain ⟨g', hg', hw⟩ := himpl o g hg
    exact hw (h.impl_wf _ g' hg')
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', hg', e⟩ := List.mem_map.1 hg
      cases e
      refine wf_map _ (en E).injective g' ?_
      obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.1 hg'
      exact COp.wf_gates o (invOps_valid _ _ _ o ho) g' hgo
    · obtain ⟨s, hs, e⟩ := List.mem_map.1 hg
      cases s with
      | gate g' =>
        cases e
        exact wf_map _ (emb_inj E) g' (h.prog_wf g' hs)
      | call θ inv c => cases e
  · intro θ inv c hc o g hg
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨g', _, e⟩ := List.mem_map.1 hc
      cases e
    · obtain ⟨s, hs, e⟩ := List.mem_map.1 hc
      cases s with
      | gate g' => cases e
      | call θ' inv' c' =>
        cases c' with
        | none =>
          injection e with _ _ h3
          cases h3
        | some c0 =>
        simp only [liftStep, ExtStep.call.injEq, Option.map_some, Option.some.injEq] at e
        obtain ⟨_, _, rfl⟩ := e
        have key : ∀ (a : ℕ) (g' : Gate (Fin (n + n + n) ⊕ Fin a ⊕ Fin E.k) Empty Empty.elim
            Empty.elim), ¬ g'.Touches (Sum.inr (Sum.inr c0)) →
            ¬ (g'.map (Sum.map id (Sum.map id (emb E)))).Touches (Sum.inr (Sum.inr (emb E c0))) :=
          fun a g' hn ht => hn (touches_map_inj _ (hm' a) g' (Sum.inr (Sum.inr c0)) ht)
        have hfree := h.ctrl_free θ' inv' c0 hs (swapO o)
        cases o <;>
        · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
          exact key _ g' (hfree g' hg')

/-! ### semantics -/

variable (A : MSAdv n n m m)

/-- The inclusion of the wires of the standard extractor (run on the dual adversary). -/
noncomputable def rho : (Fin n ⊕ A.W) ⊕ Fin E.k → (Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)) :=
  Sum.map id (emb E)

lemma rho_inj : Function.Injective (rho E A) :=
  Sum.map_injective.2 ⟨Function.injective_id, emb_inj E⟩

lemma gate_map_map {ι ι' ι'' κ : Type} {inLen outLen : κ → ℕ} (e : ι → ι') (e' : ι' → ι'')
    (g : Gate ι κ inLen outLen) : (g.map e).map e' = g.map (e' ∘ e) := by
  cases g <;> rfl

/-- The substituted circuit, with the wire type spelled out. -/
noncomputable def sub (F : BBExt n n m m n) (θ : ZMod 2) (gs : GCirc A.W (n + n + n) m m) :
    List (CG ((Fin n ⊕ A.W) ⊕ Fin F.k)) :=
  gs.flatMap fun g => match g with
    | .one c U => [.one (Sum.inl (Sum.inr c)) U]
    | .two c₁ c₂ U => [.two (Sum.inl (Sum.inr c₁)) (Sum.inl (Sum.inr c₂)) U]
    | .query o inp out =>
        (F.impl o).map (Gate.map
          (Sum.elim (fun j => Sum.inl (Sum.inr (inp j)))
            (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr)))

lemma substCirc_eq (F : BBExt n n m m n) (B : MSAdv n n m m) (θ : ZMod 2) :
    F.substCirc B θ = sub B F θ (B.g1M θ) := by
  unfold BBExt.substCirc sub
  refine List.flatMap_congr fun g _ => ?_
  cases g <;> rfl

lemma sub_dual (F : BBExt n n m m n) (θ : ZMod 2) (gs : GCirc A.W (n + n + n) m m) :
    sub (dualA A) F θ gs = sub A F θ gs := by
  unfold sub
  refine List.flatMap_congr fun g _ => ?_
  cases g <;> rfl

lemma sub_lift (θ θ' : ZMod 2) (gs : GCirc A.W (n + n + n) m m) :
    sub A (extE E) θ gs = (sub A E θ' (gs.map swapG)).map (Gate.map (rho E A)) := by
  have comp : ∀ (a b : ℕ) (inp : Fin a → A.W) (out : Fin b → A.W)
      (L : List (CG (Fin a ⊕ Fin b ⊕ Fin E.k))),
      (L.map (Gate.map (Sum.map id (Sum.map id (emb E)) :
          Fin a ⊕ Fin b ⊕ Fin E.k → Fin a ⊕ Fin b ⊕ Fin (extE E).k))).map
        (Gate.map (Sum.elim (fun j => (Sum.inl (Sum.inr (inp j)) : (Fin n ⊕ A.W) ⊕ Fin (extE E).k))
          (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr))) =
      (L.map (Gate.map (Sum.elim (fun j => (Sum.inl (Sum.inr (inp j)) : (Fin n ⊕ A.W) ⊕ Fin E.k))
          (Sum.elim (fun j => Sum.inl (Sum.inr (out j))) Sum.inr)))).map (Gate.map (rho E A)) := by
    intro a b inp out L
    refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
    refine List.map_congr_left fun g _ => ?_
    refine (gate_map_map _ _ g).trans (Eq.trans ?_ (gate_map_map _ _ g).symm)
    refine congrArg (fun f => Gate.map f g) (funext fun x => ?_)
    rcases x with x | x | x <;> rfl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold sub at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ← ih]
    refine congrArg (· ++ _) ?_
    cases g with
    | one => rfl
    | two => rfl
    | query o inp out =>
      cases o
      · exact comp _ _ inp out (E.impl .memS)
      · exact comp _ _ inp out (E.impl .memT)
      · exact comp _ _ inp out (E.impl .stage0)
      · exact comp _ _ inp out (E.impl .stage1)

lemma ctrl_lift {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ρ : α → β}
    (hρ : Function.Injective ρ) {P0 P1 M : Matrix (Bits α) (Bits α) ℂ}
    {P0' P1' M' : Matrix (Bits β) (Bits β) ℂ} (h0 : P0' = lift ρ P0) (h1 : P1' = lift ρ P1)
    (hM : M' = lift ρ M) : P0' + P1' * M' * P1' = lift ρ (P0 + P1 * M * P1) := by
  rw [h0, h1, hM, lift_add, lift_mul hρ, lift_mul hρ]

lemma step_lift (s : ExtStep E.k) :
    (extE E).stepMat A (liftStep E s) = lift (rho E A) (E.stepMat (dualA A) s) := by
  classical
  cases s with
  | gate g =>
    show ((g.map (emb E)).map Sum.inr).mat noOrc = lift (rho E A) ((g.map Sum.inr).mat noOrc)
    rw [← gate_map_mat (rho_inj E A), gate_map_map, gate_map_map]
    rfl
  | call θ inv c =>
    have hV : circMat noOrc ((extE E).substCirc A (θ + 1)) =
        lift (rho E A) (circMat noOrc (E.substCirc (dualA A) θ)) := by
      have e : (extE E).substCirc A (θ + 1) =
          (E.substCirc (dualA A) θ).map (Gate.map (rho E A)) := by
        rw [substCirc_eq, substCirc_eq]
        refine (sub_lift E A (θ + 1) θ (A.g1M (θ + 1))).trans ?_
        exact congrArg _ (sub_dual A E θ _).symm
      exact (congrArg (circMat noOrc) e).trans (circMat_map (rho_inj E A) noOrc _)
    have hM : (if inv then (circMat noOrc ((extE E).substCirc A (θ + 1)))ᴴ
          else circMat noOrc ((extE E).substCirc A (θ + 1))) =
        lift (rho E A) (if inv then (circMat noOrc (E.substCirc (dualA A) θ))ᴴ
          else circMat noOrc (E.substCirc (dualA A) θ)) := by
      rw [hV]
      cases inv
      · rfl
      · exact lift_conjTranspose _ _
    cases c with
    | none => exact hM
    | some c =>
      have hP : ∀ b : ZMod 2,
          (Matrix.diagonal fun f : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) =>
            if f (Sum.inr (emb E c)) = b then (1 : ℂ) else 0) =
          lift (rho E A) (Matrix.diagonal fun f : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) =>
            if f (Sum.inr c) = b then (1 : ℂ) else 0) := by
        intro b
        ext f g
        unfold lift
        by_cases hfg : f = g
        · subst hfg
          rw [Matrix.diagonal_apply_eq, if_pos (fun _ _ => rfl), Matrix.diagonal_apply_eq]
          rfl
        · rw [Matrix.diagonal_apply_ne _ hfg]
          split_ifs with h
          · rw [Matrix.diagonal_apply_ne]
            intro he
            apply hfg
            rw [← ext'_eq_of (rho_inj E A) g f (fun i hi => (h i hi).symm), he,
              ext'_eq_of (rho_inj E A) g g (fun _ _ => rfl)]
          · rfl
      exact ctrl_lift (rho_inj E A) (hP 0) (hP 1) hM

/-- `H^{⊗n}` on the anchor, on the wires of the standard extractor. -/
noncomputable def HaS : Matrix (Bits ((Fin n ⊕ A.W) ⊕ Fin E.k)) (Bits ((Fin n ⊕ A.W) ⊕ Fin E.k)) ℂ :=
  onWires (fun i : Fin n => (Sum.inl (Sum.inl i) : (Fin n ⊕ A.W) ⊕ Fin E.k)) (hadamard (Fin n))

lemma HaS_HaS : HaS E A * HaS E A = 1 := by
  unfold HaS
  rw [Q713BCore.onWires_mul _ (fun a b h => Sum.inl_injective (Sum.inl_injective h)), had_mul_had,
    Q713BCore.onWires_one]

lemma HaS_eq_lift : HaS E A = lift (Sum.inl : Fin n ⊕ A.W → _) (Ha A) := by
  unfold HaS Ha
  rw [lift_onWires Sum.inl_injective]
  rfl

lemma HaS_comm_gate (g : CG ((Fin n ⊕ A.W) ⊕ Fin E.k))
    (hg : ∀ i : Fin n, ¬ g.Touches (Sum.inl (Sum.inl i))) : Commute (g.mat noOrc) (HaS E A) := by
  refine Q713BCore.Loc.commute (Q713BCore.gate_loc noOrc g) (Q713BCore.onWires_loc _ _) ?_
  rintro i hi ⟨j, rfl⟩
  exact hg j hi

lemma HaS_comm_circ (L : List (CG ((Fin n ⊕ A.W) ⊕ Fin E.k)))
    (hL : ∀ g ∈ L, ∀ i : Fin n, ¬ g.Touches (Sum.inl (Sum.inl i))) :
    Commute (circMat noOrc L) (HaS E A) := by
  induction L with
  | nil => exact Commute.one_left _
  | cons g L ih =>
    rw [circMat_cons]
    exact Commute.mul_left (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (HaS_comm_gate E A g (hL g (by simp)))

lemma sub_off (F : BBExt n n m m n) (θ : ZMod 2) (gs : GCirc A.W (n + n + n) m m) :
    ∀ g ∈ sub A F θ gs, ∀ i : Fin n, ¬ g.Touches (Sum.inl (Sum.inl i)) := by
  intro g hg i ht
  unfold sub at hg
  obtain ⟨g', _, hg⟩ := List.mem_flatMap.1 hg
  cases g' with
  | one c U =>
    simp only [List.mem_singleton] at hg
    subst hg
    exact Sum.inr_ne_inl (Sum.inl_injective ht).symm
  | two c₁ c₂ U =>
    simp only [List.mem_singleton] at hg
    subst hg
    rcases ht with ht | ht
    · exact Sum.inl_ne_inr (Sum.inl_injective ht)
    · exact Sum.inl_ne_inr (Sum.inl_injective ht)
  | query o inp out =>
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hg
    obtain ⟨w, hw⟩ := map_touches _ _ _ ht
    rcases w with w | w | w
    · exact Sum.inr_ne_inl (Sum.inl_injective hw)
    · exact Sum.inr_ne_inl (Sum.inl_injective hw)
    · exact Sum.inr_ne_inl hw

lemma commute_conjTranspose {α : Type} [Fintype α] [DecidableEq α] {V H : Matrix α α ℂ}
    (h : Commute V H) (hH : Hᴴ = H) : Commute Vᴴ H := by
  have h' : star H = H := hH
  have := Commute.star_star h
  rw [h'] at this
  exact this

lemma HaS_comm_step (s : ExtStep E.k) : Commute (E.stepMat (dualA A) s) (HaS E A) := by
  classical
  cases s with
  | gate g =>
    refine HaS_comm_gate E A _ (fun i ht => ?_)
    obtain ⟨w, hw⟩ := map_touches _ _ _ ht
    exact Sum.inr_ne_inl hw
  | call θ inv c =>
    have hV : Commute (circMat noOrc (E.substCirc (dualA A) θ)) (HaS E A) := by
      have e : E.substCirc (dualA A) θ = sub A E θ ((dualA A).g1M θ) :=
        (substCirc_eq E (dualA A) θ).trans (sub_dual A E θ _)
      refine HaS_comm_circ E A _ (fun g hg => sub_off A E θ ((dualA A).g1M θ) g ?_)
      exact e ▸ hg
    have hH : (HaS E A)ᴴ = HaS E A := by
      unfold HaS
      rw [Q713BCore.onWires_conjTranspose, had_star]
    have hVd : Commute (circMat noOrc (E.substCirc (dualA A) θ))ᴴ (HaS E A) := by
      exact commute_conjTranspose hV hH
    have hM : Commute (if inv then (circMat noOrc (E.substCirc (dualA A) θ))ᴴ
        else circMat noOrc (E.substCirc (dualA A) θ)) (HaS E A) := by
      cases inv
      · exact hV
      · exact hVd
    cases c with
    | none => exact hM
    | some c =>
      have hP : ∀ b : ZMod 2, Commute
          (Matrix.diagonal fun f : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) =>
            if f (Sum.inr c) = b then (1 : ℂ) else 0) (HaS E A) := by
        intro b
        show _ * _ = _ * _
        ext f g
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases h0 : HaS E A f g = 0
        · rw [h0, mul_zero, zero_mul]
        · have : f (Sum.inr c) = g (Sum.inr c) :=
            (Q713BCore.onWires_loc _ _).supp f g h0 _ (fun ⟨j, hj⟩ => Sum.inl_ne_inr hj)
          rw [this, mul_comm]
      exact Commute.add_left (hP 0) (Commute.mul_left (Commute.mul_left (hP 1) hM) (hP 1))

lemma run_comm {β γ : Type} [Fintype β] (M : γ → Matrix β β ℂ) (H : Matrix β β ℂ)
    (L : List γ) (h : ∀ g ∈ L, M g * H = H * M g) (ψ : β → ℂ) :
    Q713BCore.run M L (H *ᵥ ψ) = H *ᵥ Q713BCore.run M L ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih =>
    rw [Q713BCore.run_cons, Q713BCore.run_cons, mulVec_mulVec, h g (by simp), ← mulVec_mulVec,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

variable (hE : E.Valid) (ω : GSample n n m m)

/-- The ancilla contents after the classical preprocessing. -/
noncomputable def a0 : Bits (Fin (Fintype.card (AE E))) :=
  fun a => (St (BBExt.skVal ω) 0 0 : Bits (AE E)) ((en E).symm a)

noncomputable def a1 : Bits (Fin (Fintype.card (AE E))) :=
  fun a => exec (ops E) (St (BBExt.skVal ω) 0 0 : Bits (AE E)) ((en E).symm a)

noncomputable def anc {α : Type} {k : ℕ} (φ : Bits α → ℂ) (a : Bits (Fin k)) :
    Bits (α ⊕ Fin k) → ℂ :=
  fun f => φ (f ∘ Sum.inl) * (if f ∘ Sum.inr = a then 1 else 0)

lemma exec_map {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (L : List (COp ι))
    (b : Bits ι) :
    exec (L.map (COp.map e)) (fun a => b (e.symm a)) = fun a => exec L b (e.symm a) := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    have h1 : (o.map e).act (fun a => b (e.symm a)) = fun a => o.act b (e.symm a) := by
      funext a
      have ht : (o.map e).target = e o.target := by cases o <;> rfl
      have hv : (o.map e).val (fun a => b (e.symm a)) = o.val b := by
        cases o <;> simp [COp.map, COp.val]
      unfold COp.act
      rw [ht, hv]
      simp only [Function.update_apply, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
    show exec (L.map (COp.map e)) ((o.map e).act (fun a => b (e.symm a))) = _
    rw [h1, ih]
    rfl

lemma run_pre (φ : Bits (Fin n ⊕ A.W) → ℂ) :
    Q713BCore.run ((extE E).stepMat A) (pre E) (anc φ (a0 E ω)) = anc φ (a1 E ω) := by
  classical
  set L : List (COp ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))) :=
    (ops E).map (COp.map (Sum.inr ∘ en E)) with hL
  have hinj : Function.Injective (Sum.inr ∘ en E : AE E → (Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) :=
    Sum.inr_injective.comp (en E).injective
  have hvalid : ∀ o ∈ L, o.Valid := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    have h' := invOps_valid (K := E.k) (d := n + n + n) _ _ _ o' ho'
    intro hc
    apply h'
    cases o' with
    | x t => exact hc
    | cnot c t => exact hinj hc
    | toff a b t =>
      rcases hc with hc | hc
      · exact Or.inl (hinj hc)
      · exact Or.inr (hinj hc)
  have hg : gatesOf L = (gatesOf (ops E)).map (fun g => (g.map (en E)).map Sum.inr) := by
    rw [hL]
    unfold gatesOf
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun o _ => ?_
    rw [COp.gates_map _ hinj]
    refine List.map_congr_left fun g _ => ?_
    rw [gate_map_map]
  have hrun : Q713BCore.run ((extE E).stepMat A) (pre E) (anc φ (a0 E ω)) =
      Q713BCore.run (fun g : CG _ => g.mat noOrc) (gatesOf L) (anc φ (a0 E ω)) := by
    rw [hg]
    unfold pre Q713BCore.run
    refine List.foldl_map.trans (Eq.trans ?_ List.foldl_map.symm)
    rfl
  rw [hrun, run_gatesOf L hvalid]
  funext f
  have hex : ∀ (M : List (COp (AE E))) (g : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))),
      (M.map (COp.map (Sum.inr ∘ en E))).foldr (fun o b => o.act b) g =
        Sum.elim (g ∘ Sum.inl) ((M.map (COp.map (en E))).foldr (fun o b => o.act b) (g ∘ Sum.inr)) := by
    intro M g
    induction M with
    | nil => funext x; cases x <;> rfl
    | cons o M ih =>
      rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, ih]
      set h := (M.map (COp.map (en E))).foldr (fun o b => o.act b) (g ∘ Sum.inr)
      have ht : (o.map (Sum.inr ∘ en E)).target =
          (Sum.inr (o.map (en E)).target : (Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) := by
        cases o <;> rfl
      have hv : (o.map (Sum.inr ∘ en E)).val (Sum.elim (g ∘ Sum.inl) h) = (o.map (en E)).val h := by
        cases o <;> rfl
      funext x
      unfold COp.act
      rw [ht, hv]
      rcases x with x | x
      · rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
      · simp only [Function.update_apply, Sum.inr.injEq, Sum.elim_inr]
  show anc φ (a0 E ω) (L.foldr (fun o b => o.act b) f) = anc φ (a1 E ω) f
  rw [hL, hex]
  unfold anc
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine congrArg (φ (f ∘ Sum.inl) * ·) (if_congr ?_ rfl rfl)
  have hv' : ∀ o ∈ (ops E).map (COp.map (en E)), o.Valid := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    have h' := invOps_valid (K := E.k) (d := n + n + n) _ _ _ o' ho'
    intro hc
    apply h'
    cases o' with
    | x t => exact hc
    | cnot c t => exact (en E).injective hc
    | toff a b t =>
      rcases hc with hc | hc
      · exact Or.inl ((en E).injective hc)
      · exact Or.inr ((en E).injective hc)
  rw [foldr_eq_iff _ hv']
  unfold a0 a1
  rw [exec_map]

/-- The register of the extractor not used by the standard extractor. -/
abbrev Rest : Type := SK (n + n + n) ⊕ Reg (n + n + n)

noncomputable def gar (f : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))) : Rest (n := n) → ZMod 2 :=
  fun r => f (Sum.inr (en E (Sum.inr r)))

noncomputable def g1 : Rest (n := n) → ZMod 2 := fun r => a1 E ω (en E (Sum.inr r))

include hE in
lemma a1_emb (j : Fin E.k) :
    a1 E ω (emb E j) = exec (ops E) (St (BBExt.skVal ω) 0 0 : Bits (AE E)) (.inl j) := by
  unfold a1 emb
  rw [Equiv.symm_apply_apply]

include hE in
/-- The block of the standard extractor holds the dual secret key. -/
lemma a1_block :
    (∀ s, a1 E ω (emb E (E.skW s)) = BBExt.skVal (dualS n m ω) s) ∧
      (∀ k, (∀ s, E.skW s ≠ k) → a1 E ω (emb E k) = 0) := by
  have hsk : BBExt.skVal ω = skf (d := n + n + n)
      (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2))
      (anchorU n n n ω.1 ω.2.1) (anchorV n n n ω.1 ω.2.2.1) := rfl
  have h := exec_inv (K := E.k) (d := n + n + n)
    (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2))
    (anchorU n n n ω.1 ω.2.1) (anchorV n n n ω.1 ω.2.2.1) (expo (n + n + n)) E.skW hE.skW_inj
    (pin n) (expo_lt _)
  rw [← hsk] at h
  have hinv : (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) ^ expo (n + n + n) =
      Ui ω.1 := by
    unfold Ui
    rw [← Units.val_pow_eq_pow_val, pow_expo]
  constructor
  · intro s
    rw [a1_emb E hE]
    refine (h.1 s).trans ?_
    rcases s with ij | i | i
    · show ((ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) ^ expo (n + n + n))
        (pin n ij.2) ij.1 = Mm ω.1 (pin n) ij.1 ij.2
      rw [hinv]
      rfl
    · exact (congrFun (T4 n n n rfl ω.1 ω.2.2.1) i).symm
    · exact (congrFun (T3 n n n rfl ω.1 ω.2.1) i).symm
  · intro k hk
    rw [a1_emb E hE]
    exact h.2 k hk

/-- The product form: the standard extractor's wires times the fixed garbage. -/
noncomputable def prodG (g : Rest (n := n) → ZMod 2) (χ : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) :
    Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) → ℂ :=
  fun f => χ (f ∘ rho E A) * (if gar E A f = g then 1 else 0)

lemma gar_off (f g : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))))
    (h : ∀ i, (∀ j, rho E A j ≠ i) → f i = g i) : gar E A f = gar E A g := by
  funext r
  refine h _ (fun j => ?_)
  rcases j with j | j
  · exact Sum.inl_ne_inr
  · intro e
    have := (en E).injective (Sum.inr_injective e)
    cases this

lemma lift_prodG (g : Rest (n := n) → ZMod 2)
    (M : Matrix (Bits ((Fin n ⊕ A.W) ⊕ Fin E.k)) (Bits ((Fin n ⊕ A.W) ⊕ Fin E.k)) ℂ)
    (χ : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) :
    lift (rho E A) M *ᵥ prodG E A g χ = prodG E A g (M *ᵥ χ) :=
  lift_tensor (rho_inj E A) M χ (fun f => if gar E A f = g then 1 else 0)
    (fun f f' h => by simp only [gar_off E A f f' h])

lemma run_main (g : Rest (n := n) → ZMod 2) (L : List (ExtStep E.k))
    (χ : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) :
    Q713BCore.run ((extE E).stepMat A) (L.map (liftStep E)) (prodG E A g χ) =
      prodG E A g (Q713BCore.run (E.stepMat (dualA A)) L χ) := by
  induction L generalizing χ with
  | nil => rfl
  | cons s L ih =>
    have h : (extE E).stepMat A (liftStep E s) *ᵥ prodG E A g χ =
        prodG E A g (E.stepMat (dualA A) s *ᵥ χ) := by
      refine Eq.trans ?_ (lift_prodG E A g (E.stepMat (dualA A) s) χ)
      exact congrArg (fun M : Matrix (Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))))
        (Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))) ℂ => M *ᵥ prodG E A g χ) (step_lift E A s)
    exact (congrArg (Q713BCore.run ((extE E).stepMat A) (L.map (liftStep E))) h).trans (ih _)

include hE in
lemma split_a1 (φ : Bits (Fin n ⊕ A.W) → ℂ) (aS : Bits (Fin E.k))
    (haS : ∀ j, a1 E ω (emb E j) = aS j) :
    anc φ (a1 E ω) = prodG E A (g1 E ω) (anc φ aS) := by
  funext f
  unfold anc prodG
  dsimp only
  have e1 : (f ∘ rho E A) ∘ Sum.inl = f ∘ Sum.inl := rfl
  rw [e1, mul_assoc]
  refine congrArg (φ (f ∘ Sum.inl) * ·) ?_
  have iff : f ∘ Sum.inr = a1 E ω ↔ (f ∘ rho E A) ∘ Sum.inr = aS ∧ gar E A f = g1 E ω := by
    constructor
    · intro h
      constructor
      · funext j
        exact (congrFun h (emb E j)).trans (haS j)
      · funext r
        exact congrFun h (en E (Sum.inr r))
    · rintro ⟨h1, h2⟩
      funext a
      obtain ⟨x, rfl⟩ := (en E).surjective a
      rcases x with j | r
      · exact (congrFun h1 j).trans (haS j).symm
      · exact congrFun h2 r
  simp only [iff, ite_and]
  split_ifs <;> simp

lemma progMat_run {k0 : ℕ} (F : BBExt n n m m k0) (B : MSAdv n n m m) (ψ : Bits (F.XW B) → ℂ) :
    F.progMat B *ᵥ ψ = Q713BCore.run (F.stepMat B) F.prog ψ := by
  unfold BBExt.progMat
  rw [Q713BCore.foldl_mul_mulVec, one_mulVec]

lemma output_eq (F : BBExt n n m m n) (B : MSAdv n n m m) (mode : GameMode)
    (ω : GSample n n m m) (a : Bits (Fin F.k))
    (ha : ∀ g : Bits (Fin F.k), ((∀ j, g (F.skW j) = BBExt.skVal ω j) ∧
        (∀ x, (∀ j, F.skW j ≠ x) → g x = 0)) ↔ g = a) :
    F.output B mode ω = Q713BCore.run (F.stepMat B) F.prog (anc (B.afterM0 mode ω) a) := by
  classical
  unfold BBExt.output
  rw [progMat_run]
  refine congrArg (Q713BCore.run (F.stepMat B) F.prog) (funext fun f => ?_)
  unfold anc
  refine congrArg (B.afterM0 mode ω (f ∘ Sum.inl) * ·) (if_congr ?_ rfl rfl)
  exact ha (f ∘ Sum.inr)

include hE in
/-- The output of the new extractor on the dual game, in terms of the standard extractor's output on
the search game. -/
lemma output_dual (hv : Function.Injective A.vin) :
    ∃ Y : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ,
      (extE E).output A .dual ω = prodG E A (g1 E ω) (HaS E A *ᵥ Y) ∧
      (Y : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) = E.output (dualA A) .search (dualS n m ω) := by
  classical
  set aS : Bits (Fin E.k) := fun j => a1 E ω (emb E j) with haS
  have hblock := a1_block E hE ω
  set χ : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ := anc (A.afterM0 .dual ω) aS with hχ
  -- the standard extractor on the dual adversary
  have hS : (E.output (dualA A) .search (dualS n m ω) : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) =
      HaS E A *ᵥ Q713BCore.run (E.stepMat (dualA A)) E.prog χ := by
    have h1 := output_eq E (dualA A) .search (dualS n m ω) aS (fun g => by
      constructor
      · rintro ⟨h1, h2⟩
        funext x
        by_cases hx : ∃ s, E.skW s = x
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 s).trans (hblock.1 s).symm
        · have hx' : ∀ s, E.skW s ≠ x := fun s h => hx ⟨s, h⟩
          exact (h2 x hx').trans (hblock.2 x hx').symm
      · rintro rfl
        exact ⟨hblock.1, hblock.2⟩)
    have h2 : (anc ((dualA A).afterM0 .search (dualS n m ω)) aS :
        Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) = HaS E A *ᵥ χ := by
      have h3 : (anc ((dualA A).afterM0 .search (dualS n m ω)) aS :
          Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ) = anc (Ha A *ᵥ A.afterM0 .dual ω) aS :=
        congrArg (fun φ : Bits (Fin n ⊕ A.W) → ℂ => anc φ aS) (afterM0_dual A hv ω)
      rw [h3, HaS_eq_lift, hχ]
      exact (lift_tensor (ρ := (Sum.inl : Fin n ⊕ A.W → (Fin n ⊕ A.W) ⊕ Fin E.k)) Sum.inl_injective
        (Ha A) (A.afterM0 .dual ω) (fun f => if f ∘ Sum.inr = aS then 1 else 0) (fun f g h => by
          have : f ∘ Sum.inr = g ∘ Sum.inr := funext fun x => h _ (fun j => Sum.inl_ne_inr)
          simp only [this])).symm
    refine h1.trans ?_
    refine (congrArg (Q713BCore.run (E.stepMat (dualA A)) E.prog) h2).trans ?_
    exact run_comm _ _ _ (fun s _ => (HaS_comm_step E A s).eq) χ
  refine ⟨_, ?_, rfl⟩
  -- the new extractor
  have h4 := output_eq (extE E) A .dual ω (a0 E ω) (fun g => by
    have hsk : ∀ j, a0 E ω ((extE E).skW j) = BBExt.skVal ω j := by
      intro j
      show (St (BBExt.skVal ω) 0 0 : Bits (AE E)) ((en E).symm (en E (.inr (.inl j)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    have hz : ∀ x, (∀ j, (extE E).skW j ≠ x) → a0 E ω x = 0 := by
      intro x hx
      show (St (BBExt.skVal ω) 0 0 : Bits (AE E)) ((en E).symm x) = 0
      obtain ⟨y, rfl⟩ := (en E).surjective x
      rw [Equiv.symm_apply_apply]
      rcases y with k | s | ⟨b, t, i, j⟩
      · rfl
      · exact absurd rfl (hx s)
      · cases b <;> rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hx : ∃ s, (extE E).skW s = x
      · obtain ⟨s, rfl⟩ := hx
        exact (h1 s).trans (hsk s).symm
      · have hx' : ∀ s, (extE E).skW s ≠ x := fun s h => hx ⟨s, h⟩
        exact (h2 x hx').trans (hz x hx').symm
    · rintro rfl
      exact ⟨hsk, hz⟩)
  refine h4.trans ?_
  have hsplit : (extE E).prog = pre E ++ E.prog.map (liftStep E) := rfl
  rw [hsplit]
  refine (Q713BCore.run_append _ _ _ _).trans ?_
  refine (congrArg (Q713BCore.run ((extE E).stepMat A) (E.prog.map (liftStep E)))
    ((run_pre E A ω (A.afterM0 .dual ω)).trans
      (split_a1 E A hE ω (A.afterM0 .dual ω) aS (fun _ => rfl)))).trans ?_
  refine (run_main E A (g1 E ω) E.prog χ).trans ?_
  refine congrArg (prodG E A (g1 E ω)) ?_
  refine Eq.trans ?_ (congrArg (fun v => HaS E A *ᵥ v) hS).symm
  rw [mulVec_mulVec, HaS_HaS, one_mulVec]

lemma sum_prodG (g : Rest (n := n) → ZMod 2) (G : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℝ) :
    (∑ f : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))),
      if gar E A f = g then G (f ∘ rho E A) else 0) = ∑ h, G h := by
  classical
  let mk : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) :=
    fun h => Sum.elim (h ∘ Sum.inl) (fun a => Sum.elim (h ∘ Sum.inr) g ((en E).symm a))
  have hr : ∀ h, mk h ∘ rho E A = h := by
    intro h
    funext x
    rcases x with x | x
    · rfl
    · show Sum.elim (h ∘ Sum.inr) g ((en E).symm (en E (.inl x))) = h (.inr x)
      rw [Equiv.symm_apply_apply]
      rfl
  have hg : ∀ h, gar E A (mk h) = g := by
    intro h
    funext r
    show Sum.elim (h ∘ Sum.inr) g ((en E).symm (en E (.inr r))) = g r
    rw [Equiv.symm_apply_apply]
    rfl
  have hmk : ∀ f, gar E A f = g → mk (f ∘ rho E A) = f := by
    intro f hf
    funext x
    rcases x with x | a
    · rfl
    · obtain ⟨y, rfl⟩ := (en E).surjective a
      show Sum.elim _ g ((en E).symm (en E y)) = _
      rw [Equiv.symm_apply_apply]
      rcases y with j | r
      · rfl
      · exact (congrFun hf r).symm
  have hinj : Function.Injective mk := fun a b h => by
    rw [← hr a, ← hr b, h]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun f => gar E A f = g) = Finset.univ.image mk := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      exact ⟨_, hmk f hf⟩
    · rintro ⟨h, rfl⟩
      exact hg h
  rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  exact Finset.sum_congr rfl fun h _ => by rw [hr]

open Classical in
/-- The numerator of `stdSucc`. -/
noncomputable def stdNum (F : BBExt n n m m n) (B : MSAdv n n m m) (mode : GameMode)
    (ω : GSample n n m m) : ℝ :=
  ∑ f : Bits (F.XW B),
    if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr (F.out i))
    then Complex.normSq (F.output B mode ω f) else 0

open Classical in
noncomputable def hadNum (F : BBExt n n m m n) (B : MSAdv n n m m) (mode : GameMode)
    (ω : GSample n n m m) : ℝ :=
  ∑ f : Bits (F.XW B),
    if ∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr (F.out i))
    then Complex.normSq
      ((onWires (fun i : Fin n => (Sum.inl (Sum.inl i) : F.XW B)) (hadamard (Fin n)) *ᵥ
        F.output B mode ω) f)
    else 0

include hE in
lemma num_eq (hv : Function.Injective A.vin) :
    hadNum (extE E) A .dual ω = stdNum E (dualA A) .search (dualS n m ω) := by
  classical
  obtain ⟨Y, h1, h2⟩ := output_dual E A hE ω hv
  have hh : (onWires (fun i : Fin n => (Sum.inl (Sum.inl i) :
        (Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))) (hadamard (Fin n)) *ᵥ
        ((extE E).output A .dual ω : Bits ((Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E))) → ℂ)) =
      prodG E A (g1 E ω) Y := by
    have hl : onWires (fun i : Fin n => (Sum.inl (Sum.inl i) :
          (Fin n ⊕ A.W) ⊕ Fin (Fintype.card (AE E)))) (hadamard (Fin n)) =
        lift (rho E A) (HaS E A) := by
      unfold HaS
      rw [lift_onWires (rho_inj E A)]
      rfl
    rw [hl]
    refine (congrArg (fun v => lift (rho E A) (HaS E A) *ᵥ v) h1).trans ?_
    rw [lift_prodG, mulVec_mulVec, HaS_HaS, one_mulVec]
  let G : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℝ := fun h =>
    if ∀ i, h (Sum.inl (Sum.inl i)) = h (Sum.inr (E.out i)) then Complex.normSq (Y h) else 0
  have hR : stdNum E (dualA A) .search (dualS n m ω) = ∑ h, G h := by
    unfold stdNum
    refine Finset.sum_congr rfl fun h _ => ?_
    exact if_congr Iff.rfl (congrArg (fun v : Bits ((Fin n ⊕ A.W) ⊕ Fin E.k) → ℂ =>
      Complex.normSq (v h)) h2.symm) rfl
  rw [hR, ← sum_prodG E A (g1 E ω) G]
  unfold hadNum
  refine Finset.sum_congr rfl fun f _ => ?_
  have hval := congrFun hh f
  show (if ∀ i : Fin n, f (Sum.inl (Sum.inl i)) = f (Sum.inr (emb E (E.out i))) then _ else 0) = _
  refine Eq.trans (b := if ∀ i : Fin n, f (Sum.inl (Sum.inl i)) = f (Sum.inr (emb E (E.out i)))
    then Complex.normSq (prodG E A (g1 E ω) Y f) else 0)
    (if_congr Iff.rfl (congrArg Complex.normSq hval) rfl) ?_
  unfold prodG G
  have hc : (∀ i, (f ∘ rho E A) (Sum.inl (Sum.inl i)) = (f ∘ rho E A) (Sum.inr (E.out i))) ↔
      ∀ i : Fin n, f (Sum.inl (Sum.inl i)) = f (Sum.inr (emb E (E.out i))) := Iff.rfl
  simp only [hc]
  by_cases hg : gar E A f = g1 E ω
  · simp [hg]
  · simp [hg]

end ext

/-! ### the theorem -/

lemma hadSucc_eq {n m : ℕ} (E : BBExt n n m m n) (hE : E.Valid) (A : MSAdv n n m m)
    (hv : Function.Injective A.vin) :
    (extE E).hadSucc A .dual = E.stdSucc (dualA A) .search := by
  have h1 : (extE E).hadSucc A .dual =
      (avg fun ω => hadNum (extE E) A .dual ω) / A.notAbortProb .dual := rfl
  have h2 : E.stdSucc (dualA A) .search =
      (avg fun ω => stdNum E (dualA A) .search ω) / (dualA A).notAbortProb .search := rfl
  rw [h1, h2, notAbort_dual A hv]
  refine congrArg (· / A.notAbortProb .dual) ?_
  exact (avg_dual_congr (n := n) (m := m) (fun ω => stdNum E (dualA A) .search ω)
    (fun ω => hadNum (extE E) A .dual ω) (fun ω => (num_eq E A hE ω hv).symm)).symm

end QubitTracking.Dev.Q713D

namespace QubitTracking

open Dev.Q713D PPADSIS.SubexpSIS in
theorem chk_corollary_7_5 (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l) :
    ∃ E : (l : ℕ) → BBExt (n l) (n l) (m l) (m l) (n l), BBEfficient E ∧
      ∀ A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l), MSEfficient A .dual →
        (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
          ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .dual) →
        ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
          ∀ l, 1 - 2 * Real.sqrt 2 * Real.sqrt ((A l).lossGivenNotAbort .dual) - ν l ≤
            (E l).hadSucc (A l) .dual := by
  obtain ⟨E, ⟨p, hp, hE⟩, H⟩ := lemma_7_1 n m hn hm hnl
  have hd : PolyBounded (fun l => n l + n l + n l) := pb_add (pb_add hn hn) hn
  refine ⟨fun l => extE (E l), ?_, ?_⟩
  · have hdd := pb_mul hd hd
    have hddd := pb_mul hd hdd
    have hbig := pb_add hp (pb_mul (pb_add (pb_add hd (pb_mul hdd (pb_mul (pb_const 2) hddd)))
      (pb_add (pb_add hdd hd) hd)) (pb_const 5))
    refine ⟨_, hbig, fun l => ⟨extE_valid (E l) (hE l).1, ?_⟩⟩
    exact (extE_cost (E l)).trans (Nat.add_le_add_right (hE l).2 _)
  · intro A hA hnab
    obtain ⟨q, hq, hAq⟩ := hA
    have hv : ∀ l, Function.Injective (A l).vin := fun l => (hAq l).1.vin_inj
    have hA' : MSEfficient (fun l => dualA (A l)) .search := by
      refine ⟨_, pb_add hq hd, fun l => ⟨dualA_valid _ (hAq l).1, ?_⟩⟩
      rw [dualA_size]
      exact Nat.add_le_add_right (hAq l).2 _
    have hnab' : ∃ p : ℕ → ℕ, PolyBounded p ∧
        ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (dualA (A l)).notAbortProb .search := by
      obtain ⟨r, hr, h⟩ := hnab
      refine ⟨r, hr, fun l => ?_⟩
      rw [notAbort_dual _ (hv l)]
      exact h l
    obtain ⟨ν, hν, h⟩ := H (fun l => dualA (A l)) hA' hnab'
    refine ⟨ν, hν, fun l => ?_⟩
    have hloss : (dualA (A l)).lossGivenNotAbort .search = (A l).lossGivenNotAbort .dual := by
      unfold MSAdv.lossGivenNotAbort
      rw [win_dual _ (hv l), notAbort_dual _ (hv l)]
    have := h l
    rw [hloss, ← hadSucc_eq (E l) (hE l).1 (A l) (hv l)] at this
    exact this

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_corollary_7_5 := @QubitTracking.chk_corollary_7_5
