-- Prove2me | solution 1 for QubitTracking.theorem_7_9_repaired
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:38:01.912265+00:00
-- url     : https://prove2.me/submissions/ee2fca49-c967-4840-a5ef-7090535e0558

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Theorems.hex_97.hex_01.Thm_QubitTracking_lemma_7_1
import Theorems.hex_e2.hex_30.Thm_QubitTracking_corollary_7_7
import Theorems.hex_9e.hex_c9.Thm_QubitTracking_corollary_7_5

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

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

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

lemma normSq_comp_equiv (e : β ≃ β) (ψ : β → ℂ) : normSq (fun f => ψ (e f)) = normSq ψ :=
  Equiv.sum_comp e (fun f => Complex.normSq (ψ f))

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

variable (u v : Fin d → ZMod 2) (e : ℕ)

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

section swap

variable {ι ι' : Type} {d m0 m1 : ℕ}

end swap

/-! ### the dual sample -/

section dual

variable (n m : ℕ)

def pin : Fin (n + n + n) ≃ Fin (n + n + n) := piF n n n rfl

variable {n m}

/-! ### the dual adversary -/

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

variable (A : MSAdv n n m m)

/-- The winning event. -/
def winS (ω : GSample n n m m) (f : Bits (Fin n ⊕ A.W)) : Prop :=
  (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
    (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)

noncomputable instance (ω : GSample n n m m) : DecidablePred (winS A ω) := Classical.decPred _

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

variable (E : BBExt n n m m n)

abbrev AE : Type := AW E.k (n + n + n)

noncomputable def en : AE E ≃ Fin (Fintype.card (AE E)) := Fintype.equivFin _

noncomputable def emb : Fin E.k → Fin (Fintype.card (AE E)) := fun a => en E (.inl a)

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

/-! ### semantics -/

variable (A : MSAdv n n m m)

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

lemma ctrl_lift {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ρ : α → β}
    (hρ : Function.Injective ρ) {P0 P1 M : Matrix (Bits α) (Bits α) ℂ}
    {P0' P1' M' : Matrix (Bits β) (Bits β) ℂ} (h0 : P0' = lift ρ P0) (h1 : P1' = lift ρ P1)
    (hM : M' = lift ρ M) : P0' + P1' * M' * P1' = lift ρ (P0 + P1 * M * P1) := by
  rw [h0, h1, hM, lift_add, lift_mul hρ, lift_mul hρ]

lemma commute_conjTranspose {α : Type} [Fintype α] [DecidableEq α] {V H : Matrix α α ℂ}
    (h : Commute V H) (hH : Hᴴ = H) : Commute Vᴴ H := by
  have h' : star H = H := hH
  have := Commute.star_star h
  rw [h'] at this
  exact this

variable (hE : E.Valid) (ω : GSample n n m m)

noncomputable def anc {α : Type} {k : ℕ} (φ : Bits α → ℂ) (a : Bits (Fin k)) :
    Bits (α ⊕ Fin k) → ℂ :=
  fun f => φ (f ∘ Sum.inl) * (if f ∘ Sum.inr = a then 1 else 0)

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

end ext

/-! ### the theorem -/

end QubitTracking.Dev.Q713D

namespace QubitTracking

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.C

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

variable {κ : Type} {inLen outLen : κ → ℕ}

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

/-! ### Circuits that act as permutations of the basis -/

end Generic

/-! ### The anchor state -/

section Anchor

variable {n : ℕ} (U : GL (Fin (n + n + n)) (ZMod 2)) (u' v' : Bits (Fin n))

end Anchor

/-! ### The adversary -/

section Adv

variable (n m : ℕ)

/-! #### The initial state -/

variable (on : Bool) (ω : GSample n n m m)

/-! #### The action of `𝒜⁰_M` -/

/-! #### The action of `𝒜¹_M`, `𝒜²_M` -/

end Adv

/-! #### The adversary wins whenever it does not abort -/

section Win

variable (n m : ℕ) (ω : GSample n n m m)

end Win

/-! ### The extractor cannot do better than `2^{-n}` -/

section Extract

variable (n m : ℕ) (E : BBExt n n m m n)

end Extract

/-! ### The disproof -/

end QubitTracking.Dev.C

namespace QubitTracking

open QubitTracking.Dev.C

end QubitTracking
end

section
/-! Controlled one- and two-qubit gates from one- and two-qubit gates, with two clean spare
qubits (an eigenvector of the gate is prepared on the spares). -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

abbrev B1 : Type := Bits (Fin 1)
abbrev B2 : Type := Bits (Fin 2)

/-! ### data attached to a gate -/

noncomputable def m1 (U : Matrix.unitaryGroup B1 ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => (U : Matrix B1 B1 ℂ) (fun _ => a) (fun _ => b)

lemma oneMat_m1 (U : Matrix.unitaryGroup B1 ℂ) : oneMat (m1 U) = (U : Matrix B1 B1 ℂ) := by
  ext x y
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Subsingleton.elim i 0]
  have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
  show (U : Matrix B1 B1 ℂ) (fun _ => x 0) (fun _ => y 0) = _
  rw [hx, hy]

lemma m1_unitary (U : Matrix.unitaryGroup B1 ℂ) : (m1 U)ᴴ * m1 U = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [Matrix.star_eq_conjTranspose] at h
  ext a b
  have := congrFun (congrFun h (fun _ => a)) (fun _ => b)
  rw [mul_apply, sum_bits1] at this
  rw [mul_apply]
  refine this.trans ?_
  have e : (fun _ : Fin 1 => a) = (fun _ => b) ↔ a = b :=
    ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
  simp [Matrix.one_apply, e]

lemma eigen_data (U : Matrix.unitaryGroup B2 ℂ) :
    ∃ (V : Matrix.unitaryGroup B2 ℂ) (lam : ℂ), (starRingEnd ℂ) lam * lam = 1 ∧
      (U : Matrix B2 B2 ℂ) *ᵥ (fun x => (V : Matrix B2 B2 ℂ) x 0) =
        lam • (fun x => (V : Matrix B2 B2 ℂ) x 0) := by
  set M : Matrix B2 B2 ℂ := (U : Matrix B2 B2 ℂ) with hM
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hMv : M *ᵥ v = lam • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  set w : EuclideanSpace ℂ B2 := WithLp.toLp 2 v with hw
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    have := congrArg (WithLp.ofLp) h
    simpa [hw] using this
  set u : EuclideanSpace ℂ B2 := ((‖w‖ : ℂ))⁻¹ • w with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  set ψ : B2 → ℂ := WithLp.ofLp u with hψ
  have hMψ : M *ᵥ ψ = lam • ψ := by
    have e : ψ = ((‖w‖ : ℂ))⁻¹ • v := rfl
    rw [e, mulVec_smul, hMv, smul_comm]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ B2) = Fintype.card B2 := finrank_euclideanSpace
  have horth : Orthonormal ℂ (({(0 : B2)} : Set B2).restrict (fun _ => u)) := by
    refine ⟨fun _ => hnu, fun a b hab => absurd ?_ hab⟩
    exact Subtype.ext (a.2.trans b.2.symm)
  obtain ⟨bas, hbas⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : bas 0 = u := hbas 0 rfl
  set V : Matrix B2 B2 ℂ := fun x i => WithLp.ofLp (bas i) x with hV
  have hVu : Vᴴ * V = 1 := by
    ext i j
    have h := orthonormal_iff_ite.1 bas.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [mul_apply, Matrix.one_apply, ← h]
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_apply]
    exact mul_comm _ _
  have hVmem : V ∈ Matrix.unitaryGroup B2 ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hVu]
  have hcol : (fun x => V x 0) = ψ := by
    funext x
    show WithLp.ofLp (bas 0) x = _
    rw [hb0]
  refine ⟨⟨V, hVmem⟩, lam, ?_, ?_⟩
  · have hU : Mᴴ * M = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.1 U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hψψ : star ψ ⬝ᵥ ψ = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
      rw [EuclideanSpace.inner_eq_star_dotProduct, hnu] at h
      rw [dotProduct_comm]
      simpa [hψ] using h
    have h1 : star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ) = 1 := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one, hψψ]
    rw [hMψ, star_smul, smul_dotProduct, dotProduct_smul, hψψ] at h1
    simpa using h1
  · show M *ᵥ (fun x => V x 0) = lam • fun x => V x 0
    rw [hcol, hMψ]

noncomputable def eV (U : Matrix.unitaryGroup B2 ℂ) : Matrix.unitaryGroup B2 ℂ :=
  Classical.choose (eigen_data U)
noncomputable def eL (U : Matrix.unitaryGroup B2 ℂ) : ℂ :=
  Classical.choose (Classical.choose_spec (eigen_data U))
lemma eL_unit (U : Matrix.unitaryGroup B2 ℂ) : (starRingEnd ℂ) (eL U) * eL U = 1 :=
  (Classical.choose_spec (Classical.choose_spec (eigen_data U))).1
noncomputable def e0 (U : Matrix.unitaryGroup B2 ℂ) : B2 → ℂ := fun x => (eV U : Matrix B2 B2 ℂ) x 0
lemma e0_eig (U : Matrix.unitaryGroup B2 ℂ) : (U : Matrix B2 B2 ℂ) *ᵥ e0 U = eL U • e0 U :=
  (Classical.choose_spec (Classical.choose_spec (eigen_data U))).2

/-- The diagonal one-qubit gate `diag(conj λ, 1)`. -/
noncomputable def phM (lam : ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a => if a = 0 then (starRingEnd ℂ) lam else 1

lemma phM_unitary (lam : ℂ) (h : (starRingEnd ℂ) lam * lam = 1) : (phM lam)ᴴ * phM lam = 1 := by
  unfold phM
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  simp only [Pi.star_apply]
  split_ifs
  · rw [show star ((starRingEnd ℂ) lam) = lam from Complex.conj_conj lam, mul_comm, h]
  · simp

noncomputable def uPh (U : Matrix.unitaryGroup B2 ℂ) : Matrix.unitaryGroup B1 ℂ :=
  ⟨oneMat (phM (eL U)), oneMat_unitary _ (phM_unitary _ (eL_unit U))⟩

/-! ### the gate lists -/

section gates

variable {ι : Type}

def cswap (F c s : ι) : List (COp ι) := [.cnot s c, .toff F c s, .cnot s c]

def swBlk (F c1 c2 S1 S2 : ι) : List (COp ι) :=
  [.x F] ++ cswap F c1 S1 ++ cswap F c2 S2 ++ [.x F]

/-- The gate `g`, controlled on wire `F`, using the spare wires `S1, S2`. -/
noncomputable def ctrlG [DecidableEq ι] (F S1 S2 : ι) : CG ι → List (CG ι)
  | .one c U => [.two F c (uCtl (m1 U) (m1_unitary U))]
  | .two c1 c2 U =>
      [.two S1 S2 (eV U)] ++ gatesOf (swBlk F c1 c2 S1 S2) ++ [.two c1 c2 U] ++
        gatesOf (swBlk F c1 c2 S1 S2) ++ [.one F (uPh U), .two S1 S2 (eV U)⁻¹]
  | .query k _ _ => k.elim

/-- The circuit `C`, executed when wire `F` holds `v`. -/
noncomputable def ctrlOn [DecidableEq ι] (v : ZMod 2) (F S1 S2 : ι) (C : List (CG ι)) :
    List (CG ι) :=
  if v = 1 then C.flatMap (ctrlG F S1 S2)
  else [.one F uX] ++ C.flatMap (ctrlG F S1 S2) ++ [.one F uX]

lemma gatesOf_map {ι' : Type} [DecidableEq ι] [DecidableEq ι'] (e : ι → ι')
    (he : Function.Injective e) (L : List (COp ι)) :
    (gatesOf L).map (Gate.map e) = gatesOf (L.map (COp.map e)) := by
  unfold gatesOf
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun o _ => (COp.gates_map e he o).symm

lemma ctrlG_map {ι' : Type} [DecidableEq ι] [DecidableEq ι'] (e : ι → ι')
    (he : Function.Injective e) (F S1 S2 : ι) (g : CG ι) :
    (ctrlG F S1 S2 g).map (Gate.map e) = ctrlG (e F) (e S1) (e S2) (g.map e) := by
  cases g with
  | one c U => rfl
  | two c1 c2 U =>
    show List.map (Gate.map e) ([.two S1 S2 (eV U)] ++ gatesOf (swBlk F c1 c2 S1 S2) ++
        [.two c1 c2 U] ++ gatesOf (swBlk F c1 c2 S1 S2) ++ [.one F (uPh U), .two S1 S2 (eV U)⁻¹]) =
      [.two (e S1) (e S2) (eV U)] ++ gatesOf (swBlk (e F) (e c1) (e c2) (e S1) (e S2)) ++
        [.two (e c1) (e c2) U] ++ gatesOf (swBlk (e F) (e c1) (e c2) (e S1) (e S2)) ++
        [.one (e F) (uPh U), .two (e S1) (e S2) (eV U)⁻¹]
    have h : swBlk (e F) (e c1) (e c2) (e S1) (e S2) =
        (swBlk F c1 c2 S1 S2).map (COp.map e) := rfl
    rw [h, ← gatesOf_map e he]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  | query k _ _ => exact k.elim

lemma ctrlOn_map {ι' : Type} [DecidableEq ι] [DecidableEq ι'] (e : ι → ι')
    (he : Function.Injective e) (v : ZMod 2) (F S1 S2 : ι) (C : List (CG ι)) :
    (ctrlOn v F S1 S2 C).map (Gate.map e) =
      ctrlOn v (e F) (e S1) (e S2) (C.map (Gate.map e)) := by
  have h : (C.flatMap (ctrlG F S1 S2)).map (Gate.map e) =
      (C.map (Gate.map e)).flatMap (ctrlG (e F) (e S1) (e S2)) := by
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun g _ => ctrlG_map e he F S1 S2 g
  unfold ctrlOn
  split_ifs
  · exact h
  · rw [List.map_append, List.map_append, h]
    rfl

/-- Distinctness of the flag and the two spares. -/
structure Anc (F S1 S2 : ι) : Prop where
  F1 : F ≠ S1
  F2 : F ≠ S2
  S12 : S1 ≠ S2

/-- The gate is well formed and avoids the flag and the spares. -/
def Free (F S1 S2 : ι) (g : CG ι) : Prop :=
  g.WellFormed ∧ ¬ g.Touches F ∧ ¬ g.Touches S1 ∧ ¬ g.Touches S2

lemma swBlk_valid {F S1 S2 c1 c2 : ι} (h : Anc F S1 S2) (hc : c1 ≠ c2) (h1F : c1 ≠ F)
    (h2F : c2 ≠ F) (h11 : c1 ≠ S1) (h12 : c1 ≠ S2) (h21 : c2 ≠ S1) (h22 : c2 ≠ S2) :
    ∀ o ∈ swBlk F c1 c2 S1 S2, o.Valid := by
  intro o ho
  simp only [swBlk, cswap, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact id
  · exact fun e : c1 = S1 => h11 e
  · rintro (e | e)
    · exact h.F1 e.symm
    · exact h11 e.symm
  · exact fun e : c1 = S1 => h11 e
  · exact fun e : c2 = S2 => h22 e
  · rintro (e | e)
    · exact h.F2 e.symm
    · exact h22 e.symm
  · exact fun e : c2 = S2 => h22 e
  · exact id

lemma ctrlG_wf [DecidableEq ι] {F S1 S2 : ι} (h : Anc F S1 S2) (g : CG ι) (hg : Free F S1 S2 g) :
    ∀ g' ∈ ctrlG F S1 S2 g, g'.WellFormed := by
  obtain ⟨hw, hF, h1, h2⟩ := hg
  cases g with
  | one c U =>
    intro g' hg'
    simp only [ctrlG, List.mem_singleton] at hg'
    subst hg'
    exact fun e : F = c => hF e
  | two c1 c2 U =>
    have hv := swBlk_valid h (c1 := c1) (c2 := c2) hw
      (fun e => hF (Or.inl e.symm)) (fun e => hF (Or.inr e.symm))
      (fun e => h1 (Or.inl e.symm)) (fun e => h2 (Or.inl e.symm))
      (fun e => h1 (Or.inr e.symm)) (fun e => h2 (Or.inr e.symm))
    have hsw : ∀ g' ∈ gatesOf (swBlk F c1 c2 S1 S2), g'.WellFormed := by
      intro g' hg'
      obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.1 hg'
      exact COp.wf_gates o (hv o ho) g' hgo
    intro g' hg'
    simp only [ctrlG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with (((rfl | hg') | rfl) | hg') | (rfl | rfl)
    · exact h.S12
    · exact hsw g' hg'
    · exact hw
    · exact hsw g' hg'
    · trivial
    · exact h.S12
  | query k _ _ => exact k.elim

lemma ctrlOn_wf [DecidableEq ι] {F S1 S2 : ι} (h : Anc F S1 S2) (v : ZMod 2) (C : List (CG ι))
    (hC : ∀ g ∈ C, Free F S1 S2 g) : ∀ g' ∈ ctrlOn v F S1 S2 C, g'.WellFormed := by
  have hf : ∀ g' ∈ C.flatMap (ctrlG F S1 S2), g'.WellFormed := by
    intro g' hg'
    obtain ⟨g, hg, hgg⟩ := List.mem_flatMap.1 hg'
    exact ctrlG_wf h g (hC g hg) g' hgg
  intro g' hg'
  unfold ctrlOn at hg'
  split_ifs at hg'
  · exact hf g' hg'
  · simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with (rfl | hg') | rfl
    · trivial
    · exact hf g' hg'
    · trivial

lemma ctrlG_touches [DecidableEq ι] (F S1 S2 : ι) (g : CG ι) (w : ι)
    (hF : w ≠ F) (h1 : w ≠ S1) (h2 : w ≠ S2) (hg : ¬ g.Touches w) :
    ∀ g' ∈ ctrlG F S1 S2 g, ¬ g'.Touches w := by
  cases g with
  | one c U =>
    intro g' hg'
    simp only [ctrlG, List.mem_singleton] at hg'
    subst hg'
    rintro (e | e)
    · exact hF e
    · exact hg e
  | two c1 c2 U =>
    have hc1 : w ≠ c1 := fun e => hg (Or.inl e)
    have hc2 : w ≠ c2 := fun e => hg (Or.inr e)
    have hsw : ∀ g' ∈ gatesOf (swBlk F c1 c2 S1 S2), ¬ g'.Touches w := by
      intro g' hg'
      obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.1 hg'
      simp only [swBlk, cswap, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [COp.gates] at hgo
        try split_ifs at hgo
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
        all_goals rcases hgo with rfl | rfl | rfl | rfl | rfl
        all_goals simp [Gate.Touches, hF, h1, h2, hc1, hc2]
    intro g' hg'
    simp only [ctrlG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with (((rfl | hg') | rfl) | hg') | (rfl | rfl)
    · simp [Gate.Touches, h1, h2]
    · exact hsw g' hg'
    · exact hg
    · exact hsw g' hg'
    · exact hF
    · simp [Gate.Touches, h1, h2]
  | query k _ _ => exact k.elim

lemma ctrlOn_touches [DecidableEq ι] (v : ZMod 2) (F S1 S2 : ι) (C : List (CG ι)) (w : ι)
    (hF : w ≠ F) (h1 : w ≠ S1) (h2 : w ≠ S2) (hC : ∀ g ∈ C, ¬ g.Touches w) :
    ∀ g' ∈ ctrlOn v F S1 S2 C, ¬ g'.Touches w := by
  have hf : ∀ g' ∈ C.flatMap (ctrlG F S1 S2), ¬ g'.Touches w := by
    intro g' hg'
    obtain ⟨g, hg, hgg⟩ := List.mem_flatMap.1 hg'
    exact ctrlG_touches F S1 S2 g w hF h1 h2 (hC g hg) g' hgg
  intro g' hg'
  unfold ctrlOn at hg'
  split_ifs at hg'
  · exact hf g' hg'
  · simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with (rfl | hg') | rfl
    · exact hF
    · exact hf g' hg'
    · exact hF

lemma length_gatesOf_le [DecidableEq ι] (L : List (COp ι)) : (gatesOf L).length ≤ L.length * 5 := by
  induction L with
  | nil => simp [gatesOf]
  | cons o L ih =>
    have e : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
    rw [e, List.length_append, List.length_cons]
    have := COp.length_gates o
    omega

lemma ctrlG_length [DecidableEq ι] (F S1 S2 : ι) (g : CG ι) : (ctrlG F S1 S2 g).length ≤ 100 := by
  cases g with
  | one c U => simp [ctrlG]
  | two c1 c2 U =>
    have h := length_gatesOf_le (swBlk F c1 c2 S1 S2)
    have h8 : (swBlk F c1 c2 S1 S2).length = 8 := rfl
    simp only [ctrlG, List.length_append, List.length_cons, List.length_nil]
    omega
  | query k _ _ => exact k.elim

lemma ctrlOn_length [DecidableEq ι] (v : ZMod 2) (F S1 S2 : ι) (C : List (CG ι)) :
    (ctrlOn v F S1 S2 C).length ≤ 100 * C.length + 2 := by
  have h : (C.flatMap (ctrlG F S1 S2)).length ≤ 100 * C.length := by
    induction C with
    | nil => simp
    | cons g C ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := ctrlG_length F S1 S2 g
      omega
  unfold ctrlOn
  split_ifs
  · omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end gates

/-! ### semantics -/

section sem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable abbrev cm (C : List (CG ι)) : Matrix (Bits ι) (Bits ι) ℂ := circMat noOrc C

lemma two_apply (c t : ι) (h : c ≠ t) (U : Matrix.unitaryGroup B2 ℂ) (ψ : Bits ι → ℂ)
    (f : Bits ι) :
    ((Gate.two c t U : CG ι).mat noOrc *ᵥ ψ) f =
      ∑ y : B2, (U : Matrix B2 B2 ℂ) (f ∘ pairWires c t) y * ψ (ext' (pairWires c t) y f) := by
  show (onWires (pairWires c t) (U : Matrix B2 B2 ℂ) *ᵥ ψ) f = _
  rw [onWires_eq_lift, lift_mulVec (pair_injective h)]

lemma cm_one (g : CG ι) : cm [g] = g.mat noOrc := by
  simp [cm, circMat]

lemma cm_mulVec_append (C D : List (CG ι)) (ψ : Bits ι → ℂ) :
    cm (C ++ D) *ᵥ ψ = cm D *ᵥ (cm C *ᵥ ψ) := by
  unfold cm
  rw [circMat_append, mulVec_mulVec]

lemma cm_gatesOf (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (ψ : Bits ι → ℂ) :
    cm (gatesOf L) *ᵥ ψ = fun f => ψ (L.foldr (fun o b => o.act b) f) := by
  unfold cm
  rw [circMat_mulVec]
  exact run_gatesOf L h ψ

lemma x_apply (t : ι) (ψ : Bits ι → ℂ) (f : Bits ι) :
    ((Gate.one t uX : CG ι).mat noOrc *ᵥ ψ) f = ψ (Function.update f t (f t + 1)) := by
  show (onWires (fun _ : Fin 1 => t) (oneMat Xm) *ᵥ ψ) f = _
  rw [one_mulVec_apply, COp.Xsum]

variable {F S1 S2 : ι}

lemma ext'_pair_0 {c t : ι} (h : c ≠ t) (y : B2) (f : Bits ι) : ext' (pairWires c t) y f c = y 0 :=
  ext'_at (pair_injective h) y f 0

lemma ext'_pair_1 {c t : ι} (h : c ≠ t) (y : B2) (f : Bits ι) : ext' (pairWires c t) y f t = y 1 :=
  ext'_at (pair_injective h) y f 1

lemma ext'_pair_off {c t i : ι} (hc : i ≠ c) (ht : i ≠ t) (y : B2) (f : Bits ι) :
    ext' (pairWires c t) y f i = f i := by
  refine ext'_off _ _ _ _ (fun j hj => ?_)
  fin_cases j
  · exact hc hj.symm
  · exact ht hj.symm

/-- The spares hold zero on the support of `ψ`. -/
def Clean (S1 S2 : ι) (ψ : Bits ι → ℂ) : Prop := ∀ f, ψ f ≠ 0 → f S1 = 0 ∧ f S2 = 0

lemma two_ctrl_apply (h : Anc F S1 S2) (c1 c2 : ι) (hc : c1 ≠ c2) (h1F : c1 ≠ F)
    (h2F : c2 ≠ F) (h11 : c1 ≠ S1) (h12 : c1 ≠ S2) (h21 : c2 ≠ S1) (h22 : c2 ≠ S2)
    (U : Matrix.unitaryGroup B2 ℂ) (ψ : Bits ι → ℂ) (hψ : Clean S1 S2 ψ) :
    cm (ctrlG F S1 S2 (.two c1 c2 U)) *ᵥ ψ =
      fun f => if f F = 1 then ((Gate.two c1 c2 U : CG ι).mat noOrc *ᵥ ψ) f else ψ f := by
  set sp : Fin 2 → ι := pairWires S1 S2 with hsp
  set cw : Fin 2 → ι := pairWires c1 c2 with hcw
  have spinj : Function.Injective sp := pair_injective h.S12
  have cwinj : Function.Injective cw := pair_injective hc
  set ψb : Bits ι → ℂ := fun f => ψ (ext' sp 0 f) with hψb
  have hψψ : ∀ f, ψ f = if f ∘ sp = 0 then ψb f else 0 := by
    intro f
    split_ifs with hf
    · show ψ f = ψ (ext' sp 0 f)
      rw [← hf, ext'_eq_of spinj f f (fun _ _ => rfl)]
    · by_contra hne
      apply hf
      obtain ⟨a, b⟩ := hψ f hne
      funext j
      fin_cases j
      · exact a
      · exact b
  -- pointwise facts on the wire values
  have hFsp : ∀ (y : B2) (f : Bits ι), ext' sp y f F = f F := fun y f =>
    ext'_pair_off h.F1 h.F2 y f
  have hFcw : ∀ (y : B2) (f : Bits ι), ext' cw y f F = f F := fun y f =>
    ext'_pair_off h1F.symm h2F.symm y f
  have swap_sp_cw : ∀ (y z : B2) (f : Bits ι),
      ext' sp y (ext' cw z f) = ext' cw z (ext' sp y f) := by
    intro y z f
    funext i
    by_cases i1 : i = S1
    · subst i1
      rw [ext'_pair_0 h.S12, ext'_pair_off h11.symm h21.symm, ext'_pair_0 h.S12]
    by_cases i2 : i = S2
    · subst i2
      rw [ext'_pair_1 h.S12, ext'_pair_off h12.symm h22.symm, ext'_pair_1 h.S12]
    by_cases j1 : i = c1
    · subst j1
      rw [ext'_pair_off i1 i2, ext'_pair_0 hc, ext'_pair_0 hc]
    by_cases j2 : i = c2
    · subst j2
      rw [ext'_pair_off i1 i2, ext'_pair_1 hc, ext'_pair_1 hc]
    rw [ext'_pair_off i1 i2, ext'_pair_off j1 j2, ext'_pair_off j1 j2, ext'_pair_off i1 i2]
  have sp_sp : ∀ (y z : B2) (f : Bits ι), ext' sp y (ext' sp z f) = ext' sp y f := by
    intro y z f
    funext i
    by_cases hi : ∃ j, sp j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [ext'_at spinj, ext'_at spinj]
    · have hi' : ∀ j, sp j ≠ i := fun j e => hi ⟨j, e⟩
      rw [ext'_off _ _ _ _ hi', ext'_off _ _ _ _ hi', ext'_off _ _ _ _ hi']
  have cw_sp : ∀ (y : B2) (f : Bits ι), ext' sp y f ∘ cw = f ∘ cw := by
    intro y f
    funext j
    fin_cases j
    · exact ext'_pair_off h11 h12 y f
    · exact ext'_pair_off h21 h22 y f
  have sp_cw : ∀ (y : B2) (f : Bits ι), ext' cw y f ∘ sp = f ∘ sp := by
    intro y f
    funext j
    fin_cases j
    · exact ext'_pair_off h11.symm h21.symm y f
    · exact ext'_pair_off h12.symm h22.symm y f
  have cw_self : ∀ f : Bits ι, ext' cw (f ∘ cw) f = f := fun f =>
    ext'_eq_of cwinj f f (fun _ _ => rfl)
  have ψb_sp : ∀ (y : B2) (f : Bits ι), ψb (ext' sp y f) = ψb f := fun y f => by
    simp only [hψb, sp_sp]
  -- step 1: prepare the eigenvector on the spares
  have step1 : (Gate.two S1 S2 (eV U) : CG ι).mat noOrc *ᵥ ψ =
      fun f => e0 U (f ∘ sp) * ψb f := by
    funext f
    rw [two_apply S1 S2 h.S12, ← hsp, Finset.sum_eq_single 0]
    · rfl
    · intro y _ hy
      rw [hψψ, if_neg, mul_zero]
      rw [ext'_comp spinj]
      exact hy
    · simp
  -- the controlled swap
  set sw : Bits ι → Bits ι := fun f =>
    if f F = 0 then ext' cw (f ∘ sp) (ext' sp (f ∘ cw) f) else f with hsw
  have hval := swBlk_valid h hc h1F h2F h11 h12 h21 h22
  have swfold : ∀ f, (swBlk F c1 c2 S1 S2).foldr (fun o b => o.act b) f = sw f := by
    intro f
    have e : (swBlk F c1 c2 S1 S2).foldr (fun o b => o.act b) f =
        (COp.x F).act ((cswap F c1 S1).foldr (fun o b => o.act b)
          ((cswap F c2 S2).foldr (fun o b => o.act b) ((COp.x F).act f))) := rfl
    have csw : ∀ (c s : ι), c ≠ s → F ≠ s → F ≠ c → ∀ g : Bits ι,
        (cswap F c s).foldr (fun o b => o.act b) g =
          if g F = 1 then Function.update (Function.update g c (g s)) s (g c) else g := by
      intro c s hcs hFs hFc g
      have two : ∀ a : ZMod 2, a + a = 0 := fun a => CharTwo.add_self_eq_zero a
      show (COp.cnot s c).act ((COp.toff F c s).act ((COp.cnot s c).act g)) = _
      funext i
      simp only [COp.act, COp.target, COp.val, Function.update_apply, if_neg hcs, if_neg hcs.symm,
        if_neg hFs, if_neg hFc, if_true]
      have u1 : Function.update (Function.update g c (g s)) s (g c) c = g s := by
        rw [Function.update_of_ne hcs, Function.update_self]
      have u2 : Function.update (Function.update g c (g s)) s (g c) s = g c := by
        rw [Function.update_self]
      have u3 : ∀ j, j ≠ c → j ≠ s →
          Function.update (Function.update g c (g s)) s (g c) j = g j := fun j a b => by
        rw [Function.update_of_ne b, Function.update_of_ne a]
      have k1 : ∀ a b : ZMod 2, a + b + (b + 1 * (a + b)) = b := by decide
      have k2 : ∀ a b : ZMod 2, b + 1 * (a + b) = a := by decide
      have k3 : ∀ a b : ZMod 2, a + b + (b + 0 * (a + b)) = a := by decide
      have k4 : ∀ a b : ZMod 2, b + 0 * (a + b) = b := by decide
      rcases z2_cases (g F) with h0 | h0
      · rw [h0, if_neg (by simp : ¬ (0 : ZMod 2) = 1)]
        by_cases ic : i = c
        · subst ic
          simp only [if_pos, if_neg hcs]
          exact k3 _ _
        · by_cases is : i = s
          · subst is
            simp only [if_neg ic, if_pos]
            exact k4 _ _
          · simp only [if_neg ic, if_neg is]
      · rw [h0, if_pos rfl]
        by_cases ic : i = c
        · subst ic
          rw [u1]
          simp only [if_pos, if_neg hcs]
          exact k1 _ _
        · by_cases is : i = s
          · subst is
            rw [u2]
            simp only [if_neg ic, if_pos]
            exact k2 _ _
          · rw [u3 i ic is]
            simp only [if_neg ic, if_neg is]
    rw [e, csw c2 S2 h22 h.F2 h2F.symm, csw c1 S1 h11 h.F1 h1F.symm]
    have xact : ∀ g : Bits ι, (COp.x F).act g = Function.update g F (g F + 1) := fun g => rfl
    simp only [xact]
    rcases z2_cases (f F) with h0 | h0
    · have e1 : Function.update f F (f F + 1) F = 1 := by
        rw [Function.update_self, h0, zero_add]
      rw [if_pos e1]
      have e2 : Function.update (Function.update (Function.update f F (f F + 1)) c2
          (Function.update f F (f F + 1) S2)) S2 (Function.update f F (f F + 1) c2) F = 1 := by
        rw [Function.update_of_ne h.F2, Function.update_of_ne h2F.symm, e1]
      rw [if_pos e2]
      simp only [hsw, if_pos h0]
      funext i
      by_cases iF : i = F
      · subst iF
        rw [Function.update_self, Function.update_of_ne h.F1, Function.update_of_ne h1F.symm,
          e2, hFcw, hFsp, h0]
        decide
      rw [Function.update_of_ne iF]
      by_cases i1 : i = S1
      · subst i1
        rw [Function.update_self, ext'_pair_off h11.symm h21.symm, ext'_pair_0 h.S12,
          Function.update_of_ne h12, Function.update_of_ne hc, Function.update_of_ne h1F]
        rfl
      by_cases j1 : i = c1
      · subst j1
        rw [Function.update_of_ne i1, Function.update_self, ext'_pair_0 hc,
          Function.update_of_ne h.S12, Function.update_of_ne h21.symm,
          Function.update_of_ne h.F1.symm]
        rfl
      rw [Function.update_of_ne i1, Function.update_of_ne j1]
      by_cases i2 : i = S2
      · subst i2
        rw [Function.update_self, ext'_pair_off h12.symm h22.symm, ext'_pair_1 h.S12,
          Function.update_of_ne h2F]
        rfl
      by_cases j2 : i = c2
      · subst j2
        rw [Function.update_of_ne i2, Function.update_self, ext'_pair_1 hc,
          Function.update_of_ne h.F2.symm]
        rfl
      rw [Function.update_of_ne i2, Function.update_of_ne j2, Function.update_of_ne iF,
        ext'_pair_off j1 j2, ext'_pair_off i1 i2]
    · have e1 : Function.update f F (f F + 1) F = 0 := by
        rw [Function.update_self, h0]
        decide
      have e1' : ¬ Function.update f F (f F + 1) F = 1 := by rw [e1]; simp
      rw [if_neg e1', if_neg e1']
      simp only [hsw, h0, if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      rw [Function.update_self, Function.update_idem]
      have : (1 : ZMod 2) + 1 + 1 = 1 := by decide
      rw [this, ← h0, Function.update_eq_self]
  have hswrun : ∀ χ : Bits ι → ℂ, cm (gatesOf (swBlk F c1 c2 S1 S2)) *ᵥ χ = fun f => χ (sw f) := by
    intro χ
    rw [cm_gatesOf _ hval]
    funext f
    rw [swfold]
  -- assemble
  have hlist : ctrlG F S1 S2 (.two c1 c2 U) =
      [.two S1 S2 (eV U)] ++ gatesOf (swBlk F c1 c2 S1 S2) ++ [.two c1 c2 U] ++
        gatesOf (swBlk F c1 c2 S1 S2) ++ [.one F (uPh U)] ++ [.two S1 S2 (eV U)⁻¹] := by
    simp [ctrlG]
  rw [hlist]
  simp only [cm_mulVec_append, cm_one]
  rw [step1]
  set ψ2 : Bits ι → ℂ := fun f => e0 U (sw f ∘ sp) * ψb (sw f) with hψ2
  have e12 : cm (gatesOf (swBlk F c1 c2 S1 S2)) *ᵥ (fun f => e0 U (f ∘ sp) * ψb f) = ψ2 :=
    hswrun _
  rw [e12]
  set Uψ : Bits ι → ℂ := fun f => ∑ z : B2, (U : Matrix B2 B2 ℂ) (f ∘ cw) z * ψb (ext' cw z f)
    with hUψ
  have h4 : cm (gatesOf (swBlk F c1 c2 S1 S2)) *ᵥ
        ((Gate.two c1 c2 U : CG ι).mat noOrc *ᵥ ψ2) =
      fun f => e0 U (f ∘ sp) * (if f F = 1 then Uψ f else eL U * ψb f) := by
    rw [hswrun]
    funext f
    rw [two_apply c1 c2 hc, ← hcw]
    rcases z2_cases (f F) with h0 | h0
    · have hF0 : ¬ f F = 1 := by rw [h0]; simp
      rw [if_neg hF0]
      set g := sw f with hg
      have hg' : g = ext' cw (f ∘ sp) (ext' sp (f ∘ cw) f) := by simp only [hg, hsw, if_pos h0]
      have gcw : g ∘ cw = f ∘ sp := by rw [hg', ext'_comp cwinj]
      have key : ∀ z : B2, ψ2 (ext' cw z g) = e0 U z * ψb f := by
        intro z
        have hF : ext' cw z g F = 0 := by rw [hFcw, hg', hFcw, hFsp, h0]
        have e1 : sw (ext' cw z g) = ext' sp z f := by
          have a : ext' cw z g ∘ sp = f ∘ cw := by
            rw [sp_cw, hg', sp_cw, ext'_comp spinj]
          have b : ext' cw z g ∘ cw = z := ext'_comp cwinj _ _
          simp only [hsw, if_pos hF, a, b]
          rw [hg']
          funext i
          by_cases j : ∃ j, cw j = i
          · obtain ⟨j, rfl⟩ := j
            rw [ext'_at cwinj]
            exact (congrFun (cw_sp z f) j).symm
          have j' : ∀ k, cw k ≠ i := fun k e => j ⟨k, e⟩
          rw [ext'_off _ _ _ _ j']
          by_cases s : ∃ k, sp k = i
          · obtain ⟨k, rfl⟩ := s
            rw [ext'_at spinj, ext'_at spinj]
          have s' : ∀ k, sp k ≠ i := fun k e => s ⟨k, e⟩
          rw [ext'_off _ _ _ _ s', ext'_off _ _ _ _ j', ext'_off _ _ _ _ j',
            ext'_off _ _ _ _ s', ext'_off _ _ _ _ s']
        simp only [hψ2, e1, ext'_comp spinj, ψb_sp]
      rw [gcw]
      simp_rw [key]
      have eig := congrFun (e0_eig U) (f ∘ sp)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at eig
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, eig]
      ring
    · have hsf : sw f = f := by
        simp only [hsw, h0, if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      rw [hsf, if_pos h0]
      have key : ∀ z : B2, ψ2 (ext' cw z f) = e0 U (f ∘ sp) * ψb (ext' cw z f) := by
        intro z
        have hF : ext' cw z f F = 1 := by rw [hFcw, h0]
        have : sw (ext' cw z f) = ext' cw z f := by
          simp only [hsw, hF, if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)]
        simp only [hψ2, this, sp_cw]
      simp_rw [key]
      rw [hUψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
  rw [h4]
  have h5 : (Gate.one F (uPh U) : CG ι).mat noOrc *ᵥ
        (fun f => e0 U (f ∘ sp) * (if f F = 1 then Uψ f else eL U * ψb f)) =
      fun f => e0 U (f ∘ sp) * (if f F = 1 then Uψ f else ψb f) := by
    funext f
    show (onWires (fun _ : Fin 1 => F) (oneMat (phM (eL U))) *ᵥ _) f = _
    rw [one_mulVec_apply, Finset.sum_eq_single (f F)]
    · rw [Function.update_eq_self]
      rcases z2_cases (f F) with h0 | h0
      · have : ¬ f F = 1 := by rw [h0]; simp
        rw [if_neg this, if_neg this]
        simp only [phM, diagonal_apply_eq, if_pos h0]
        linear_combination e0 U (f ∘ sp) * ψb f * eL_unit U
      · rw [if_pos h0, if_pos h0]
        simp [phM, h0]
    · intro a _ ha
      rw [phM, diagonal_apply_ne _ ha.symm, zero_mul]
    · simp
  rw [h5]
  set R : Bits ι → ℂ := fun f => if f F = 1 then Uψ f else ψb f with hR
  have hRsp : ∀ (y : B2) (f : Bits ι), R (ext' sp y f) = R f := by
    intro y f
    have a : Uψ (ext' sp y f) = Uψ f := by
      simp only [hUψ, cw_sp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← swap_sp_cw, ψb_sp]
    simp only [hR, hFsp, a, ψb_sp]
  have hV : (((eV U)⁻¹ : Matrix.unitaryGroup B2 ℂ) : Matrix B2 B2 ℂ) *ᵥ e0 U = Pi.single 0 1 := by
    have hv := Matrix.mem_unitaryGroup_iff'.1 (eV U).2
    have e1 : (((eV U)⁻¹ : Matrix.unitaryGroup B2 ℂ) : Matrix B2 B2 ℂ) =
        star (eV U : Matrix B2 B2 ℂ) := rfl
    have e2 : e0 U = (eV U : Matrix B2 B2 ℂ) *ᵥ Pi.single 0 1 := by
      funext x
      rw [mulVec_single_one]
      rfl
    rw [e1, e2, mulVec_mulVec, hv, one_mulVec]
  have h6 : (Gate.two S1 S2 (eV U)⁻¹ : CG ι).mat noOrc *ᵥ (fun f => e0 U (f ∘ sp) * R f) =
      fun f => if f ∘ sp = 0 then R f else 0 := by
    funext f
    rw [two_apply S1 S2 h.S12, ← hsp]
    simp_rw [ext'_comp spinj, hRsp, ← mul_assoc]
    rw [← Finset.sum_mul]
    have := congrFun hV (f ∘ sp)
    simp only [mulVec, dotProduct] at this
    rw [this, Pi.single_apply]
    split_ifs <;> simp
  rw [h6]
  funext f
  have hU : ((Gate.two c1 c2 U : CG ι).mat noOrc *ᵥ ψ) f = if f ∘ sp = 0 then Uψ f else 0 := by
    rw [two_apply c1 c2 hc, ← hcw]
    have : ∀ z : B2, ψ (ext' cw z f) = if f ∘ sp = 0 then ψb (ext' cw z f) else 0 := by
      intro z
      rw [hψψ, sp_cw]
    simp_rw [this]
    split_ifs
    · rfl
    · simp
  rw [hU, hψψ f]
  simp only [hR]
  split_ifs <;> rfl

lemma gate_ctrl_apply (h : Anc F S1 S2) (g : CG ι) (hg : Free F S1 S2 g) (ψ : Bits ι → ℂ)
    (hψ : Clean S1 S2 ψ) :
    cm (ctrlG F S1 S2 g) *ᵥ ψ = fun f => if f F = 1 then (g.mat noOrc *ᵥ ψ) f else ψ f := by
  obtain ⟨hw, hF, h1, h2⟩ := hg
  cases g with
  | one c U =>
    have hFc : F ≠ c := fun e => hF e
    funext f
    show (cm [Gate.two F c (uCtl (m1 U) (m1_unitary U))] *ᵥ ψ) f = _
    rw [cm_one, COp.ctl2_apply F c hFc]
    have e : ((Gate.one c U : CG ι).mat noOrc *ᵥ ψ) f =
        ∑ a, m1 U (f c) a * ψ (Function.update f c a) := by
      show (onWires (fun _ : Fin 1 => c) (U : Matrix B1 B1 ℂ) *ᵥ ψ) f = _
      rw [← oneMat_m1 U, one_mulVec_apply]
    unfold ctl
    split_ifs with h0
    · rw [e]
    · rw [Finset.sum_eq_single (f c)]
      · rw [Function.update_eq_self, one_apply_eq, one_mul]
      · intro a _ ha
        rw [one_apply_ne ha.symm, zero_mul]
      · simp
  | two c1 c2 U =>
    exact two_ctrl_apply h c1 c2 hw
      (fun e => hF (Or.inl e.symm)) (fun e => hF (Or.inr e.symm))
      (fun e => h1 (Or.inl e.symm)) (fun e => h2 (Or.inl e.symm))
      (fun e => h1 (Or.inr e.symm)) (fun e => h2 (Or.inr e.symm)) U ψ hψ
  | query k _ _ => exact k.elim

/-- A matrix supported on agreement at `w` passes through a condition on wire `w`. -/
lemma loc_cond {M : Matrix (Bits ι) (Bits ι) ℂ} {w : ι} (hM : ∀ f g, M f g ≠ 0 → f w = g w)
    (P : ZMod 2 → Prop) [DecidablePred P] (χ : Bits ι → ℂ) (f : Bits ι) :
    (M *ᵥ fun g => if P (g w) then χ g else 0) f = if P (f w) then (M *ᵥ χ) f else 0 := by
  unfold mulVec dotProduct
  split_ifs with hP
  · refine Finset.sum_congr rfl fun g _ => ?_
    show M f g * (if P (g w) then χ g else 0) = M f g * χ g
    by_cases h0 : M f g = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [← hM f g h0, if_pos hP]
  · refine Finset.sum_eq_zero fun g _ => ?_
    show M f g * (if P (g w) then χ g else 0) = 0
    by_cases h0 : M f g = 0
    · rw [h0, zero_mul]
    · rw [← hM f g h0, if_neg hP, mul_zero]

lemma gate_keeps (g : CG ι) (w : ι) (hw : ¬ g.Touches w) :
    ∀ f f', g.mat noOrc f f' ≠ 0 → f w = f' w :=
  fun f f' h => (Q713BCore.gate_loc noOrc g).supp f f' h w hw

lemma circ_keeps (C : List (CG ι)) (w : ι) (hw : ∀ g ∈ C, ¬ g.Touches w) :
    ∀ f f', cm C f f' ≠ 0 → f w = f' w := by
  induction C with
  | nil =>
    intro f f' h
    have e : cm ([] : List (CG ι)) = 1 := rfl
    rw [e] at h
    by_contra hc
    exact h (one_apply_ne fun e => hc (by rw [e]))
  | cons g C ih =>
    intro f f' h
    unfold cm at h
    rw [circMat_cons, mul_apply] at h
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) f m (left_ne_zero_of_mul hm)
    have h2 := gate_keeps g w (hw g (by simp)) m f' (right_ne_zero_of_mul hm)
    exact h1.trans h2

lemma clean_of_keeps {M : Matrix (Bits ι) (Bits ι) ℂ}
    (h1 : ∀ f g, M f g ≠ 0 → f S1 = g S1) (h2 : ∀ f g, M f g ≠ 0 → f S2 = g S2)
    (ψ : Bits ι → ℂ) (hψ : Clean S1 S2 ψ) : Clean S1 S2 (M *ᵥ ψ) := by
  intro f hf
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have hM := left_ne_zero_of_mul hg
  have := hψ g (right_ne_zero_of_mul hg)
  exact ⟨(h1 f g hM).trans this.1, (h2 f g hM).trans this.2⟩

lemma circ_ctrl_apply (h : Anc F S1 S2) (C : List (CG ι)) (hC : ∀ g ∈ C, Free F S1 S2 g)
    (ψ : Bits ι → ℂ) (hψ : Clean S1 S2 ψ) :
    cm (C.flatMap (ctrlG F S1 S2)) *ᵥ ψ = fun f => if f F = 1 then (cm C *ᵥ ψ) f else ψ f := by
  induction C generalizing ψ with
  | nil =>
    funext f
    have e : cm ([] : List (CG ι)) = 1 := rfl
    rw [List.flatMap_nil, e, one_mulVec]
    split_ifs <;> rfl
  | cons g C ih =>
    have hg := hC g (by simp)
    have hC' : ∀ g ∈ C, Free F S1 S2 g := fun x hx => hC x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, cm_mulVec_append, gate_ctrl_apply h g hg ψ hψ]
    set ψ1 : Bits ι → ℂ := fun f => if f F = 1 then (g.mat noOrc *ᵥ ψ) f else ψ f with hψ1
    have hk1 := gate_keeps g S1 hg.2.2.1
    have hk2 := gate_keeps g S2 hg.2.2.2
    have hgψ : Clean S1 S2 (g.mat noOrc *ᵥ ψ) := clean_of_keeps hk1 hk2 ψ hψ
    have hψ1c : Clean S1 S2 ψ1 := by
      intro f hf
      simp only [hψ1] at hf
      split_ifs at hf
      · exact hgψ f hf
      · exact hψ f hf
    rw [ih hC' ψ1 hψ1c]
    funext f
    have e : cm (g :: C) = cm C * g.mat noOrc := circMat_cons noOrc g C
    rw [e, ← mulVec_mulVec]
    have hCF := circ_keeps C F (fun x hx => (hC' x hx).2.1)
    split_ifs with h0
    · have a : (cm C *ᵥ fun f => if f F = 1 then ψ1 f else 0) f = (cm C *ᵥ ψ1) f := by
        rw [loc_cond hCF (fun z => z = 1), if_pos h0]
      have b : (fun f => if f F = 1 then ψ1 f else 0) =
          fun f => if f F = 1 then (g.mat noOrc *ᵥ ψ) f else 0 := by
        funext x
        simp only [hψ1]
        split_ifs <;> rfl
      rw [← a, b, loc_cond hCF (fun z => z = 1), if_pos h0]
    · simp only [hψ1, if_neg h0]

lemma ctrlOn_apply (h : Anc F S1 S2) (v : ZMod 2) (C : List (CG ι))
    (hC : ∀ g ∈ C, Free F S1 S2 g) (ψ : Bits ι → ℂ) (hψ : Clean S1 S2 ψ) :
    cm (ctrlOn v F S1 S2 C) *ᵥ ψ = fun f => if f F = v then (cm C *ᵥ ψ) f else ψ f := by
  unfold ctrlOn
  split_ifs with hv
  · rw [circ_ctrl_apply h C hC ψ hψ, hv]
  · have hv0 : v = 0 := by
      rcases z2_cases v with a | a
      · exact a
      · exact absurd a hv
    subst hv0
    rw [cm_mulVec_append, cm_mulVec_append, cm_one]
    set X : Matrix (Bits ι) (Bits ι) ℂ := (Gate.one F uX : CG ι).mat noOrc with hX
    have xap : ∀ (χ : Bits ι → ℂ) (f : Bits ι),
        (X *ᵥ χ) f = χ (Function.update f F (f F + 1)) := fun χ f => x_apply F χ f
    have hXc : Clean S1 S2 (X *ᵥ ψ) := by
      intro f hf
      rw [xap] at hf
      have := hψ _ hf
      rwa [Function.update_of_ne h.F1.symm, Function.update_of_ne h.F2.symm] at this
    rw [circ_ctrl_apply h C hC _ hXc]
    funext f
    rw [xap]
    have two : f F + 1 + 1 = f F := by
      rw [add_assoc]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, add_zero]
    have uu : Function.update (Function.update f F (f F + 1)) F
        (Function.update f F (f F + 1) F + 1) = f := by
      rw [Function.update_self, Function.update_idem, two, Function.update_eq_self]
    rcases z2_cases (f F) with h0 | h0
    · have e1 : Function.update f F (f F + 1) F = 1 := by
        rw [Function.update_self, h0, zero_add]
      rw [if_pos e1, if_pos h0]
      -- `X C X ψ = C ψ` since `C` does not touch the flag
      have hCF := circ_keeps C F (fun x hx => (hC x hx).2.1)
      have comm : cm C * X = X * cm C := by
        have loc : ∀ L : List (CG ι), (∀ g ∈ L, Free F S1 S2 g) → Commute (cm L) X := by
          intro L hL
          induction L with
          | nil => exact Commute.one_left _
          | cons g L ih =>
            have e : cm (g :: L) = cm L * g.mat noOrc := circMat_cons noOrc g L
            rw [e]
            refine Commute.mul_left (ih fun x hx => hL x (List.mem_cons_of_mem _ hx)) ?_
            refine Q713BCore.Loc.commute (Q713BCore.gate_loc noOrc g)
              (Q713BCore.gate_loc noOrc (Gate.one F uX : CG ι)) ?_
            intro i hi hiF
            have : i = F := hiF
            subst this
            exact (hL g (by simp)).2.1 hi
        exact (loc C hC).eq
      have e2 : (cm C *ᵥ (X *ᵥ ψ)) (Function.update f F (f F + 1)) =
          (X *ᵥ (cm C *ᵥ (X *ᵥ ψ))) f := (xap _ f).symm
      have XX : X *ᵥ (X *ᵥ ψ) = ψ := by
        funext g
        rw [xap, xap]
        have two' : g F + 1 + 1 = g F := by
          rw [add_assoc]
          have : (1 : ZMod 2) + 1 = 0 := by decide
          rw [this, add_zero]
        rw [Function.update_self, Function.update_idem, two', Function.update_eq_self]
      rw [e2, mulVec_mulVec, ← comm, ← mulVec_mulVec, XX]
    · have e1 : ¬ Function.update f F (f F + 1) F = 1 := by
        rw [Function.update_self, h0]
        decide
      have e2 : ¬ f F = 0 := by rw [h0]; simp
      rw [if_neg e1, if_neg e2, xap, uu]

end sem

end QubitTracking.Dev.Q713L
end

section
/-! The extractor of Theorem 7.9, built from the standard-basis and Hadamard-basis extractors. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-- The diagonal gate `Z`. -/
noncomputable def Zm : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.diagonal fun a => sgn a

lemma sgn_conj (z : ZMod 2) : star (sgn z) = sgn z := by
  simp [sgn]

lemma Zm_unitary : Zmᴴ * Zm = 1 := by
  unfold Zm
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, sgn_conj]
  rcases z2_cases a with rfl | rfl <;> simp [sgn_zero, sgn_one]

noncomputable def uCZ : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := uCtl Zm Zm_unitary

section steps

variable {ι : Type}

noncomputable def invG : CG ι → CG ι
  | .one c U => .one c U⁻¹
  | .two c1 c2 U => .two c1 c2 U⁻¹
  | .query k _ _ => k.elim

variable {k K : ℕ}

noncomputable def invS : ExtStep k → ExtStep k
  | .gate g => .gate (invG g)
  | .call θ inv c => .call θ (!inv) c

noncomputable def invProg (L : List (ExtStep k)) : List (ExtStep k) := L.reverse.map invS

def liftS (ι' : Fin k → Fin K) (θ0 : ZMod 2) : ExtStep k → ExtStep K
  | .gate g => .gate (g.map ι')
  | .call _ inv c => .call θ0 inv (c.map ι')

end steps

section ext

variable {n m : ℕ} (ES EH : BBExt n n m m n)

abbrev B0 : Type := (Fin ES.k ⊕ Fin EH.k) ⊕ Fin 3
abbrev AX : Type := B0 ES EH ⊕ (Fin n ⊕ Fin n)

noncomputable def KK : ℕ := Fintype.card (AX ES EH)
noncomputable def en : AX ES EH ≃ Fin (KK ES EH) := Fintype.equivFin _

noncomputable def iS (j : Fin ES.k) : Fin (KK ES EH) := en ES EH (.inl (.inl (.inl j)))
noncomputable def iH (j : Fin EH.k) : Fin (KK ES EH) := en ES EH (.inl (.inl (.inr j)))
noncomputable def fl (t : Fin 3) : Fin (KK ES EH) := en ES EH (.inl (.inr t))
noncomputable def ca (i : Fin n) : Fin (KK ES EH) := en ES EH (.inr (.inl i))
noncomputable def cb (i : Fin n) : Fin (KK ES EH) := en ES EH (.inr (.inr i))

lemma iS_inj : Function.Injective (iS ES EH) := fun a b h => by
  simpa [iS] using h
lemma iH_inj : Function.Injective (iH ES EH) := fun a b h => by
  simpa [iH] using h
lemma ca_inj : Function.Injective (ca ES EH) := fun a b h => by
  simpa [ca] using h
lemma cb_inj : Function.Injective (cb ES EH) := fun a b h => by
  simpa [cb] using h
lemma fl_inj : Function.Injective (fl ES EH) := fun a b h => by
  simpa [fl] using h

lemma iS_ne_iH (a : Fin ES.k) (b : Fin EH.k) : iS ES EH a ≠ iH ES EH b := by simp [iS, iH]
lemma iS_ne_fl (a : Fin ES.k) (t : Fin 3) : iS ES EH a ≠ fl ES EH t := by simp [iS, fl]
lemma iH_ne_fl (a : Fin EH.k) (t : Fin 3) : iH ES EH a ≠ fl ES EH t := by simp [iH, fl]
lemma iS_ne_ca (a : Fin ES.k) (i : Fin n) : iS ES EH a ≠ ca ES EH i := by simp [iS, ca]
lemma iS_ne_cb (a : Fin ES.k) (i : Fin n) : iS ES EH a ≠ cb ES EH i := by simp [iS, cb]
lemma iH_ne_ca (a : Fin EH.k) (i : Fin n) : iH ES EH a ≠ ca ES EH i := by simp [iH, ca]
lemma iH_ne_cb (a : Fin EH.k) (i : Fin n) : iH ES EH a ≠ cb ES EH i := by simp [iH, cb]
lemma ca_ne_cb (i j : Fin n) : ca ES EH i ≠ cb ES EH j := by simp [ca, cb]

/-- The query-answering circuit of one of the two extractors, on the new wires. -/
noncomputable def part {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) {a b : ℕ}
    (L : List (CG (Fin a ⊕ Fin b ⊕ Fin k))) : List (CG (Fin a ⊕ Fin b ⊕ Fin (KK ES EH))) :=
  L.map (Gate.map (Sum.map id (Sum.map id ι')))

noncomputable def implC (o : GOrc) :
    List (CG (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin (KK ES EH))) :=
  ctrlOn 0 (.inr (.inr (fl ES EH 0))) (.inr (.inr (fl ES EH 1))) (.inr (.inr (fl ES EH 2)))
      (part ES EH (iS ES EH) (ES.impl o)) ++
    ctrlOn 1 (.inr (.inr (fl ES EH 0))) (.inr (.inr (fl ES EH 1))) (.inr (.inr (fl ES EH 2)))
      (part ES EH (iH ES EH) (EH.impl o))

noncomputable def copyOps : List (COp (Fin (KK ES EH))) :=
  (Finset.univ : Finset (SK (n + n + n))).toList.map fun s =>
    .cnot (iS ES EH (ES.skW s)) (iH ES EH (EH.skW s))

noncomputable def hLay (w : Fin n → Fin (KK ES EH)) : List (CG (Fin (KK ES EH))) :=
  (List.finRange n).map fun i => .one (w i) uH

noncomputable def czLay (c t : Fin n → Fin (KK ES EH)) : List (CG (Fin (KK ES EH))) :=
  (List.finRange n).map fun i => .two (c i) (t i) uCZ

noncomputable def cnOps : List (COp (Fin (KK ES EH))) :=
  (List.finRange n).map fun i => .cnot (cb ES EH i) (ca ES EH i)

noncomputable def outS (i : Fin n) : Fin (KK ES EH) := iS ES EH (ES.out i)
noncomputable def outH (i : Fin n) : Fin (KK ES EH) := iH ES EH (EH.out i)

noncomputable def xF : CG (Fin (KK ES EH)) := .one (fl ES EH 0) uX

noncomputable def gl (L : List (CG (Fin (KK ES EH)))) : List (ExtStep (KK ES EH)) :=
  L.map .gate

noncomputable def progS : List (ExtStep (KK ES EH)) :=
  ES.prog.map (liftS (iS ES EH) 0) ++ gl ES EH (czLay ES EH (cb ES EH) (outS ES EH)) ++
    (invProg ES.prog).map (liftS (iS ES EH) 0)

noncomputable def progH : List (ExtStep (KK ES EH)) :=
  gl ES EH [xF ES EH] ++ EH.prog.map (liftS (iH ES EH) 1) ++
    gl ES EH (czLay ES EH (ca ES EH) (outH ES EH)) ++
    (invProg EH.prog).map (liftS (iH ES EH) 1) ++ gl ES EH [xF ES EH]

noncomputable def progC : List (ExtStep (KK ES EH)) :=
  gl ES EH (gatesOf (copyOps ES EH)) ++ gl ES EH (hLay ES EH (ca ES EH)) ++
    gl ES EH (hLay ES EH (cb ES EH)) ++ progS ES EH ++ progH ES EH ++
    gl ES EH (hLay ES EH (cb ES EH)) ++ gl ES EH (gatesOf (cnOps ES EH))

@[reducible] noncomputable def extC : BBExt n n m m n where
  k := KK ES EH
  skW := fun s => iS ES EH (ES.skW s)
  out := cb ES EH
  impl := implC ES EH
  prog := progC ES EH

/-! ### validity and cost -/

variable {ES EH}

lemma part_free {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (hι : Function.Injective ι')
    (hfl : ∀ a t, ι' a ≠ fl ES EH t) {a b : ℕ} (L : List (CG (Fin a ⊕ Fin b ⊕ Fin k)))
    (hL : ∀ g ∈ L, g.WellFormed) :
    ∀ g ∈ part ES EH ι' L, Free (.inr (.inr (fl ES EH 0))) (.inr (.inr (fl ES EH 1)))
      (.inr (.inr (fl ES EH 2))) g := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have hinj : Function.Injective (Sum.map id (Sum.map id ι') :
      Fin a ⊕ Fin b ⊕ Fin k → Fin a ⊕ Fin b ⊕ Fin (KK ES EH)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2 ⟨Function.injective_id, hι⟩⟩
  have nt : ∀ t : Fin 3, ¬ (g'.map (Sum.map id (Sum.map id ι'))).Touches
      (.inr (.inr (fl ES EH t))) := by
    intro t ht
    obtain ⟨w, hw⟩ := map_touches _ _ _ ht
    rcases w with w | w | w
    · exact Sum.inl_ne_inr hw
    · exact Sum.inl_ne_inr (Sum.inr_injective hw)
    · exact hfl w t (Sum.inr_injective (Sum.inr_injective hw))
  exact ⟨wf_map _ hinj g' (hL g' hg'), nt 0, nt 1, nt 2⟩

lemma anc_impl (a b : ℕ) : Anc (ι := Fin a ⊕ Fin b ⊕ Fin (KK ES EH))
    (.inr (.inr (fl ES EH 0))) (.inr (.inr (fl ES EH 1))) (.inr (.inr (fl ES EH 2))) := by
  have h : ∀ s t : Fin 3, s ≠ t → (Sum.inr (Sum.inr (fl ES EH s)) :
      Fin a ⊕ Fin b ⊕ Fin (KK ES EH)) ≠ Sum.inr (Sum.inr (fl ES EH t)) := fun s t hst e =>
    hst (fl_inj ES EH (Sum.inr_injective (Sum.inr_injective e)))
  exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩

lemma implC_wf (hS : ES.Valid) (hH : EH.Valid) (o : GOrc) :
    ∀ g ∈ implC ES EH o, g.WellFormed := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact ctrlOn_wf (anc_impl _ _) 0 _
      (part_free _ (iS_inj ES EH) (iS_ne_fl ES EH) _ (hS.impl_wf o)) g hg
  · exact ctrlOn_wf (anc_impl _ _) 1 _
      (part_free _ (iH_inj ES EH) (iH_ne_fl ES EH) _ (hH.impl_wf o)) g hg

lemma invG_wf {ι : Type} (g : CG ι) (h : g.WellFormed) : (invG g).WellFormed := by
  cases g with
  | one => trivial
  | two => exact h
  | query k _ _ => exact k.elim

lemma mem_invProg {k : ℕ} (L : List (ExtStep k)) (s : ExtStep k) (h : s ∈ invProg L) :
    ∃ s' ∈ L, s = invS s' := by
  obtain ⟨s', hs', e⟩ := List.mem_map.1 h
  exact ⟨s', List.mem_reverse.1 hs', e.symm⟩

lemma lifted_wf {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (hι : Function.Injective ι') (θ0 : ZMod 2)
    (L : List (ExtStep k)) (hL : ∀ g, ExtStep.gate g ∈ L → g.WellFormed)
    (g : CG (Fin (KK ES EH))) :
    (ExtStep.gate g ∈ L.map (liftS ι' θ0) → g.WellFormed) ∧
      (ExtStep.gate g ∈ (invProg L).map (liftS ι' θ0) → g.WellFormed) := by
  constructor
  · intro h
    obtain ⟨s, hs, e⟩ := List.mem_map.1 h
    cases s with
    | gate g' =>
      cases e
      exact wf_map _ hι g' (hL g' hs)
    | call θ inv c => cases e
  · intro h
    obtain ⟨s, hs, e⟩ := List.mem_map.1 h
    obtain ⟨s', hs', rfl⟩ := mem_invProg _ _ hs
    cases s' with
    | gate g' =>
      cases e
      exact wf_map _ hι _ (invG_wf g' (hL g' hs'))
    | call θ inv c => cases e

lemma copy_valid : ∀ o ∈ copyOps ES EH, o.Valid := by
  intro o ho
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 ho
  exact fun e => iS_ne_iH ES EH _ _ e.symm

lemma cn_valid : ∀ o ∈ cnOps ES EH, o.Valid := by
  intro o ho
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 ho
  exact fun e => ca_ne_cb ES EH _ _ e

lemma gatesOf_wf {ι : Type} [DecidableEq ι] (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) :
    ∀ g ∈ gatesOf L, g.WellFormed := by
  intro g hg
  obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.1 hg
  exact COp.wf_gates o (h o ho) g hgo

lemma mem_gl (L : List (CG (Fin (KK ES EH)))) (g : CG (Fin (KK ES EH)))
    (h : ExtStep.gate g ∈ gl ES EH L) : g ∈ L := by
  obtain ⟨g', hg', e⟩ := List.mem_map.1 h
  cases e
  exact hg'

lemma call_not_gl (L : List (CG (Fin (KK ES EH)))) (θ : ZMod 2) (inv : Bool)
    (c : Option (Fin (KK ES EH))) : ExtStep.call θ inv c ∉ gl ES EH L := by
  intro h
  obtain ⟨g', _, e⟩ := List.mem_map.1 h
  cases e

lemma prog_gates_wf (hS : ES.Valid) (hH : EH.Valid) (g : CG (Fin (KK ES EH)))
    (hg : ExtStep.gate g ∈ progC ES EH) : g.WellFormed := by
  have hh : ∀ (w : Fin n → Fin (KK ES EH)), ∀ g ∈ hLay ES EH w, g.WellFormed := by
    intro w g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    trivial
  have hcz : ∀ (c t : Fin n → Fin (KK ES EH)), (∀ i, c i ≠ t i) →
      ∀ g ∈ czLay ES EH c t, g.WellFormed := by
    intro c t h g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    exact h i
  have hx : ∀ g ∈ [xF ES EH], g.WellFormed := by
    intro g hg
    rw [List.mem_singleton.1 hg]
    trivial
  have hczS := hcz (cb ES EH) (outS ES EH) (fun i => (iS_ne_cb ES EH _ _).symm)
  have hczH := hcz (ca ES EH) (outH ES EH) (fun i => (iH_ne_ca ES EH _ _).symm)
  have hLS := lifted_wf (ES := ES) (EH := EH) _ (iS_inj ES EH) 0 ES.prog hS.prog_wf g
  have hLH := lifted_wf (ES := ES) (EH := EH) _ (iH_inj ES EH) 1 EH.prog hH.prog_wf g
  simp only [progC, progS, progH, List.mem_append] at hg
  rcases hg with ((((((h | h) | h) | ((h | h) | h)) | ((((h | h) | h) | h) | h)) | h) | h)
  · exact gatesOf_wf _ copy_valid g (mem_gl _ _ h)
  · exact hh _ g (mem_gl _ _ h)
  · exact hh _ g (mem_gl _ _ h)
  · exact hLS.1 h
  · exact hczS g (mem_gl _ _ h)
  · exact hLS.2 h
  · exact hx g (mem_gl _ _ h)
  · exact hLH.1 h
  · exact hczH g (mem_gl _ _ h)
  · exact hLH.2 h
  · exact hx g (mem_gl _ _ h)
  · exact hh _ g (mem_gl _ _ h)
  · exact gatesOf_wf _ cn_valid g (mem_gl _ _ h)

lemma call_lifted {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (θ0 : ZMod 2) (L : List (ExtStep k))
    (θ : ZMod 2) (inv : Bool) (c : Fin (KK ES EH))
    (h : ExtStep.call θ inv (some c) ∈ L.map (liftS ι' θ0) ∨
      ExtStep.call θ inv (some c) ∈ (invProg L).map (liftS ι' θ0)) :
    ∃ θ' inv' c0, ExtStep.call θ' inv' (some c0) ∈ L ∧ c = ι' c0 := by
  have key : ∀ (s : ExtStep k), liftS ι' θ0 s = ExtStep.call θ inv (some c) →
      ∃ θ' inv' c0, s = ExtStep.call θ' inv' (some c0) ∧ c = ι' c0 := by
    intro s e
    cases s with
    | gate g => cases e
    | call θ' inv' c' =>
      cases c' with
      | none =>
        injection e with _ _ h3
        cases h3
      | some c0 =>
        simp only [liftS, ExtStep.call.injEq, Option.map_some, Option.some.injEq] at e
        exact ⟨θ', inv', c0, rfl, e.2.2.symm⟩
  rcases h with h | h
  · obtain ⟨s, hs, e⟩ := List.mem_map.1 h
    obtain ⟨θ', inv', c0, rfl, hc⟩ := key s e
    exact ⟨θ', inv', c0, hs, hc⟩
  · obtain ⟨s, hs, e⟩ := List.mem_map.1 h
    obtain ⟨s', hs', rfl⟩ := mem_invProg _ _ hs
    obtain ⟨θ', inv', c0, hs'', hc⟩ := key _ e
    cases s' with
    | gate g => cases hs''
    | call θ'' inv'' c'' =>
      injection hs'' with a b d
      subst d
      exact ⟨θ'', inv'', c0, hs', hc⟩

lemma part_untouched {k k' : ℕ} (ι' : Fin k → Fin (KK ES EH)) (hι : Function.Injective ι')
    {a b : ℕ} (L : List (CG (Fin a ⊕ Fin b ⊕ Fin k))) (w : Fin (KK ES EH)) (_ : k' = k)
    (hw : ∀ c0, ι' c0 = w → ∀ g ∈ L, ¬ g.Touches (.inr (.inr c0))) :
    ∀ g ∈ part ES EH ι' L, ¬ g.Touches (.inr (.inr w)) := by
  intro g hg ht
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have hinj : Function.Injective (Sum.map id (Sum.map id ι') :
      Fin a ⊕ Fin b ⊕ Fin k → Fin a ⊕ Fin b ⊕ Fin (KK ES EH)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2 ⟨Function.injective_id, hι⟩⟩
  obtain ⟨x, hx⟩ := map_touches _ _ _ ht
  rcases x with x | x | x
  · exact Sum.inl_ne_inr hx
  · exact Sum.inl_ne_inr (Sum.inr_injective hx)
  · have e : ι' x = w := Sum.inr_injective (Sum.inr_injective hx)
    refine hw x e g' hg' (touches_map_inj _ hinj g' (.inr (.inr x)) ?_)
    have : (Sum.map id (Sum.map id ι') (.inr (.inr x)) :
        Fin a ⊕ Fin b ⊕ Fin (KK ES EH)) = .inr (.inr w) := by
      rw [← e]; rfl
    rw [this]
    exact ht

lemma implC_ctrl_free (o : GOrc) (c : Fin (KK ES EH)) (hfl : ∀ t, c ≠ fl ES EH t)
    (hS : ∀ c0, iS ES EH c0 = c → ∀ g ∈ ES.impl o, ¬ g.Touches (.inr (.inr c0)))
    (hH : ∀ c0, iH ES EH c0 = c → ∀ g ∈ EH.impl o, ¬ g.Touches (.inr (.inr c0))) :
    ∀ g ∈ implC ES EH o, ¬ g.Touches (.inr (.inr c)) := by
  have ne : ∀ t, (Sum.inr (Sum.inr c) : Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕
      Fin (KK ES EH)) ≠ .inr (.inr (fl ES EH t)) := fun t e =>
    hfl t (Sum.inr_injective (Sum.inr_injective e))
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact ctrlOn_touches 0 _ _ _ _ _ (ne 0) (ne 1) (ne 2)
      (part_untouched (k' := ES.k) _ (iS_inj ES EH) _ _ rfl hS) g hg
  · exact ctrlOn_touches 1 _ _ _ _ _ (ne 0) (ne 1) (ne 2)
      (part_untouched (k' := EH.k) _ (iH_inj ES EH) _ _ rfl hH) g hg

lemma extC_valid (hS : ES.Valid) (hH : EH.Valid) : (extC ES EH).Valid := by
  refine ⟨?_, ?_, implC_wf hS hH, prog_gates_wf hS hH, ?_⟩
  · exact (iS_inj ES EH).comp hS.skW_inj
  · exact cb_inj ES EH
  · intro θ inv c hc o g hg
    have hc' : (∃ θ' inv' c0, ExtStep.call θ' inv' (some c0) ∈ ES.prog ∧ c = iS ES EH c0) ∨
        (∃ θ' inv' c0, ExtStep.call θ' inv' (some c0) ∈ EH.prog ∧ c = iH ES EH c0) := by
      simp only [progC, progS, progH, List.mem_append] at hc
      rcases hc with ((((((h | h) | h) | ((h | h) | h)) | ((((h | h) | h) | h) | h)) | h) | h)
      · exact absurd h (call_not_gl _ _ _ _)
      · exact absurd h (call_not_gl _ _ _ _)
      · exact absurd h (call_not_gl _ _ _ _)
      · exact Or.inl (call_lifted _ _ _ _ _ _ (Or.inl h))
      · exact absurd h (call_not_gl _ _ _ _)
      · exact Or.inl (call_lifted _ _ _ _ _ _ (Or.inr h))
      · exact absurd h (call_not_gl _ _ _ _)
      · exact Or.inr (call_lifted _ _ _ _ _ _ (Or.inl h))
      · exact absurd h (call_not_gl _ _ _ _)
      · exact Or.inr (call_lifted _ _ _ _ _ _ (Or.inr h))
      · exact absurd h (call_not_gl _ _ _ _)
      · exact absurd h (call_not_gl _ _ _ _)
      · exact absurd h (call_not_gl _ _ _ _)
    change g ∈ implC ES EH o at hg
    rcases hc' with ⟨θ', inv', c0, hm, rfl⟩ | ⟨θ', inv', c0, hm, rfl⟩
    · refine implC_ctrl_free o _ (iS_ne_fl ES EH c0) (fun c1 e => ?_)
        (fun c1 e => absurd e.symm (iS_ne_iH ES EH _ _)) g hg
      have := iS_inj ES EH e
      subst this
      exact hS.ctrl_free θ' inv' c1 hm o
    · refine implC_ctrl_free o _ (iH_ne_fl ES EH c0)
        (fun c1 e => absurd e (iS_ne_iH ES EH _ _)) (fun c1 e => ?_) g hg
      have := iH_inj ES EH e
      subst this
      exact hH.ctrl_free θ' inv' c1 hm o

lemma extC_cost : (extC ES EH).cost ≤ 400 * (ES.cost + EH.cost) +
    (5 * ((n + n + n) * (n + n + n) + (n + n + n) + (n + n + n)) + 20 * n + 20) := by
  have himpl : ∀ o, (implC ES EH o).length ≤
      100 * (ES.impl o).length + 100 * (EH.impl o).length + 4 := by
    intro o
    unfold implC
    rw [List.length_append]
    have a := ctrlOn_length 0 (Sum.inr (Sum.inr (fl ES EH 0))) (Sum.inr (Sum.inr (fl ES EH 1)))
      (Sum.inr (Sum.inr (fl ES EH 2))) (part ES EH (iS ES EH) (ES.impl o))
    have b := ctrlOn_length 1 (Sum.inr (Sum.inr (fl ES EH 0))) (Sum.inr (Sum.inr (fl ES EH 1)))
      (Sum.inr (Sum.inr (fl ES EH 2))) (part ES EH (iH ES EH) (EH.impl o))
    have c : (part ES EH (iS ES EH) (ES.impl o)).length = (ES.impl o).length := List.length_map _
    have d : (part ES EH (iH ES EH) (EH.impl o)).length = (EH.impl o).length := List.length_map _
    omega
  have hsum : ∑ o : GOrc, (implC ES EH o).length ≤
      100 * (∑ o : GOrc, (ES.impl o).length) + 100 * (∑ o : GOrc, (EH.impl o).length) + 16 := by
    refine (Finset.sum_le_sum fun o _ => himpl o).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ _o : GOrc, 4 = 16 := rfl
    omega
  have hcopy : (gatesOf (copyOps ES EH)).length ≤
      5 * ((n + n + n) * (n + n + n) + (n + n + n) + (n + n + n)) := by
    refine (length_gatesOf_le _).trans ?_
    have : (copyOps ES EH).length = (n + n + n) * (n + n + n) + (n + n + n) + (n + n + n) := by
      unfold copyOps
      rw [List.length_map, Finset.length_toList, Finset.card_univ]
      simp [SK, Fintype.card_sum, Fintype.card_prod]
      ring
    omega
  have hcn : (gatesOf (cnOps ES EH)).length ≤ n * 5 := by
    refine (length_gatesOf_le _).trans ?_
    simp [cnOps]
  have hprog : (progC ES EH).length ≤ 2 * ES.prog.length + 2 * EH.prog.length +
      5 * ((n + n + n) * (n + n + n) + (n + n + n) + (n + n + n)) + 20 * n + 2 := by
    simp only [progC, progS, progH, gl, hLay, czLay, invProg, List.length_append, List.length_map,
      List.length_reverse, List.length_finRange, List.length_cons, List.length_nil]
    omega
  show (progC ES EH).length + (∑ o : GOrc, (implC ES EH o).length) ≤ _
  unfold BBExt.cost
  omega

end ext

end QubitTracking.Dev.Q713L
end

section
/-! Semantics of the extractor of Theorem 7.9. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-! ### unitary circuits, lifts -/

section generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma gate_conjT (g : CG ι) : (g.mat noOrc)ᴴ = (invG g).mat noOrc := by
  cases g with
  | one c U =>
    show (onWires (fun _ : Fin 1 => c) (U : Matrix B1 B1 ℂ))ᴴ = _
    rw [Q713BCore.onWires_conjTranspose]
    rfl
  | two c1 c2 U =>
    show (onWires (pairWires c1 c2) (U : Matrix B2 B2 ℂ))ᴴ = _
    rw [Q713BCore.onWires_conjTranspose]
    rfl
  | query k _ _ => exact k.elim

lemma gate_unit (g : CG ι) (h : g.WellFormed) : (g.mat noOrc)ᴴ * g.mat noOrc = 1 := by
  have key : ∀ {k : ℕ} (w : Fin k → ι), Function.Injective w →
      ∀ U : Matrix.unitaryGroup (Bits (Fin k)) ℂ,
      (onWires w (U : Matrix _ _ ℂ))ᴴ * onWires w (U : Matrix _ _ ℂ) = 1 := by
    intro k w hw U
    have hU := Matrix.mem_unitaryGroup_iff'.1 U.2
    rw [Matrix.star_eq_conjTranspose] at hU
    rw [Q713BCore.onWires_conjTranspose, Q713BCore.onWires_mul w hw, hU, Q713BCore.onWires_one]
  cases g with
  | one c U => exact key (fun _ : Fin 1 => c) (fun a b _ => Subsingleton.elim a b) U
  | two c1 c2 U => exact key (pairWires c1 c2) (pair_injective h) U
  | query k _ _ => exact k.elim

lemma unit_mul {M N : Matrix ι ι ℂ} (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) :
    (M * N)ᴴ * (M * N) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hN]

lemma circ_unit (C : List (CG ι)) (h : ∀ g ∈ C, g.WellFormed) : (cm C)ᴴ * cm C = 1 := by
  induction C with
  | nil =>
    have e : cm ([] : List (CG ι)) = 1 := rfl
    rw [e, conjTranspose_one, one_mul]
  | cons g C ih =>
    have e : cm (g :: C) = cm C * g.mat noOrc := circMat_cons noOrc g C
    rw [e]
    exact unit_mul (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (gate_unit g (h g (by simp)))

/-- Two matrices that agree on a subspace invariant under `N†` have adjoints that agree on it. -/
lemma agree_conjT {P : (ι → ℂ) → Prop} {U N : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hN : Nᴴ * N = 1)
    (h : ∀ ψ, P ψ → U *ᵥ ψ = N *ᵥ ψ) (hP : ∀ ψ, P ψ → P (Nᴴ *ᵥ ψ)) (ψ : ι → ℂ) (hψ : P ψ) :
    Uᴴ *ᵥ ψ = Nᴴ *ᵥ ψ := by
  have h1 := h _ (hP ψ hψ)
  rw [mulVec_mulVec (N := Nᴴ) (M := N), mul_eq_one_comm.1 hN, one_mulVec] at h1
  conv_lhs => rw [← h1]
  rw [mulVec_mulVec, hU, one_mulVec]

variable {α : Type} [Fintype α] [DecidableEq α]

lemma lift_unit {ρ : α → ι} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (h : Mᴴ * M = 1) : (lift ρ M)ᴴ * lift ρ M = 1 := by
  rw [lift_conjTranspose, ← lift_mul hρ, h, lift_one hρ]

lemma lift_keeps (ρ : α → ι) (M : Matrix (Bits α) (Bits α) ℂ) (w : ι) (hw : ∀ j, ρ j ≠ w) :
    ∀ f g, lift ρ M f g ≠ 0 → f w = g w := by
  intro f g h
  unfold lift at h
  split_ifs at h with hc
  · exact hc w hw
  · exact absurd rfl h

lemma lift_diag {ρ : α → ι} (hρ : Function.Injective ρ) (d : Bits α → ℂ) :
    lift ρ (diagonal d) = diagonal (fun f => d (f ∘ ρ)) := by
  classical
  ext f g
  unfold lift
  by_cases hfg : f = g
  · subst hfg
    rw [diagonal_apply_eq, if_pos (fun _ _ => rfl), diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hfg]
    split_ifs with h
    · rw [diagonal_apply_ne]
      intro he
      apply hfg
      rw [← ext'_eq_of hρ g f (fun i hi => (h i hi).symm), he,
        ext'_eq_of hρ g g (fun _ _ => rfl)]
    · rfl

end generic

/-! ### a circuit with its query circuits, without the anchor -/

section red

variable {n m : ℕ} (A : MSAdv n n m m) {k : ℕ}
  (impl : (o : GOrc) → List (CG (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin k)))

noncomputable def redSub (gs : GCirc A.W (n + n + n) m m) : List (CG (A.W ⊕ Fin k)) :=
  gs.flatMap fun g => match g with
    | .one c U => [.one (.inl c) U]
    | .two c1 c2 U => [.two (.inl c1) (.inl c2) U]
    | .query o inp out =>
        (impl o).map (Gate.map (Sum.elim (fun j => .inl (inp j))
          (Sum.elim (fun j => .inl (out j)) .inr)))

noncomputable def proj1 (c : Fin k) (b : ZMod 2) :
    Matrix (Bits (A.W ⊕ Fin k)) (Bits (A.W ⊕ Fin k)) ℂ :=
  diagonal fun f => if f (.inr c) = b then 1 else 0

noncomputable def redStep (gs : GCirc A.W (n + n + n) m m) :
    ExtStep k → Matrix (Bits (A.W ⊕ Fin k)) (Bits (A.W ⊕ Fin k)) ℂ
  | .gate g => (g.map .inr).mat noOrc
  | .call _ inv c =>
      let V := cm (redSub A impl gs)
      let M := if inv then Vᴴ else V
      match c with
      | none => M
      | some c => proj1 A c 0 + proj1 A c 1 * M * proj1 A c 1

noncomputable def Qm (gs : GCirc A.W (n + n + n) m m) (L : List (ExtStep k)) :
    Matrix (Bits (A.W ⊕ Fin k)) (Bits (A.W ⊕ Fin k)) ℂ :=
  L.foldl (fun acc s => redStep A impl gs s * acc) 1

lemma foldl_prod {β γ : Type} [Fintype β] [DecidableEq β] (F : γ → Matrix β β ℂ) (L : List γ)
    (M : Matrix β β ℂ) :
    L.foldl (fun acc s => F s * acc) M = L.foldl (fun acc s => F s * acc) 1 * M := by
  induction L generalizing M with
  | nil => simp
  | cons s L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (F s * 1), mul_one, Matrix.mul_assoc]

lemma Qm_cons (gs : GCirc A.W (n + n + n) m m) (s : ExtStep k) (L : List (ExtStep k)) :
    Qm A impl gs (s :: L) = Qm A impl gs L * redStep A impl gs s := by
  unfold Qm
  rw [List.foldl_cons, foldl_prod, mul_one]

lemma Qm_append (gs : GCirc A.W (n + n + n) m m) (L L' : List (ExtStep k)) :
    Qm A impl gs (L ++ L') = Qm A impl gs L' * Qm A impl gs L := by
  unfold Qm
  rw [List.foldl_append, foldl_prod]

lemma proj_conjT (c : Fin k) (b : ZMod 2) : (proj1 A c b)ᴴ = proj1 A c b := by
  unfold proj1
  rw [diagonal_conjTranspose]
  congr 1
  funext f
  rw [Pi.star_apply]
  split_ifs <;> simp

lemma redStep_inv (gs : GCirc A.W (n + n + n) m m) (s : ExtStep k) :
    redStep A impl gs (invS s) = (redStep A impl gs s)ᴴ := by
  cases s with
  | gate g =>
    show ((invG g).map Sum.inr).mat noOrc = ((g.map Sum.inr).mat noOrc)ᴴ
    rw [gate_conjT]
    cases g with
    | one => rfl
    | two => rfl
    | query k _ _ => exact k.elim
  | call θ inv c =>
    have hM : (if (!inv) = true then (cm (redSub A impl gs))ᴴ else cm (redSub A impl gs)) =
        (if inv = true then (cm (redSub A impl gs))ᴴ else cm (redSub A impl gs))ᴴ := by
      cases inv
      · rfl
      · show cm (redSub A impl gs) = ((cm (redSub A impl gs))ᴴ)ᴴ
        rw [conjTranspose_conjTranspose]
    cases c with
    | none => exact hM
    | some c =>
      show proj1 A c 0 + proj1 A c 1 *
          (if (!inv) = true then (cm (redSub A impl gs))ᴴ else cm (redSub A impl gs)) *
          proj1 A c 1 = (proj1 A c 0 + proj1 A c 1 *
          (if inv = true then (cm (redSub A impl gs))ᴴ else cm (redSub A impl gs)) *
          proj1 A c 1)ᴴ
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, proj_conjT, proj_conjT, hM,
        Matrix.mul_assoc]

lemma Qm_inv (gs : GCirc A.W (n + n + n) m m) (L : List (ExtStep k)) :
    Qm A impl gs (invProg L) = (Qm A impl gs L)ᴴ := by
  induction L with
  | nil =>
    show (1 : Matrix (Bits (A.W ⊕ Fin k)) (Bits (A.W ⊕ Fin k)) ℂ) = 1ᴴ
    rw [conjTranspose_one]
  | cons s L ih =>
    have e : invProg (s :: L) = invProg L ++ [invS s] := by
      simp [invProg]
    have one : ∀ x : ExtStep k, Qm A impl gs [x] = redStep A impl gs x := fun x => by
      rw [Qm_cons]
      exact one_mul _
    rw [e, Qm_append, ih, Qm_cons A impl gs s L, conjTranspose_mul, ← redStep_inv, one]

variable (gs : GCirc A.W (n + n + n) m m)

/-- The hypotheses making the reduced circuit unitary. -/
structure RedOK : Prop where
  gs_wf : ∀ g ∈ gs, g.WellFormed
  impl_wf : ∀ o, ∀ g ∈ impl o, g.WellFormed

variable {A impl gs}

lemma query_inj {o : GOrc} {γ : Type} (inp : Fin (gInLen (n + n + n) o) → A.W)
    (out : Fin (gOutLen m m o) → A.W) (h : Function.Injective (Sum.elim inp out))
    (e : A.W → γ) (he : Function.Injective e) {κ : Type} (e' : κ → γ)
    (he' : Function.Injective e') (hd : ∀ w j, e w ≠ e' j) :
    Function.Injective (Sum.elim (fun j => e (inp j))
      (Sum.elim (fun j => e (out j)) e')) := by
  have h' : Function.Injective (Sum.elim inp out) := h
  have hinp : Function.Injective inp := fun a b hab =>
    Sum.inl_injective (h' (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)
  have hout : Function.Injective out := fun a b hab =>
    Sum.inr_injective (h' (a₁ := Sum.inr a) (a₂ := Sum.inr b) hab)
  have hio : ∀ a b, inp a ≠ out b := fun a b hab => by
    have := h' (a₁ := Sum.inl a) (a₂ := Sum.inr b) hab
    cases this
  refine Function.Injective.sumElim (he.comp hinp) ?_ ?_
  · exact Function.Injective.sumElim (he.comp hout) he' (fun a b => hd _ _)
  · intro a b
    rcases b with b | b
    · exact fun c => hio a b (he c)
    · exact hd _ _

lemma redSub_wf (h : RedOK A impl gs) : ∀ g ∈ redSub A impl gs, g.WellFormed := by
  intro g hg
  obtain ⟨g', hg', hg⟩ := List.mem_flatMap.1 hg
  have hw := h.gs_wf g' hg'
  cases g' with
  | one c U =>
    rw [List.mem_singleton.1 hg]
    trivial
  | two c1 c2 U =>
    rw [List.mem_singleton.1 hg]
    exact fun e => hw (Sum.inl_injective e)
  | query o inp out =>
    obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hg
    exact wf_map _ (query_inj inp out hw _ Sum.inl_injective _ Sum.inr_injective
      (fun _ _ => Sum.inl_ne_inr)) g'' (h.impl_wf o g'' hg'')

lemma redSub_free (c : Fin k) (h : ∀ o, ∀ g ∈ impl o, ¬ g.Touches (.inr (.inr c)))
    (h' : RedOK A impl gs) : ∀ g ∈ redSub A impl gs, ¬ g.Touches (.inr c) := by
  intro g hg
  obtain ⟨g', hg', hg⟩ := List.mem_flatMap.1 hg
  have hw := h'.gs_wf g' hg'
  cases g' with
  | one c' U =>
    rw [List.mem_singleton.1 hg]
    exact fun e => Sum.inr_ne_inl e
  | two c1 c2 U =>
    rw [List.mem_singleton.1 hg]
    rintro (e | e) <;> exact Sum.inr_ne_inl e
  | query o inp out =>
    obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hg
    intro ht
    refine h o g'' hg'' (touches_map_inj _ (query_inj inp out hw _ Sum.inl_injective _
      Sum.inr_injective (fun _ _ => Sum.inl_ne_inr)) g'' (.inr (.inr c)) ?_)
    exact ht

lemma redStep_unit (h : RedOK A impl gs) (s : ExtStep k)
    (hg : ∀ g, s = .gate g → g.WellFormed)
    (hc : ∀ θ inv c, s = .call θ inv (some c) → ∀ o, ∀ g ∈ impl o, ¬ g.Touches (.inr (.inr c))) :
    (redStep A impl gs s)ᴴ * redStep A impl gs s = 1 := by
  cases s with
  | gate g =>
    refine gate_unit _ ?_
    exact wf_map _ Sum.inr_injective g (hg g rfl)
  | call θ inv c =>
    set M := if inv then (cm (redSub A impl gs))ᴴ else cm (redSub A impl gs) with hMd
    have hV := circ_unit _ (redSub_wf h)
    have hM : Mᴴ * M = 1 := by
      cases inv
      · exact hV
      · show ((cm (redSub A impl gs))ᴴ)ᴴ * (cm (redSub A impl gs))ᴴ = 1
        rw [conjTranspose_conjTranspose]
        exact mul_eq_one_comm.1 hV
    cases c with
    | none => exact hM
    | some c =>
      have hfree := redSub_free c (hc θ inv c rfl) h
      have hcomm : Commute (cm (redSub A impl gs)) (proj1 A c 1) := by
        show _ = _
        ext f g
        unfold proj1
        rw [mul_diagonal, diagonal_mul]
        by_cases h0 : cm (redSub A impl gs) f g = 0
        · rw [h0, zero_mul, mul_zero]
        · rw [circ_keeps _ _ hfree f g h0, mul_comm]
      have hcommM : Commute M (proj1 A c 1) := by
        cases inv
        · exact hcomm
        · exact commute_conjTranspose hcomm (proj_conjT A c 1)
      have P11 : proj1 A c 1 * proj1 A c 1 = proj1 A c 1 := by
        unfold proj1
        rw [diagonal_mul_diagonal]
        congr 1
        funext f
        split_ifs <;> simp
      have P00 : proj1 A c 0 * proj1 A c 0 = proj1 A c 0 := by
        unfold proj1
        rw [diagonal_mul_diagonal]
        congr 1
        funext f
        split_ifs <;> simp
      have P01 : proj1 A c 0 * proj1 A c 1 = 0 := by
        unfold proj1
        rw [diagonal_mul_diagonal, ← diagonal_zero]
        congr 1
        funext f
        rcases z2_cases (f (.inr c)) with a | a <;> simp [a]
      have P10 : proj1 A c 1 * proj1 A c 0 = 0 := by
        unfold proj1
        rw [diagonal_mul_diagonal, ← diagonal_zero]
        congr 1
        funext f
        rcases z2_cases (f (.inr c)) with a | a <;> simp [a]
      have Psum : proj1 A c 0 + proj1 A c 1 = 1 := by
        unfold proj1
        rw [diagonal_add, ← diagonal_one]
        congr 1
        funext f
        rcases z2_cases (f (.inr c)) with a | a <;> simp [a]
      have e : proj1 A c 1 * M * proj1 A c 1 = M * proj1 A c 1 := by
        rw [← hcommM.eq, Matrix.mul_assoc, P11]
      show (proj1 A c 0 + proj1 A c 1 * M * proj1 A c 1)ᴴ *
        (proj1 A c 0 + proj1 A c 1 * M * proj1 A c 1) = 1
      rw [e, conjTranspose_add, conjTranspose_mul, proj_conjT, proj_conjT]
      have x1 : proj1 A c 0 * (M * proj1 A c 1) = 0 := by
        rw [hcommM.eq, ← Matrix.mul_assoc, P01, Matrix.zero_mul]
      have x2 : proj1 A c 1 * Mᴴ * proj1 A c 0 = 0 := by
        have := congrArg conjTranspose x1
        rwa [conjTranspose_mul, conjTranspose_mul, proj_conjT, proj_conjT,
          conjTranspose_zero] at this
      have x3 : proj1 A c 1 * Mᴴ * (M * proj1 A c 1) = proj1 A c 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, P11]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, P00, x1, x2, x3, add_zero, zero_add,
        Psum]

lemma Qm_unit (h : RedOK A impl gs) (L : List (ExtStep k))
    (hg : ∀ g, ExtStep.gate g ∈ L → g.WellFormed)
    (hc : ∀ θ inv c, ExtStep.call θ inv (some c) ∈ L →
      ∀ o, ∀ g ∈ impl o, ¬ g.Touches (.inr (.inr c))) :
    (Qm A impl gs L)ᴴ * Qm A impl gs L = 1 := by
  induction L with
  | nil =>
    show (1 : Matrix (Bits (A.W ⊕ Fin k)) (Bits (A.W ⊕ Fin k)) ℂ)ᴴ * 1 = 1
    rw [conjTranspose_one, one_mul]
  | cons s L ih =>
    rw [Qm_cons]
    refine unit_mul (ih (fun g hh => hg g (List.mem_cons_of_mem _ hh))
      (fun θ inv c hh => hc θ inv c (List.mem_cons_of_mem _ hh))) ?_
    exact redStep_unit h s (fun g e => hg g (e ▸ List.mem_cons_self))
      (fun θ inv c e => hc θ inv c (e ▸ List.mem_cons_self))

/-! the original extractor on an adversary whose middle circuit does not depend on the basis -/

variable (E : BBExt n n m m n)

lemma stepMat_red (B : MSAdv n n m m) (gsB : GCirc B.W (n + n + n) m m)
    (hB : ∀ θ, B.g1M θ = gsB) (s : ExtStep E.k) :
    E.stepMat B s =
      lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) (id : Fin E.k → Fin E.k))
        (redStep B E.impl gsB s) := by
  have hσ : Function.Injective (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) (id : Fin E.k → Fin E.k)) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩
  have hsub : ∀ gs : GCirc B.W (n + n + n) m m, Q713D.sub B E 0 gs =
      (redSub B E.impl gs).map (Gate.map (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id)) := by
    intro gs
    unfold Q713D.sub redSub
    rw [List.map_flatMap]
    refine List.flatMap_congr fun g _ => ?_
    cases g with
    | one => rfl
    | two => rfl
    | query o inp out =>
      simp only [List.map_map]
      refine List.map_congr_left fun g _ => ?_
      refine Eq.trans ?_ (gate_map_map _ _ g).symm
      refine congrArg (fun f => Gate.map f g) (funext fun x => ?_)
      rcases x with x | x | x <;> rfl
  cases s with
  | gate g =>
    show (g.map Sum.inr).mat noOrc = lift _ ((g.map Sum.inr).mat noOrc)
    rw [← gate_map_mat hσ, gate_map_map]
    rfl
  | call θ inv c =>
    have hV : circMat noOrc (E.substCirc B θ) = lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id)
        (cm (redSub B E.impl gsB)) := by
      have e : E.substCirc B θ = Q713D.sub B E 0 gsB := by
        rw [substCirc_eq, hB θ]
        rfl
      rw [e, hsub]
      exact circMat_map hσ noOrc _
    have hM : (if inv then (circMat noOrc (E.substCirc B θ))ᴴ else circMat noOrc (E.substCirc B θ)) =
        lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id)
          (if inv then (cm (redSub B E.impl gsB))ᴴ else cm (redSub B E.impl gsB)) := by
      rw [hV]
      cases inv
      · rfl
      · exact lift_conjTranspose _ _
    cases c with
    | none => exact hM
    | some c =>
      have hP : ∀ b : ZMod 2,
          (diagonal fun f : Bits ((Fin n ⊕ B.W) ⊕ Fin E.k) =>
            if f (Sum.inr c) = b then (1 : ℂ) else 0) =
          lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id) (proj1 B c b) := by
        intro b
        rw [proj1, lift_diag hσ]
        rfl
      exact ctrl_lift hσ (hP 0) (hP 1) hM

lemma run_red (B : MSAdv n n m m) (gsB : GCirc B.W (n + n + n) m m)
    (hB : ∀ θ, B.g1M θ = gsB) (ψ : Bits (E.XW B) → ℂ) :
    Q713BCore.run (E.stepMat B) E.prog ψ =
      lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id) (Qm B E.impl gsB E.prog) *ᵥ ψ := by
  have hσ : Function.Injective (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) (id : Fin E.k → Fin E.k)) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩
  have : ∀ (L : List (ExtStep E.k)) (ψ : Bits (E.XW B) → ℂ),
      Q713BCore.run (E.stepMat B) L ψ =
        lift (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id) (Qm B E.impl gsB L) *ᵥ ψ := by
    intro L
    induction L with
    | nil =>
      intro ψ
      have e : Qm B E.impl gsB [] = 1 := rfl
      rw [e, lift_one hσ, one_mulVec]
      rfl
    | cons s L ih =>
      intro ψ
      rw [Q713BCore.run_cons, ih, Qm_cons, lift_mul hσ, ← mulVec_mulVec,
        stepMat_red E B gsB hB s]
  exact this _ ψ

end red

/-! ### the new extractor, one sandwiched copy at a time -/

section new

variable {n m : ℕ} (ES EH : BBExt n n m m n) (A : MSAdv n n m m)

abbrev XX : Type := (Fin n ⊕ A.W) ⊕ Fin (KK ES EH)

noncomputable def wF (t : Fin 3) : XX ES EH A := .inr (fl ES EH t)

def Good (v : ZMod 2) (ψ : Bits (XX ES EH A) → ℂ) : Prop :=
  ∀ f, ψ f ≠ 0 → f (wF ES EH A 0) = v ∧ f (wF ES EH A 1) = 0 ∧ f (wF ES EH A 2) = 0

variable {ES EH A}

lemma good_keeps {M : Matrix (Bits (XX ES EH A)) (Bits (XX ES EH A)) ℂ}
    (hM : ∀ t, ∀ f g, M f g ≠ 0 → f (wF ES EH A t) = g (wF ES EH A t))
    {v : ZMod 2} {ψ : Bits (XX ES EH A) → ℂ} (hψ : Good ES EH A v ψ) : Good ES EH A v (M *ᵥ ψ) := by
  intro f hf
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have h1 := left_ne_zero_of_mul hg
  have := hψ g (right_ne_zero_of_mul hg)
  exact ⟨(hM 0 f g h1).trans this.1, (hM 1 f g h1).trans this.2.1,
    (hM 2 f g h1).trans this.2.2⟩

lemma good_clean {v : ZMod 2} {ψ : Bits (XX ES EH A) → ℂ} (hψ : Good ES EH A v ψ) :
    Clean (wF ES EH A 1) (wF ES EH A 2) ψ := fun f hf => (hψ f hf).2

lemma wF_anc : Anc (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) := by
  have h : ∀ s t : Fin 3, s ≠ t → wF ES EH A s ≠ wF ES EH A t := fun s t hst e =>
    hst (fl_inj ES EH (Sum.inr_injective e))
  exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩

variable (A) in
/-- The wires of one of the old extractors inside the new one. -/
noncomputable def tau {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) : A.W ⊕ Fin k → XX ES EH A :=
  Sum.elim (fun w => .inl (.inr w)) (fun j => .inr (ι' j))

lemma tau_inj {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (hι : Function.Injective ι') :
    Function.Injective (tau A (ES := ES) (EH := EH) ι') := by
  refine Function.Injective.sumElim (fun a b h => Sum.inr_injective (Sum.inl_injective h))
    (fun a b h => hι (Sum.inr_injective h)) (fun a b => Sum.inl_ne_inr)

lemma tau_ne_wF {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (hfl : ∀ a t, ι' a ≠ fl ES EH t)
    (j : A.W ⊕ Fin k) (t : Fin 3) : tau A ι' j ≠ wF ES EH A t := by
  rcases j with j | j
  · exact Sum.inl_ne_inr
  · exact fun e => hfl j t (Sum.inr_injective e)

lemma circ_good {v : ZMod 2} (C : List (CG (XX ES EH A)))
    (hC : ∀ g ∈ C, ∀ t, ¬ g.Touches (wF ES EH A t)) {ψ : Bits (XX ES EH A) → ℂ}
    (hψ : Good ES EH A v ψ) : Good ES EH A v (cm C *ᵥ ψ) :=
  good_keeps (fun t => circ_keeps C _ (fun g hg => hC g hg t)) hψ

lemma two_blocks (CS CH : List (CG (XX ES EH A)))
    (hS : ∀ g ∈ CS, Free (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) g)
    (hH : ∀ g ∈ CH, Free (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) g)
    (v : ZMod 2) (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A v ψ) :
    cm (ctrlOn 0 (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) CS ++
        ctrlOn 1 (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) CH) *ᵥ ψ =
      cm (if v = 0 then CS else CH) *ᵥ ψ := by
  have nt : ∀ (C : List (CG (XX ES EH A))),
      (∀ g ∈ C, Free (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) g) →
      ∀ g ∈ C, ∀ t, ¬ g.Touches (wF ES EH A t) := by
    intro C hC g hg t
    obtain ⟨_, h0, h1, h2⟩ := hC g hg
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
  have zero_of : ∀ (v : ZMod 2) (χ : Bits (XX ES EH A) → ℂ), Good ES EH A v χ →
      ∀ f, f (wF ES EH A 0) ≠ v → χ f = 0 := by
    intro v χ h f hf
    by_contra hc
    exact hf (h f hc).1
  have gS := circ_good CS (nt CS hS) hψ
  rw [cm_mulVec_append, ctrlOn_apply wF_anc 0 CS hS ψ (good_clean hψ)]
  rcases z2_cases v with hv | hv
  · have e1 : (fun f => if f (wF ES EH A 0) = 0 then (cm CS *ᵥ ψ) f else ψ f) = cm CS *ᵥ ψ := by
      funext f
      split_ifs with h
      · rfl
      · rw [← hv] at h
        rw [zero_of v ψ hψ f h, zero_of v _ gS f h]
    rw [e1, ctrlOn_apply wF_anc 1 CH hH _ (good_clean gS), if_pos hv]
    funext f
    split_ifs with h
    · have hne : f (wF ES EH A 0) ≠ v := by rw [h, hv]; simp
      rw [zero_of v _ gS f hne, zero_of v _ (circ_good CH (nt CH hH) gS) f hne]
    · rfl
  · have e1 : (fun f => if f (wF ES EH A 0) = 0 then (cm CS *ᵥ ψ) f else ψ f) = ψ := by
      funext f
      split_ifs with h
      · have hne : f (wF ES EH A 0) ≠ v := by rw [h, hv]; simp
        rw [zero_of v ψ hψ f hne, zero_of v _ gS f hne]
      · rfl
    have hv0 : ¬ v = 0 := by rw [hv]; simp
    rw [e1, ctrlOn_apply wF_anc 1 CH hH ψ (good_clean hψ), if_neg hv0]
    funext f
    split_ifs with h
    · rfl
    · rw [← hv] at h
      rw [zero_of v ψ hψ f h, zero_of v _ (circ_good CH (nt CH hH) hψ) f h]

variable (A) in
/-- One query of the black box, with its query circuit, on the new wires. -/
noncomputable def qblk {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) {a b : ℕ} (inp : Fin a → A.W)
    (out : Fin b → A.W) (L : List (CG (Fin a ⊕ Fin b ⊕ Fin k))) : List (CG (XX ES EH A)) :=
  (L.map (Gate.map (Sum.elim (fun j => .inl (inp j)) (Sum.elim (fun j => .inl (out j)) .inr)))).map
    (Gate.map (tau A ι'))

lemma implC_block (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
    (out : Fin (gOutLen m m o) → A.W) (hio : Function.Injective (Sum.elim inp out))
    (hS : ES.Valid) (hH : EH.Valid) (v : ZMod 2) (ψ : Bits (XX ES EH A) → ℂ)
    (hψ : Good ES EH A v ψ) :
    cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
        (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
      cm (if v = 0 then qblk A (iS ES EH) inp out (ES.impl o)
        else qblk A (iH ES EH) inp out (EH.impl o)) *ᵥ ψ := by
  set ξ : Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin (KK ES EH) → XX ES EH A :=
    Sum.elim (fun j => .inl (.inr (inp j))) (Sum.elim (fun j => .inl (.inr (out j))) .inr) with hξ
  have hξi : Function.Injective ξ :=
    query_inj inp out hio (fun w => (.inl (.inr w) : XX ES EH A))
      (fun a b h => Sum.inr_injective (Sum.inl_injective h)) Sum.inr Sum.inr_injective
      (fun _ _ => Sum.inl_ne_inr)
  have side : ∀ {k : ℕ} (ι' : Fin k → Fin (KK ES EH)) (_ : Function.Injective ι')
      (_ : ∀ a t, ι' a ≠ fl ES EH t) (L : List (CG (Fin (gInLen (n + n + n) o) ⊕
        Fin (gOutLen m m o) ⊕ Fin k))) (_ : ∀ g ∈ L, g.WellFormed),
      (part ES EH ι' L).map (Gate.map ξ) = qblk A ι' inp out L ∧
        ∀ g ∈ qblk A ι' inp out L,
          Free (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2) g := by
    intro k ι' hι hfl L hL
    have e : (part ES EH ι' L).map (Gate.map ξ) = qblk A ι' inp out L := by
      unfold part qblk
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun g _ => ?_
      simp only [Function.comp, gate_map_map]
      refine congrArg (fun f => Gate.map f g) (funext fun x => ?_)
      rcases x with x | x | x <;> rfl
    refine ⟨e, fun g hg => ?_⟩
    rw [← e] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨hw, h0, h1, h2⟩ := part_free ι' hι hfl L hL g' hg'
    exact ⟨wf_map _ hξi g' hw, fun h => h0 (touches_map_inj _ hξi g' (.inr (.inr (fl ES EH 0))) h),
      fun h => h1 (touches_map_inj _ hξi g' (.inr (.inr (fl ES EH 1))) h),
      fun h => h2 (touches_map_inj _ hξi g' (.inr (.inr (fl ES EH 2))) h)⟩
  have s1 := side (iS ES EH) (iS_inj ES EH) (iS_ne_fl ES EH) (ES.impl o) (hS.impl_wf o)
  have s2 := side (iH ES EH) (iH_inj ES EH) (iH_ne_fl ES EH) (EH.impl o) (hH.impl_wf o)
  have e : (implC ES EH o).map (Gate.map ξ) =
      ctrlOn 0 (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2)
          (qblk A (iS ES EH) inp out (ES.impl o)) ++
        ctrlOn 1 (wF ES EH A 0) (wF ES EH A 1) (wF ES EH A 2)
          (qblk A (iH ES EH) inp out (EH.impl o)) := by
    unfold implC
    rw [List.map_append, ctrlOn_map ξ hξi, ctrlOn_map ξ hξi, s1.1, s2.1]
    rfl
  rw [e, two_blocks _ _ s1.2 s2.2 v ψ hψ]

/-- The substituted black box acts as one of the old ones on states with flag `v`. -/
lemma sub_good (E : BBExt n n m m n) (ι' : Fin E.k → Fin (KK ES EH))
    (hι : Function.Injective ι') (hfl : ∀ a t, ι' a ≠ fl ES EH t) (v : ZMod 2)
    (gs : GCirc A.W (n + n + n) m m) (hgs : ∀ g ∈ gs, g.WellFormed)
    (hE : E.Valid)
    (hblk : ∀ (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
      (out : Fin (gOutLen m m o) → A.W), Function.Injective (Sum.elim inp out) →
      ∀ ψ : Bits (XX ES EH A) → ℂ, Good ES EH A v ψ →
        cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
          (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
        cm (qblk A ι' inp out (E.impl o)) *ᵥ ψ)
    (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A v ψ) :
    cm (Q713D.sub A (extC ES EH) 0 gs) *ᵥ ψ =
        cm ((redSub A E.impl gs).map (Gate.map (tau A ι'))) *ᵥ ψ ∧
      Good ES EH A v (cm ((redSub A E.impl gs).map (Gate.map (tau A ι'))) *ᵥ ψ) := by
  induction gs generalizing ψ with
  | nil => exact ⟨rfl, circ_good _ (fun g hg => absurd hg List.not_mem_nil) hψ⟩
  | cons g gs ih =>
    have hg := hgs g (by simp)
    have hgs' : ∀ g ∈ gs, g.WellFormed := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    set blk := (redSub A E.impl [g]).map (Gate.map (tau A ι' (ES := ES) (EH := EH))) with hblkd
    have eR : (redSub A E.impl (g :: gs)).map (Gate.map (tau A ι')) =
        blk ++ (redSub A E.impl gs).map (Gate.map (tau A ι')) := by
      rw [hblkd, ← List.map_append]
      congr 1
      simp [redSub]
    have eL : Q713D.sub A (extC ES EH) 0 (g :: gs) =
        Q713D.sub A (extC ES EH) 0 [g] ++ Q713D.sub A (extC ES EH) 0 gs := by
      simp [Q713D.sub]
    have blk_free : ∀ x ∈ blk, ∀ t, ¬ x.Touches (wF ES EH A t) := by
      intro x hx t ht
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w, hw⟩ := map_touches _ _ _ ht
      exact tau_ne_wF ι' hfl w t hw
    have first : cm (Q713D.sub A (extC ES EH) 0 [g]) *ᵥ ψ = cm blk *ᵥ ψ := by
      cases g with
      | one c U => rfl
      | two c1 c2 U => rfl
      | query o inp out =>
        have e1 : Q713D.sub A (extC ES EH) 0 [Gate.query o inp out] =
            (implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
              (Sum.elim (fun j => .inl (.inr (out j))) .inr))) := by
          unfold Q713D.sub
          rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have e2 : blk = qblk A ι' inp out (E.impl o) := by
          rw [hblkd]
          unfold redSub qblk
          rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [e1, e2]
        exact hblk o inp out hg ψ hψ
    have g1 := circ_good blk blk_free hψ
    obtain ⟨h1, h2⟩ := ih hgs' _ g1
    rw [eL, eR, cm_mulVec_append, cm_mulVec_append, first]
    exact ⟨h1, h2⟩

/-- One step of an old extractor, run inside the new one on states with flag `v`. -/
lemma step_good (E : BBExt n n m m n) (ι' : Fin E.k → Fin (KK ES EH))
    (hι : Function.Injective ι') (hfl : ∀ a t, ι' a ≠ fl ES EH t) (v θ0 : ZMod 2)
    (hA : ∀ g ∈ A.g1M θ0, g.WellFormed) (hE : E.Valid) (hS : ES.Valid) (hH : EH.Valid)
    (hblk : ∀ (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
      (out : Fin (gOutLen m m o) → A.W), Function.Injective (Sum.elim inp out) →
      ∀ ψ : Bits (XX ES EH A) → ℂ, Good ES EH A v ψ →
        cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
          (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
        cm (qblk A ι' inp out (E.impl o)) *ᵥ ψ)
    (s : ExtStep E.k) (hs : ∀ g, s = .gate g → g.WellFormed)
    (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A v ψ) :
    (extC ES EH).stepMat A (liftS ι' θ0 s) *ᵥ ψ =
        lift (tau A ι') (redStep A E.impl (A.g1M θ0) s) *ᵥ ψ ∧
      Good ES EH A v (lift (tau A ι') (redStep A E.impl (A.g1M θ0) s) *ᵥ ψ) := by
  have hτ := tau_inj (A := A) ι' hι
  have keeps : ∀ (M : Matrix (Bits (A.W ⊕ Fin E.k)) (Bits (A.W ⊕ Fin E.k)) ℂ)
      (χ : Bits (XX ES EH A) → ℂ), Good ES EH A v χ → Good ES EH A v (lift (tau A ι') M *ᵥ χ) :=
    fun M χ h => good_keeps (fun t => lift_keeps _ _ _ (fun j => tau_ne_wF ι' hfl j t)) h
  refine ⟨?_, keeps _ _ hψ⟩
  cases s with
  | gate g =>
    have e : (extC ES EH).stepMat A (liftS ι' θ0 (.gate g)) =
        lift (tau A ι') (redStep A E.impl (A.g1M θ0) (.gate g)) := by
      show ((g.map ι').map Sum.inr).mat noOrc = lift (tau A ι') ((g.map Sum.inr).mat noOrc)
      rw [← gate_map_mat hτ, gate_map_map, gate_map_map]
      rfl
    rw [e]
  | call θ inv c =>
    set V : Matrix (Bits (XX ES EH A)) (Bits (XX ES EH A)) ℂ :=
      circMat noOrc ((extC ES EH).substCirc A θ0) with hV
    set Vr := cm (redSub A E.impl (A.g1M θ0)) with hVr
    have hsub : (extC ES EH).substCirc A θ0 = Q713D.sub A (extC ES EH) 0 (A.g1M θ0) := by
      rw [substCirc_eq]
      rfl
    have agree : ∀ χ, Good ES EH A v χ → V *ᵥ χ = lift (tau A ι') Vr *ᵥ χ := by
      intro χ hχ
      have h := (sub_good E ι' hι hfl v (A.g1M θ0) hA hE hblk χ hχ).1
      rw [hV, hsub]
      refine h.trans ?_
      rw [hVr]
      exact congrArg (· *ᵥ χ) (circMat_map hτ noOrc _)
    have hRed : RedOK A E.impl (A.g1M θ0) := ⟨hA, hE.impl_wf⟩
    have Vru : Vrᴴ * Vr = 1 := circ_unit _ (redSub_wf hRed)
    have Nu : (lift (tau A ι' (ES := ES) (EH := EH)) Vr)ᴴ * lift (tau A ι') Vr = 1 :=
      lift_unit hτ _ Vru
    have Vu : Vᴴ * V = 1 := by
      rw [hV, hsub]
      refine circ_unit _ ?_
      intro x hx
      unfold Q713D.sub at hx
      obtain ⟨g', hg', hx⟩ := List.mem_flatMap.1 hx
      have hw := hA g' hg'
      cases g' with
      | one c U =>
        rw [List.mem_singleton.1 hx]
        trivial
      | two c1 c2 U =>
        rw [List.mem_singleton.1 hx]
        exact fun e => hw (Sum.inr_injective (Sum.inl_injective e))
      | query o inp out =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact wf_map _ (query_inj inp out hw (fun w => (.inl (.inr w) : XX ES EH A))
          (fun a b h => Sum.inr_injective (Sum.inl_injective h)) Sum.inr Sum.inr_injective
          (fun _ _ => Sum.inl_ne_inr)) y (implC_wf hS hH o y hy)
    have agreeM : ∀ χ, Good ES EH A v χ →
        (if inv then Vᴴ else V) *ᵥ χ =
          lift (tau A ι') (if inv then Vrᴴ else Vr) *ᵥ χ := by
      intro χ hχ
      cases inv
      · exact agree χ hχ
      · show Vᴴ *ᵥ χ = lift (tau A ι') Vrᴴ *ᵥ χ
        rw [← lift_conjTranspose]
        refine agree_conjT (P := Good ES EH A v) Vu Nu agree (fun χ' h => ?_) χ hχ
        rw [lift_conjTranspose]
        exact keeps _ _ h
    cases c with
    | none => exact agreeM ψ hψ
    | some c =>
      set P : ZMod 2 → Matrix (Bits (XX ES EH A)) (Bits (XX ES EH A)) ℂ := fun b =>
        diagonal fun f => if f (Sum.inr (ι' c)) = b then 1 else 0 with hPd
      have hP : ∀ b : ZMod 2, P b = lift (tau A ι') (proj1 A c b) := by
        intro b
        rw [proj1, lift_diag hτ]
        rfl
      have P1good : ∀ χ, Good ES EH A v χ → Good ES EH A v (P 1 *ᵥ χ) := fun χ h => by
        rw [hP]
        exact keeps _ _ h
      have e : (extC ES EH).stepMat A (liftS ι' θ0 (.call θ inv (some c))) =
          P 0 + P 1 * (if inv then Vᴴ else V) * P 1 := rfl
      have e' : lift (tau A ι') (redStep A E.impl (A.g1M θ0) (.call θ inv (some c))) =
          P 0 + P 1 * lift (tau A ι') (if inv then Vrᴴ else Vr) * P 1 := by
        rw [hP 0, hP 1, ← lift_mul hτ, ← lift_mul hτ, ← lift_add]
        rfl
      have tri : ∀ (X Y Z W : Matrix (Bits (XX ES EH A)) (Bits (XX ES EH A)) ℂ),
          (W + X * Y * Z) *ᵥ ψ = W *ᵥ ψ + X *ᵥ (Y *ᵥ (Z *ᵥ ψ)) := fun X Y Z W => by
        rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg (· *ᵥ ψ) e).trans (Eq.trans ?_ (congrArg (· *ᵥ ψ) e').symm)
      refine (tri _ _ _ _).trans (Eq.trans ?_ (tri _ _ _ _).symm)
      exact congrArg (fun w => P 0 *ᵥ ψ + P 1 *ᵥ w) (agreeM _ (P1good ψ hψ))

lemma run_good (E : BBExt n n m m n) (ι' : Fin E.k → Fin (KK ES EH))
    (hι : Function.Injective ι') (hfl : ∀ a t, ι' a ≠ fl ES EH t) (v θ0 : ZMod 2)
    (hA : ∀ g ∈ A.g1M θ0, g.WellFormed) (hE : E.Valid) (hS : ES.Valid) (hH : EH.Valid)
    (hblk : ∀ (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
      (out : Fin (gOutLen m m o) → A.W), Function.Injective (Sum.elim inp out) →
      ∀ ψ : Bits (XX ES EH A) → ℂ, Good ES EH A v ψ →
        cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
          (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
        cm (qblk A ι' inp out (E.impl o)) *ᵥ ψ)
    (L : List (ExtStep E.k)) (hL : ∀ g, ExtStep.gate g ∈ L → g.WellFormed)
    (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A v ψ) :
    Q713BCore.run ((extC ES EH).stepMat A) (L.map (liftS ι' θ0)) ψ =
        lift (tau A ι') (Qm A E.impl (A.g1M θ0) L) *ᵥ ψ ∧
      Good ES EH A v (lift (tau A ι') (Qm A E.impl (A.g1M θ0) L) *ᵥ ψ) := by
  have hτ := tau_inj (A := A) ι' hι
  induction L generalizing ψ with
  | nil =>
    have e : Qm A E.impl (A.g1M θ0) [] = 1 := rfl
    rw [e, lift_one hτ, one_mulVec]
    exact ⟨rfl, hψ⟩
  | cons s L ih =>
    obtain ⟨h1, h2⟩ := step_good E ι' hι hfl v θ0 hA hE hS hH hblk s
      (fun g e => hL g (e ▸ List.mem_cons_self)) ψ hψ
    obtain ⟨h3, h4⟩ := ih (fun g h => hL g (List.mem_cons_of_mem _ h)) _ h2
    have e : lift (tau A ι') (Qm A E.impl (A.g1M θ0) (s :: L)) *ᵥ ψ =
        lift (tau A ι') (Qm A E.impl (A.g1M θ0) L) *ᵥ
          (lift (tau A ι') (redStep A E.impl (A.g1M θ0) s) *ᵥ ψ) := by
      rw [Qm_cons, lift_mul hτ, mulVec_mulVec]
    rw [e, List.map_cons, Q713BCore.run_cons, h1]
    exact ⟨h3, h4⟩

end new

end QubitTracking.Dev.Q713L
end

section
/-! The output state of the extractor of Theorem 7.9. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

section coords

variable {n m : ℕ} (ES EH : BBExt n n m m n) (A : MSAdv n n m m)

abbrev RR : Type := A.W ⊕ B0 ES EH

def jx : Fin n → XX ES EH A := fun i => .inl (.inl i)
noncomputable def jr : RR ES EH A → XX ES EH A :=
  Sum.elim (fun w => .inl (.inr w)) (fun b => .inr (en ES EH (.inl b)))
noncomputable def ja : Fin n → XX ES EH A := fun i => .inr (ca ES EH i)
noncomputable def jb : Fin n → XX ES EH A := fun i => .inr (cb ES EH i)

noncomputable def ee : Fin n ⊕ (RR ES EH A ⊕ (Fin n ⊕ Fin n)) ≃ XX ES EH A where
  toFun := Sum.elim (jx ES EH A) (Sum.elim (jr ES EH A) (Sum.elim (ja ES EH A) (jb ES EH A)))
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr w) => .inr (.inl (.inl w))
    | .inr q =>
        match (en ES EH).symm q with
        | .inl b => .inr (.inl (.inr b))
        | .inr (.inl i) => .inr (.inr (.inl i))
        | .inr (.inr i) => .inr (.inr (.inr i))
  left_inv := by
    rintro (i | (w | b) | i | i)
    · rfl
    · rfl
    · simp [jr]
    · simp [ja, ca]
    · simp [jb, cb]
  right_inv := by
    rintro ((i | w) | q)
    · rfl
    · rfl
    · obtain ⟨y, rfl⟩ := (en ES EH).surjective q
      rcases y with b | i | i
      · simp [jr]
      · simp [ja, ca]
      · simp [jb, cb]

lemma jx_inj : Function.Injective (jx ES EH A) := fun a b h =>
  Sum.inl_injective ((ee ES EH A).injective h)
lemma jr_inj : Function.Injective (jr ES EH A) := fun a b h =>
  Sum.inl_injective (Sum.inr_injective
    ((ee ES EH A).injective (a₁ := .inr (.inl a)) (a₂ := .inr (.inl b)) h))
lemma ja_inj : Function.Injective (ja ES EH A) := fun a b h =>
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective
    ((ee ES EH A).injective (a₁ := .inr (.inr (.inl a))) (a₂ := .inr (.inr (.inl b))) h)))
lemma jb_inj : Function.Injective (jb ES EH A) := fun a b h =>
  Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
    ((ee ES EH A).injective (a₁ := .inr (.inr (.inr a))) (a₂ := .inr (.inr (.inr b))) h)))

lemma jx_jr (i : Fin n) (r : RR ES EH A) : jx ES EH A i ≠ jr ES EH A r := fun h => by
  have := (ee ES EH A).injective (a₁ := .inl i) (a₂ := .inr (.inl r)) h
  simp at this
lemma jx_ja (i j : Fin n) : jx ES EH A i ≠ ja ES EH A j := fun h => by
  have := (ee ES EH A).injective (a₁ := .inl i) (a₂ := .inr (.inr (.inl j))) h
  simp at this
lemma jx_jb (i j : Fin n) : jx ES EH A i ≠ jb ES EH A j := fun h => by
  have := (ee ES EH A).injective (a₁ := .inl i) (a₂ := .inr (.inr (.inr j))) h
  simp at this
lemma jr_ja (r : RR ES EH A) (j : Fin n) : jr ES EH A r ≠ ja ES EH A j := fun h => by
  have := (ee ES EH A).injective (a₁ := .inr (.inl r)) (a₂ := .inr (.inr (.inl j))) h
  simp at this
lemma jr_jb (r : RR ES EH A) (j : Fin n) : jr ES EH A r ≠ jb ES EH A j := fun h => by
  have := (ee ES EH A).injective (a₁ := .inr (.inl r)) (a₂ := .inr (.inr (.inr j))) h
  simp at this
lemma ja_jb (i j : Fin n) : ja ES EH A i ≠ jb ES EH A j := fun h => by
  have := (ee ES EH A).injective (a₁ := .inr (.inr (.inl i))) (a₂ := .inr (.inr (.inr j))) h
  simp at this

/-- A state written in the four coordinates. -/
noncomputable def T (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    Bits (XX ES EH A) → ℂ :=
  fun f => χ (f ∘ jx ES EH A) (f ∘ jr ES EH A) (f ∘ ja ES EH A) (f ∘ jb ES EH A)

noncomputable def pt (x : Bits (Fin n)) (h : Bits (RR ES EH A)) (a b : Bits (Fin n)) :
    Bits (XX ES EH A) :=
  fun q => Sum.elim x (Sum.elim h (Sum.elim a b)) ((ee ES EH A).symm q)

noncomputable def eq4 : Bits (XX ES EH A) ≃
    Bits (Fin n) × Bits (RR ES EH A) × Bits (Fin n) × Bits (Fin n) where
  toFun f := (f ∘ jx ES EH A, f ∘ jr ES EH A, f ∘ ja ES EH A, f ∘ jb ES EH A)
  invFun p := pt ES EH A p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv f := by
    funext q
    obtain ⟨y, rfl⟩ := (ee ES EH A).surjective q
    show Sum.elim _ _ ((ee ES EH A).symm (ee ES EH A y)) = _
    rw [Equiv.symm_apply_apply]
    rcases y with i | r | i | i <;> rfl
  right_inv p := by
    obtain ⟨x, h, a, b⟩ := p
    have key : ∀ y, pt ES EH A x h a b (ee ES EH A y) = Sum.elim x (Sum.elim h (Sum.elim a b)) y :=
      fun y => by unfold pt; rw [Equiv.symm_apply_apply]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · exact key (.inl i)
    · exact key (.inr (.inl i))
    · exact key (.inr (.inr (.inl i)))
    · exact key (.inr (.inr (.inr i)))

lemma sum_coords {M : Type} [AddCommMonoid M]
    (G : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → M) :
    ∑ f : Bits (XX ES EH A), G (f ∘ jx ES EH A) (f ∘ jr ES EH A) (f ∘ ja ES EH A)
        (f ∘ jb ES EH A) = ∑ x, ∑ h, ∑ a, ∑ b, G x h a b := by
  have h := Equiv.sum_comp (eq4 ES EH A) (fun p => G p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine Eq.trans h ?_
  simp only [Fintype.sum_prod_type]

/-! ### operators on one coordinate -/

variable {ES EH A}

lemma ext'_away {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (ρ : α → β) {γ : Type} (σ : γ → β) (h : ∀ i j, σ i ≠ ρ j)
    (y : Bits α) (f : Bits β) : ext' ρ y f ∘ σ = f ∘ σ :=
  funext fun i => ext'_off ρ y f (σ i) (fun j e => h i j e.symm)

lemma op_r (M : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ)
    (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    lift (jr ES EH A) M *ᵥ T ES EH A χ =
      T ES EH A (fun x h a b => (M *ᵥ fun h' => χ x h' a b) h) := by
  funext f
  rw [lift_mulVec (jr_inj ES EH A)]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold T
  rw [ext'_comp (jr_inj ES EH A), ext'_away _ _ (fun i j => jx_jr ES EH A i j),
    ext'_away _ _ (fun i j => (jr_ja ES EH A j i).symm),
    ext'_away _ _ (fun i j => (jr_jb ES EH A j i).symm)]

lemma op_a (M : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ)
    (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    lift (ja ES EH A) M *ᵥ T ES EH A χ =
      T ES EH A (fun x h a b => (M *ᵥ fun a' => χ x h a' b) a) := by
  funext f
  rw [lift_mulVec (ja_inj ES EH A)]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold T
  rw [ext'_comp (ja_inj ES EH A), ext'_away _ _ (fun i j => jx_ja ES EH A i j),
    ext'_away _ _ (fun i j => jr_ja ES EH A i j),
    ext'_away _ _ (fun i j => (ja_jb ES EH A j i).symm)]

lemma op_b (M : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ)
    (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    lift (jb ES EH A) M *ᵥ T ES EH A χ =
      T ES EH A (fun x h a b => (M *ᵥ fun b' => χ x h a b') b) := by
  funext f
  rw [lift_mulVec (jb_inj ES EH A)]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold T
  rw [ext'_comp (jb_inj ES EH A), ext'_away _ _ (fun i j => jx_jb ES EH A i j),
    ext'_away _ _ (fun i j => jr_jb ES EH A i j),
    ext'_away _ _ (fun i j => ja_jb ES EH A i j)]

end coords

/-! ### gates in a program -/

section gates

variable {n m : ℕ} {ES EH : BBExt n n m m n} {A : MSAdv n n m m}

lemma run_gl (L : List (CG (Fin (KK ES EH)))) (ψ : Bits (XX ES EH A) → ℂ) :
    Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH L) ψ =
      cm (L.map (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A))) *ᵥ ψ := by
  induction L generalizing ψ with
  | nil =>
    have e : cm (([] : List (CG (Fin (KK ES EH)))).map
        (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A))) = 1 := rfl
    rw [e, one_mulVec]
    rfl
  | cons g L ih =>
    have e : cm ((g :: L).map (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A))) =
        cm (L.map (Gate.map Sum.inr)) * (g.map Sum.inr).mat noOrc := circMat_cons noOrc _ _
    rw [e, ← mulVec_mulVec]
    exact ih _

lemma foldr_inr {α β : Type} [DecidableEq α] [DecidableEq β] (L : List (COp β))
    (g : Bits (α ⊕ β)) :
    (L.map (COp.map Sum.inr)).foldr (fun o b => o.act b) g =
      Sum.elim (g ∘ Sum.inl) (L.foldr (fun o b => o.act b) (g ∘ Sum.inr)) := by
  induction L with
  | nil => funext x; cases x <;> rfl
  | cons o L ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
    set h := L.foldr (fun o b => o.act b) (g ∘ Sum.inr)
    have ht : (o.map (Sum.inr : β → α ⊕ β)).target = Sum.inr o.target := by cases o <;> rfl
    have hv : (o.map (Sum.inr : β → α ⊕ β)).val (Sum.elim (g ∘ Sum.inl) h) = o.val h := by
      cases o <;> rfl
    funext x
    unfold COp.act
    rw [ht, hv]
    rcases x with x | x
    · rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
    · simp only [Function.update_apply, Sum.inr.injEq, Sum.elim_inr]

lemma run_ops (L : List (COp (Fin (KK ES EH)))) (hL : ∀ o ∈ L, o.Valid)
    (ψ : Bits (XX ES EH A) → ℂ) :
    Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (gatesOf L)) ψ =
      fun f => ψ (Sum.elim (f ∘ Sum.inl) (L.foldr (fun o b => o.act b) (f ∘ Sum.inr))) := by
  rw [run_gl, gatesOf_map _ Sum.inr_injective, cm_gatesOf]
  · funext f
    rw [foldr_inr]
  · intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    have h' := hL o' ho'
    intro hc
    apply h'
    cases o' with
    | x t => exact hc
    | cnot c t => exact Sum.inr_injective hc
    | toff a b t =>
      rcases hc with hc | hc
      · exact Or.inl (Sum.inr_injective hc)
      · exact Or.inr (Sum.inr_injective hc)

lemma run_h (w : Fin n → Fin (KK ES EH)) (j : Fin n → XX ES EH A)
    (hj : ∀ i, (Sum.inr (w i) : XX ES EH A) = j i) (hinj : Function.Injective j)
    (ψ : Bits (XX ES EH A) → ℂ) :
    Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (hLay ES EH w)) ψ =
      lift j (hadamard (Fin n)) *ᵥ ψ := by
  rw [run_gl]
  have e : (hLay ES EH w).map (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A)) =
      (List.finRange n).map fun i => (.one (j i) uH : CG (XX ES EH A)) := by
    unfold hLay
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Gate.map, hj]
  rw [e]
  refine congrArg (· *ᵥ ψ) ?_
  exact (had_layer noOrc j hinj).trans (onWires_eq_lift _ _)

/-- A layer of controlled-`Z` gates multiplies by a sign. -/
lemma cz_apply {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} (c t : J → ι)
    (h : ∀ i, c i ≠ t i) (L : List J) (ψ : Bits ι → ℂ) (f : Bits ι) :
    (cm (L.map fun i => (.two (c i) (t i) uCZ : CG ι)) *ᵥ ψ) f =
      (L.map fun i => sgn (f (c i) * f (t i))).prod * ψ f := by
  have one : ∀ (i : J) (χ : Bits ι → ℂ) (g : Bits ι),
      ((Gate.two (c i) (t i) uCZ : CG ι).mat noOrc *ᵥ χ) g = sgn (g (c i) * g (t i)) * χ g := by
    intro i χ g
    unfold uCZ
    rw [COp.ctl2_apply _ _ (h i), Finset.sum_eq_single (g (t i))]
    · rw [Function.update_eq_self]
      congr 1
      unfold ctl
      rcases z2_cases (g (c i)) with a | a
      · rw [a, if_neg (by simp : ¬ (0 : ZMod 2) = 1), one_apply_eq, zero_mul, sgn_zero]
      · rw [a, if_pos rfl, one_mul]
        simp [Zm]
    · intro y _ hy
      have : ctl Zm (g (c i)) (g (t i)) y = 0 := by
        unfold ctl
        split_ifs
        · exact diagonal_apply_ne _ hy.symm
        · exact one_apply_ne hy.symm
      rw [this, zero_mul]
    · simp
  induction L generalizing ψ with
  | nil =>
    have e : cm (([] : List J).map fun i => (.two (c i) (t i) uCZ : CG ι)) = 1 := rfl
    rw [e, one_mulVec, List.map_nil, List.prod_nil, one_mul]
  | cons i L ih =>
    have e : cm ((i :: L).map fun i => (.two (c i) (t i) uCZ : CG ι)) =
        cm (L.map fun i => (.two (c i) (t i) uCZ : CG ι)) *
          (Gate.two (c i) (t i) uCZ : CG ι).mat noOrc := circMat_cons noOrc _ _
    rw [e, ← mulVec_mulVec, ih, one, List.map_cons, List.prod_cons]
    ring

lemma run_cz (c t : Fin n → Fin (KK ES EH)) (h : ∀ i, c i ≠ t i) (ψ : Bits (XX ES EH A) → ℂ) :
    Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (czLay ES EH c t)) ψ =
      fun f => sgn ((fun i => f (.inr (c i))) ⬝ᵥ (fun i => f (.inr (t i)))) * ψ f := by
  rw [run_gl]
  have e : (czLay ES EH c t).map (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A)) =
      (List.finRange n).map fun i =>
        (.two (.inr (c i)) (.inr (t i)) uCZ : CG (XX ES EH A)) := by
    unfold czLay
    rw [List.map_map]
    rfl
  rw [e]
  funext f
  rw [cz_apply (J := Fin n) (fun i => (.inr (c i) : XX ES EH A)) (fun i => .inr (t i))
    (fun i a => h i (Sum.inr_injective a))]
  congr 1
  unfold dotProduct
  rw [sgn_sum, ← List.ofFn_eq_map, List.prod_ofFn]

end gates

/-! ### the program -/

section prog

variable {n m : ℕ} {ES EH : BBExt n n m m n} {A : MSAdv n n m m}

noncomputable def cc (n : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ n)⁻¹

noncomputable def rS : A.W ⊕ Fin ES.k → RR ES EH A := Sum.map id (fun j => .inl (.inl j))
noncomputable def rH : A.W ⊕ Fin EH.k → RR ES EH A := Sum.map id (fun j => .inl (.inr j))

lemma rS_inj : Function.Injective (rS (ES := ES) (EH := EH) (A := A)) :=
  Sum.map_injective.2 ⟨Function.injective_id, fun _ _ h => Sum.inl_injective (Sum.inl_injective h)⟩
lemma rH_inj : Function.Injective (rH (ES := ES) (EH := EH) (A := A)) :=
  Sum.map_injective.2 ⟨Function.injective_id, fun _ _ h => Sum.inr_injective (Sum.inl_injective h)⟩

lemma tau_S : tau A (ES := ES) (EH := EH) (iS ES EH) = jr ES EH A ∘ rS := by
  funext x
  rcases x with x | x <;> rfl
lemma tau_H : tau A (ES := ES) (EH := EH) (iH ES EH) = jr ES EH A ∘ rH := by
  funext x
  rcases x with x | x <;> rfl

noncomputable def oS (i : Fin n) : RR ES EH A := rS (.inr (ES.out i))
noncomputable def oH (i : Fin n) : RR ES EH A := rH (.inr (EH.out i))

noncomputable def NS : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  lift rS (Qm A ES.impl (A.g1M 0) ES.prog)
noncomputable def NH : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  lift rH (Qm A EH.impl (A.g1M 1) EH.prog)
noncomputable def flg : RR ES EH A := .inr (.inr 0)
noncomputable def XfR : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  (Gate.one (flg (ES := ES) (EH := EH) (A := A)) uX : CG (RR ES EH A)).mat noOrc
noncomputable def MH : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ := NH * XfR

noncomputable def Dg (o : Fin n → RR ES EH A) (b : Bits (Fin n)) :
    Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  diagonal fun h => sgn (b ⬝ᵥ (h ∘ o))

noncomputable def Zr (b : Bits (Fin n)) : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  NSᴴ * Dg oS b * NS
noncomputable def Xr (a : Bits (Fin n)) : Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ :=
  MHᴴ * Dg oH a * MH

variable (hS : ES.Valid) (hH : EH.Valid) (hA : ∀ θ, ∀ g ∈ A.g1M θ, g.WellFormed)

include hS in
lemma invS_wf {k : ℕ} (E : BBExt n n m m n) (hE : E.Valid) (_ : k = 0 ∨ k ≠ 0) :
    ∀ g, ExtStep.gate g ∈ invProg E.prog → g.WellFormed := by
  intro g hg
  obtain ⟨s, hs, e⟩ := mem_invProg _ _ hg
  cases s with
  | gate g' =>
    cases e
    exact invG_wf g' (hE.prog_wf g' hs)
  | call θ inv c => cases e

include hS hH hA

/-- The standard-basis sandwich. -/
lemma sandwich_S (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ)
    (hg : Good ES EH A 0 (T ES EH A χ)) :
    Q713BCore.run ((extC ES EH).stepMat A) (progS ES EH) (T ES EH A χ) =
        T ES EH A (fun x h a b => (Zr b *ᵥ fun h' => χ x h' a b) h) ∧
      Good ES EH A 0 (T ES EH A (fun x h a b => (Zr b *ᵥ fun h' => χ x h' a b) h)) := by
  have hblk : ∀ (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
      (out : Fin (gOutLen m m o) → A.W), Function.Injective (Sum.elim inp out) →
      ∀ ψ : Bits (XX ES EH A) → ℂ, Good ES EH A 0 ψ →
        cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
          (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
        cm (qblk A (iS ES EH) inp out (ES.impl o)) *ᵥ ψ := by
    intro o inp out h ψ hψ
    have := implC_block o inp out h hS hH 0 ψ hψ
    rwa [if_pos rfl] at this
  have hτ : ∀ M, lift (tau A (ES := ES) (EH := EH) (iS ES EH)) M = lift (jr ES EH A) (lift rS M) :=
    fun M => by rw [tau_S, lift_lift (jr_inj ES EH A)]
  have run := fun (L : List (ExtStep ES.k)) (hL : ∀ g, ExtStep.gate g ∈ L → g.WellFormed)
      (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A 0 ψ) =>
    run_good ES (iS ES EH) (iS_inj ES EH) (iS_ne_fl ES EH) 0 0 (hA 0) hS hS hH hblk L hL ψ hψ
  have h1 := run ES.prog hS.prog_wf _ hg
  have e1 : lift (tau A (iS ES EH)) (Qm A ES.impl (A.g1M 0) ES.prog) *ᵥ T ES EH A χ =
      T ES EH A (fun x h a b => (NS *ᵥ fun h' => χ x h' a b) h) := by
    rw [hτ, op_r]
    rfl
  rw [e1] at h1
  set χ1 := fun x h a b => (NS (ES := ES) (EH := EH) (A := A) *ᵥ fun h' => χ x h' a b) h with hχ1
  have e2 : Q713BCore.run ((extC ES EH).stepMat A)
        (gl ES EH (czLay ES EH (cb ES EH) (outS ES EH))) (T ES EH A χ1) =
      T ES EH A (fun x h a b => (Dg oS b *ᵥ fun h' => χ1 x h' a b) h) := by
    rw [run_cz (cb ES EH) (outS ES EH) (fun i => (iS_ne_cb ES EH _ _).symm)]
    funext f
    unfold T Dg
    dsimp only
    rw [mulVec_diagonal]
    rfl
  set χ2 := fun x h a b => (Dg (oS (ES := ES) (EH := EH) (A := A)) b *ᵥ fun h' => χ1 x h' a b) h
    with hχ2
  have g2 : Good ES EH A 0 (T ES EH A χ2) := by
    intro f hf
    refine h1.2 f (fun h0 => hf ?_)
    rw [← e2, run_cz (cb ES EH) (outS ES EH) (fun i => (iS_ne_cb ES EH _ _).symm)]
    simp only [h0, mul_zero]
  have h3 := run (invProg ES.prog) (invS_wf hS (k := 0) ES hS (Or.inl rfl)) _ g2
  have e3 : lift (tau A (iS ES EH)) (Qm A ES.impl (A.g1M 0) (invProg ES.prog)) *ᵥ T ES EH A χ2 =
      T ES EH A (fun x h a b => (NSᴴ *ᵥ fun h' => χ2 x h' a b) h) := by
    rw [hτ, Qm_inv, ← lift_conjTranspose, op_r]
    rfl
  rw [e3] at h3
  have fin : (fun x h a b => ((NS (ES := ES) (EH := EH) (A := A))ᴴ *ᵥ fun h' => χ2 x h' a b) h) =
      fun x h a b => (Zr b *ᵥ fun h' => χ x h' a b) h := by
    funext x h a b
    unfold Zr
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [fin] at h3
  refine ⟨?_, h3.2⟩
  unfold progS
  rw [Q713BCore.run_append, Q713BCore.run_append, h1.1, e2, h3.1]

/-- The Hadamard-basis sandwich. -/
lemma sandwich_H (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ)
    (hg : Good ES EH A 0 (T ES EH A χ)) :
    Q713BCore.run ((extC ES EH).stepMat A) (progH ES EH) (T ES EH A χ) =
      T ES EH A (fun x h a b => (Xr a *ᵥ fun h' => χ x h' a b) h) := by
  have hblk : ∀ (o : GOrc) (inp : Fin (gInLen (n + n + n) o) → A.W)
      (out : Fin (gOutLen m m o) → A.W), Function.Injective (Sum.elim inp out) →
      ∀ ψ : Bits (XX ES EH A) → ℂ, Good ES EH A 1 ψ →
        cm ((implC ES EH o).map (Gate.map (Sum.elim (fun j => (.inl (.inr (inp j)) : XX ES EH A))
          (Sum.elim (fun j => .inl (.inr (out j))) .inr)))) *ᵥ ψ =
        cm (qblk A (iH ES EH) inp out (EH.impl o)) *ᵥ ψ := by
    intro o inp out h ψ hψ
    have := implC_block o inp out h hS hH 1 ψ hψ
    rwa [if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)] at this
  have hτ : ∀ M, lift (tau A (ES := ES) (EH := EH) (iH ES EH)) M = lift (jr ES EH A) (lift rH M) :=
    fun M => by rw [tau_H, lift_lift (jr_inj ES EH A)]
  have run := fun (L : List (ExtStep EH.k)) (hL : ∀ g, ExtStep.gate g ∈ L → g.WellFormed)
      (ψ : Bits (XX ES EH A) → ℂ) (hψ : Good ES EH A 1 ψ) =>
    run_good EH (iH ES EH) (iH_inj ES EH) (iH_ne_fl ES EH) 1 1 (hA 1) hH hS hH hblk L hL ψ hψ
  have xrun : ∀ χ' : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ,
      Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH [xF ES EH]) (T ES EH A χ') =
        T ES EH A (fun x h a b => (XfR *ᵥ fun h' => χ' x h' a b) h) := by
    intro χ'
    rw [run_gl]
    have e : cm (([xF ES EH] : List (CG (Fin (KK ES EH)))).map
        (Gate.map (Sum.inr : Fin (KK ES EH) → XX ES EH A))) = lift (jr ES EH A) XfR := by
      show cm [(Gate.one (wF ES EH A 0) uX : CG (XX ES EH A))] = _
      rw [cm_one]
      unfold XfR
      rw [← gate_map_mat (jr_inj ES EH A)]
      rfl
    rw [e, op_r]
  set χ0 := fun x h a b => (XfR (ES := ES) (EH := EH) (A := A) *ᵥ fun h' => χ x h' a b) h with hχ0
  have g0 : Good ES EH A 1 (T ES EH A χ0) := by
    intro f hf
    rw [← xrun, run_gl] at hf
    change (cm [(Gate.one (wF ES EH A 0) uX : CG (XX ES EH A))] *ᵥ T ES EH A χ) f ≠ 0 at hf
    rw [cm_one, x_apply] at hf
    have := hg _ hf
    have an := wF_anc (ES := ES) (EH := EH) (A := A)
    rw [Function.update_self, Function.update_of_ne an.F1.symm,
      Function.update_of_ne an.F2.symm] at this
    refine ⟨?_, this.2.1, this.2.2⟩
    have k : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
    exact k _ this.1
  have h1 := run EH.prog hH.prog_wf _ g0
  have e1 : lift (tau A (iH ES EH)) (Qm A EH.impl (A.g1M 1) EH.prog) *ᵥ T ES EH A χ0 =
      T ES EH A (fun x h a b => (NH *ᵥ fun h' => χ0 x h' a b) h) := by
    rw [hτ, op_r]
    rfl
  rw [e1] at h1
  set χ1 := fun x h a b => (NH (ES := ES) (EH := EH) (A := A) *ᵥ fun h' => χ0 x h' a b) h with hχ1
  have e2 : Q713BCore.run ((extC ES EH).stepMat A)
        (gl ES EH (czLay ES EH (ca ES EH) (outH ES EH))) (T ES EH A χ1) =
      T ES EH A (fun x h a b => (Dg oH a *ᵥ fun h' => χ1 x h' a b) h) := by
    rw [run_cz (ca ES EH) (outH ES EH) (fun i => (iH_ne_ca ES EH _ _).symm)]
    funext f
    unfold T Dg
    dsimp only
    rw [mulVec_diagonal]
    rfl
  set χ2 := fun x h a b => (Dg (oH (ES := ES) (EH := EH) (A := A)) a *ᵥ fun h' => χ1 x h' a b) h
    with hχ2
  have g2 : Good ES EH A 1 (T ES EH A χ2) := by
    intro f hf
    refine h1.2 f (fun h0 => hf ?_)
    rw [← e2, run_cz (ca ES EH) (outH ES EH) (fun i => (iH_ne_ca ES EH _ _).symm)]
    simp only [h0, mul_zero]
  have h3 := run (invProg EH.prog) (invS_wf hS (k := 0) EH hH (Or.inl rfl)) _ g2
  have e3 : lift (tau A (iH ES EH)) (Qm A EH.impl (A.g1M 1) (invProg EH.prog)) *ᵥ T ES EH A χ2 =
      T ES EH A (fun x h a b => (NHᴴ *ᵥ fun h' => χ2 x h' a b) h) := by
    rw [hτ, Qm_inv, ← lift_conjTranspose, op_r]
    rfl
  rw [e3] at h3
  unfold progH
  rw [Q713BCore.run_append, Q713BCore.run_append, Q713BCore.run_append, Q713BCore.run_append,
    xrun, h1.1, e2, h3.1, xrun]
  have hX : (XfR (ES := ES) (EH := EH) (A := A))ᴴ = XfR := by
    unfold XfR
    rw [gate_conjT]
    have : (uX)⁻¹ = (uX : Matrix.unitaryGroup (Bits (Fin 1)) ℂ) := by
      refine inv_eq_of_mul_eq_one_left (Subtype.ext ?_)
      show oneMat Xm * oneMat Xm = 1
      have h2 : Xm * Xm = 1 := by
        ext a b
        rw [mul_apply, sum_z2]
        rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
          simp [Xm, Matrix.one_apply, z2_11]
      have h3 : (Xm)ᴴ = Xm := by
        ext a b
        rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
          simp [Xm, z2_11]
      have h4 := Matrix.mem_unitaryGroup_iff'.1 (oneMat_unitary Xm Xm_unitary)
      have h5 : star (oneMat Xm) = oneMat Xm := by
        ext x y
        show star (Xm (y 0) (x 0)) = Xm (x 0) (y 0)
        exact congrFun (congrFun h3 (x 0)) (y 0)
      rwa [h5] at h4
    show (Gate.one _ (uX)⁻¹ : CG (RR ES EH A)).mat noOrc = _
    rw [this]
  congr 1
  funext x h a b
  unfold Xr MH
  rw [conjTranspose_mul, hX]
  show (XfR *ᵥ (NHᴴ *ᵥ (Dg oH a *ᵥ (NH *ᵥ (XfR *ᵥ fun h' => χ x h' a b))))) h = _
  simp only [mulVec_mulVec, Matrix.mul_assoc]

omit hS hH hA

/-! ### the output -/

variable (φ : Bits (Fin n ⊕ A.W) → ℂ) (sk : SK (n + n + n) → ZMod 2)

noncomputable def a0 : Bits (Fin (KK ES EH)) := Function.extend (extC ES EH).skW sk 0
noncomputable def a1 : Bits (Fin (KK ES EH)) := exec (copyOps ES EH) (a0 sk)
noncomputable def bB : Bits (B0 ES EH) := fun b => a1 sk (en ES EH (.inl b))
noncomputable def psi0 (x : Bits (Fin n)) (h : Bits (RR ES EH A)) : ℂ :=
  φ (Sum.elim x (h ∘ Sum.inl)) * (if h ∘ Sum.inr = bB (ES := ES) (EH := EH) sk then 1 else 0)

lemma a1_eq (w : Fin (KK ES EH)) :
    a1 (ES := ES) (EH := EH) sk w = a0 sk w +
      ((Finset.univ : Finset (SK (n + n + n))).toList.map fun s =>
        if iH ES EH (EH.skW s) = w then a0 sk (iS ES EH (ES.skW s)) else 0).sum := by
  unfold a1
  rw [exec_sum]
  · unfold copyOps
    dsimp only
    rw [List.map_map]
    rfl
  · intro o ho o' ho'
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 ho
    obtain ⟨s', _, rfl⟩ := List.mem_map.1 ho'
    exact fun e : iH ES EH _ = iS ES EH _ => iS_ne_iH ES EH _ _ e.symm

lemma a1_notH (w : Fin (KK ES EH)) (hw : ∀ j, iH ES EH j ≠ w) :
    a1 (ES := ES) (EH := EH) sk w = a0 sk w := by
  rw [a1_eq, List.sum_eq_zero, add_zero]
  intro z hz
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hz
  rw [if_neg (hw _)]

lemma a0_off (w : Fin (KK ES EH)) (hw : ∀ j, iS ES EH j ≠ w) :
    a0 (ES := ES) (EH := EH) sk w = 0 := by
  unfold a0
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨s, e⟩
    exact hw _ e

include hS in
lemma a0_S (j : Fin ES.k) :
    a0 (ES := ES) (EH := EH) sk (iS ES EH j) = Function.extend ES.skW sk 0 j := by
  unfold a0
  have e : (extC ES EH).skW = iS ES EH ∘ ES.skW := rfl
  rw [e]
  by_cases h : ∃ s, ES.skW s = j
  · obtain ⟨s, rfl⟩ := h
    rw [hS.skW_inj.extend_apply]
    exact ((iS_inj ES EH).comp hS.skW_inj).extend_apply sk 0 s
  · rw [Function.extend_apply' (f := ES.skW) _ _ _ h, Function.extend_apply']
    · rfl
    · rintro ⟨s, e⟩
      exact h ⟨s, iS_inj ES EH e⟩

include hS in
lemma a1_S (j : Fin ES.k) :
    a1 (ES := ES) (EH := EH) sk (iS ES EH j) = Function.extend ES.skW sk 0 j := by
  rw [a1_notH _ _ (fun k => (iS_ne_iH ES EH j k).symm), a0_S hS]

include hS hH in
lemma a1_H (j : Fin EH.k) :
    a1 (ES := ES) (EH := EH) sk (iH ES EH j) = Function.extend EH.skW sk 0 j := by
  rw [a1_eq, a0_off _ _ (fun k => iS_ne_iH ES EH k j), zero_add]
  have e : ∀ s, a0 (ES := ES) (EH := EH) sk (iS ES EH (ES.skW s)) = sk s := fun s => by
    rw [a0_S hS, hS.skW_inj.extend_apply]
  simp only [e, (iH_inj ES EH).eq_iff]
  rw [Finset.sum_map_toList]
  by_cases h : ∃ s, EH.skW s = j
  · obtain ⟨s, rfl⟩ := h
    simp only [hH.skW_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hH.skW_inj.extend_apply]
  · rw [Function.extend_apply' (f := EH.skW) _ _ _ h, Finset.sum_eq_zero]
    · rfl
    · intro s _
      rw [if_neg (fun e => h ⟨s, e⟩)]

lemma a1_fl (t : Fin 3) : a1 (ES := ES) (EH := EH) sk (fl ES EH t) = 0 := by
  rw [a1_notH _ _ (fun k => iH_ne_fl ES EH k t), a0_off _ _ (fun k => iS_ne_fl ES EH k t)]

lemma a1_ca (i : Fin n) : a1 (ES := ES) (EH := EH) sk (ca ES EH i) = 0 := by
  rw [a1_notH _ _ (fun k => iH_ne_ca ES EH k i), a0_off _ _ (fun k => iS_ne_ca ES EH k i)]

lemma a1_cb (i : Fin n) : a1 (ES := ES) (EH := EH) sk (cb ES EH i) = 0 := by
  rw [a1_notH _ _ (fun k => iH_ne_cb ES EH k i), a0_off _ _ (fun k => iS_ne_cb ES EH k i)]

lemma anc_eq_T :
    (anc φ (a1 (ES := ES) (EH := EH) sk) : Bits (XX ES EH A) → ℂ) =
      T ES EH A (fun x h a b => psi0 φ sk x h * (if a = 0 then 1 else 0) *
        (if b = 0 then 1 else 0)) := by
  funext f
  unfold anc T psi0
  have e1 : f ∘ Sum.inl = Sum.elim (f ∘ jx ES EH A) ((f ∘ jr ES EH A) ∘ Sum.inl) := by
    funext q
    rcases q with q | q <;> rfl
  dsimp only
  rw [← e1, mul_assoc, mul_assoc]
  refine congrArg (φ (f ∘ Sum.inl) * ·) ?_
  have iff : f ∘ Sum.inr = a1 (ES := ES) (EH := EH) sk ↔
      (f ∘ jr ES EH A) ∘ Sum.inr = bB sk ∧ f ∘ ja ES EH A = 0 ∧ f ∘ jb ES EH A = 0 := by
    constructor
    · intro h
      refine ⟨funext fun b => ?_, funext fun i => ?_, funext fun i => ?_⟩
      · exact congrFun h (en ES EH (.inl b))
      · exact (congrFun h (ca ES EH i)).trans (a1_ca sk i)
      · exact (congrFun h (cb ES EH i)).trans (a1_cb sk i)
    · rintro ⟨h1, h2, h3⟩
      funext q
      obtain ⟨y, rfl⟩ := (en ES EH).surjective q
      rcases y with b | i | i
      · exact congrFun h1 b
      · exact (congrFun h2 i).trans (a1_ca sk i).symm
      · exact (congrFun h3 i).trans (a1_cb sk i).symm
  simp only [iff, ite_and]
  split_ifs <;> simp

lemma had_zero (u : ℂ) (a : Bits (Fin n)) :
    (hadamard (Fin n) *ᵥ fun a' => u * (if a' = 0 then 1 else 0)) a = cc n * u := by
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single 0]
  · simp [hadamard, cc, sgn_zero]
  · intro b _ hb
    dsimp only
    rw [if_neg hb, mul_zero, mul_zero]
  · simp

lemma run_cn (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (gatesOf (cnOps ES EH))) (T ES EH A χ) =
      T ES EH A (fun x h a b => χ x h (a + b) b) := by
  rw [run_ops _ cn_valid]
  funext f
  set g := (cnOps ES EH).foldr (fun o b => o.act b) (f ∘ Sum.inr) with hg
  have gval : ∀ w, g w = (f ∘ Sum.inr) w +
      ((List.finRange n).reverse.map fun i =>
        if ca ES EH i = w then f (.inr (cb ES EH i)) else 0).sum := by
    intro w
    have e : g = exec (cnOps ES EH).reverse (f ∘ Sum.inr) := by
      rw [hg]
      unfold exec
      rw [List.foldl_reverse]
    rw [e, exec_sum]
    · unfold cnOps
      dsimp only
      rw [← List.map_reverse, List.map_map]
      rfl
    · intro o ho o' ho'
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ho)
      obtain ⟨s', _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ho')
      exact fun e : ca ES EH _ = cb ES EH _ => ca_ne_cb ES EH _ _ e
  have goff : ∀ w, (∀ i, ca ES EH i ≠ w) → g w = f (.inr w) := by
    intro w hw
    rw [gval, List.sum_eq_zero, add_zero]
    · rfl
    · intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
      rw [if_neg (hw i)]
  have gca : ∀ i, g (ca ES EH i) = f (.inr (ca ES EH i)) + f (.inr (cb ES EH i)) := by
    intro i
    rw [gval, List.map_reverse, List.sum_reverse]
    congr 1
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    simp only [(ca_inj ES EH).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold T
  have e1 : Sum.elim (f ∘ Sum.inl) g ∘ jx ES EH A = f ∘ jx ES EH A := rfl
  have e2 : Sum.elim (f ∘ Sum.inl) g ∘ jr ES EH A = f ∘ jr ES EH A := by
    funext r
    rcases r with r | r
    · rfl
    · refine goff _ (fun i e => ?_)
      have := (en ES EH).injective e
      cases this
  have e3 : Sum.elim (f ∘ Sum.inl) g ∘ ja ES EH A = f ∘ ja ES EH A + f ∘ jb ES EH A :=
    funext fun i => gca i
  have e4 : Sum.elim (f ∘ Sum.inl) g ∘ jb ES EH A = f ∘ jb ES EH A :=
    funext fun i => goff _ (fun j => ca_ne_cb ES EH j i)
  rw [e1, e2, e3, e4]

noncomputable def chiF (x : Bits (Fin n)) (h : Bits (RR ES EH A)) (a b : Bits (Fin n)) : ℂ :=
  ∑ b' : Bits (Fin n), cc n * sgn (b ⬝ᵥ b') *
    (cc n * cc n * ((Xr (a + b) * Zr b') *ᵥ psi0 φ sk x) h)

include hS hH hA in
lemma run_prog :
    Q713BCore.run ((extC ES EH).stepMat A) (progC ES EH) (anc φ (a0 sk)) =
      T ES EH A (chiF (ES := ES) (EH := EH) (A := A) φ sk) := by
  have hcopy : Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (gatesOf (copyOps ES EH)))
      (anc φ (a0 sk) : Bits (XX ES EH A) → ℂ) = anc φ (a1 sk) := by
    rw [run_ops _ copy_valid]
    funext f
    unfold anc
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine congrArg (φ (f ∘ Sum.inl) * ·) (if_congr ?_ rfl rfl)
    rw [foldr_eq_iff _ copy_valid]
    rfl
  have hha := run_h (A := A) (ES := ES) (EH := EH) (ca ES EH) (ja ES EH A) (fun _ => rfl)
    (ja_inj ES EH A)
  have hhb := run_h (A := A) (ES := ES) (EH := EH) (cb ES EH) (jb ES EH A) (fun _ => rfl)
    (jb_inj ES EH A)
  set χ2 : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ :=
    fun x h _ _ => cc n * cc n * psi0 φ sk x h with hχ2
  have hH1 : Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (hLay ES EH (cb ES EH)))
      (Q713BCore.run ((extC ES EH).stepMat A) (gl ES EH (hLay ES EH (ca ES EH)))
        (anc φ (a1 sk))) = T ES EH A χ2 := by
    rw [anc_eq_T, hha, op_a, hhb, op_b]
    congr 1
    funext x h a b
    have h1 : ∀ b' : Bits (Fin n), (hadamard (Fin n) *ᵥ fun a' =>
        psi0 φ sk x h * (if a' = 0 then (1 : ℂ) else 0) * (if b' = 0 then 1 else 0)) a =
        (cc n * psi0 (ES := ES) (EH := EH) φ sk x h) * (if b' = 0 then 1 else 0) := by
      intro b'
      have : (fun a' : Bits (Fin n) => psi0 (ES := ES) (EH := EH) φ sk x h *
          (if a' = 0 then (1 : ℂ) else 0) * (if b' = 0 then 1 else 0)) =
          fun a' => (psi0 (ES := ES) (EH := EH) φ sk x h * (if b' = 0 then 1 else 0)) *
            (if a' = 0 then 1 else 0) := by
        funext a'
        ring
      rw [this, had_zero]
      ring
    simp_rw [h1]
    rw [had_zero, hχ2]
    ring
  have good2 : Good ES EH A 0 (T ES EH A χ2) := by
    intro f hf
    have h1 : (f ∘ jr ES EH A) ∘ Sum.inr = bB sk := by
      by_contra hc
      apply hf
      simp only [T, hχ2, psi0, if_neg hc, mul_zero]
    have h2 : ∀ t : Fin 3, f (wF ES EH A t) = 0 := fun t =>
      (congrFun h1 (.inr t)).trans (a1_fl sk t)
    exact ⟨h2 0, h2 1, h2 2⟩
  obtain ⟨s1, s2⟩ := sandwich_S hS hH hA χ2 good2
  have s3 := sandwich_H hS hH hA _ s2
  unfold progC
  simp only [Q713BCore.run_append]
  rw [hcopy, hH1, s1, s3, hhb, op_b, run_cn]
  congr 1
  funext x h a b
  unfold chiF
  refine Finset.sum_congr rfl fun b' _ => ?_
  have e : (Xr (ES := ES) (EH := EH) (A := A) (a + b) *ᵥ
        fun h' => (Zr b' *ᵥ fun h'' => χ2 x h'' (a + b) b') h') =
      (cc n * cc n) • ((Xr (a + b) * Zr b') *ᵥ psi0 φ sk x) := by
    have : (fun h'' => χ2 x h'' (a + b) b') = (cc n * cc n) • psi0 (ES := ES) (EH := EH) φ sk x :=
      rfl
    rw [this, mulVec_smul]
    show Xr (a + b) *ᵥ ((cc n * cc n) • (Zr b' *ᵥ psi0 φ sk x)) = _
    rw [mulVec_smul, mulVec_mulVec]
  refine (congrArg (hadamard (Fin n) b b' * ·) (congrFun e h)).trans ?_
  simp only [hadamard, Fintype.card_fin, cc, Pi.smul_apply, smul_eq_mul]

end prog

end QubitTracking.Dev.Q713L
end

section
/-! The per-sample analysis of Theorem 7.9. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

lemma sum_split {α β γ M : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [AddCommMonoid M] (e : α ⊕ β ≃ γ) (G : Bits α → Bits β → M) :
    ∑ f : Bits γ, G (f ∘ e ∘ Sum.inl) (f ∘ e ∘ Sum.inr) = ∑ x, ∑ w, G x w := by
  let E : Bits γ ≃ Bits α × Bits β :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow α β (ZMod 2))
  have h := Equiv.sum_comp E (fun p => G p.1 p.2)
  refine Eq.trans h ?_
  rw [Fintype.sum_prod_type]

lemma sum_fixed {D C R : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (e : D ⊕ C ≃ R) (g0 : Bits C) (G : Bits D → ℝ) :
    ∑ h : Bits R, (if h ∘ e ∘ Sum.inr = g0 then G (h ∘ e ∘ Sum.inl) else 0) = ∑ w, G w := by
  rw [sum_split e (fun w c => if c = g0 then G w else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ g0, if_pos (Finset.mem_univ _)]

/-! ### the numerator of the EPR fidelity -/

section epr

variable {n m : ℕ} {ES EH : BBExt n n m m n} {A : MSAdv n n m m}

noncomputable def wEPR : Fin (n + n) → XX ES EH A := Fin.append (jx ES EH A) (jb ES EH A)

lemma wEPR_inj : Function.Injective (wEPR (ES := ES) (EH := EH) (A := A)) := by
  intro a b h
  unfold wEPR at h
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left] at h
      rw [jx_inj ES EH A h]
    | right j =>
      rw [Fin.append_left, Fin.append_right] at h
      exact absurd h (jx_jb ES EH A _ _)
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Fin.append_right, Fin.append_left] at h
      exact absurd h.symm (jx_jb ES EH A _ _)
    | right j =>
      rw [Fin.append_right, Fin.append_right] at h
      rw [jb_inj ES EH A h]

lemma cc_star (k : ℕ) : star (cc k) = cc k := by
  unfold cc
  rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]

noncomputable def Sx (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ)
    (h : Bits (RR ES EH A)) (a : Bits (Fin n)) : ℂ :=
  ∑ x, cc n * χ x h a x

lemma epr_apply (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ)
    (f : Bits (XX ES EH A)) :
    (onWires wEPR (proj (BBExt.eprBits n)) *ᵥ T ES EH A χ) f =
      BBExt.eprBits n (f ∘ wEPR) * Sx χ (f ∘ jr ES EH A) (f ∘ ja ES EH A) := by
  rw [onWires_eq_lift, lift_mulVec wEPR_inj]
  rw [← Equiv.sum_comp (Fin.appendEquiv n n)]
  rw [Fintype.sum_prod_type]
  have key : ∀ y1 y2 : Bits (Fin n),
      proj (BBExt.eprBits n) (f ∘ wEPR) (Fin.appendEquiv n n (y1, y2)) *
        T ES EH A χ (ext' wEPR (Fin.appendEquiv n n (y1, y2)) f) =
      BBExt.eprBits n (f ∘ wEPR) *
        (if y1 = y2 then cc n * χ y1 (f ∘ jr ES EH A) (f ∘ ja ES EH A) y2 else 0) := by
    intro y1 y2
    set y := Fin.appendEquiv n n (y1, y2) with hy
    have yl : ∀ i, y (Fin.castAdd n i) = y1 i := fun i => Fin.append_left y1 y2 i
    have yr : ∀ i, y (Fin.natAdd n i) = y2 i := fun i => Fin.append_right y1 y2 i
    have e1 : ext' wEPR y f ∘ jx ES EH A = y1 := by
      funext i
      have : jx ES EH A i = wEPR (Fin.castAdd n i) := (Fin.append_left _ _ i).symm
      show ext' wEPR y f (jx ES EH A i) = y1 i
      rw [this, ext'_at wEPR_inj, yl]
    have e2 : ext' wEPR y f ∘ jb ES EH A = y2 := by
      funext i
      have : jb ES EH A i = wEPR (Fin.natAdd n i) := (Fin.append_right _ _ i).symm
      show ext' wEPR y f (jb ES EH A i) = y2 i
      rw [this, ext'_at wEPR_inj, yr]
    have e3 : ext' wEPR y f ∘ jr ES EH A = f ∘ jr ES EH A := by
      refine ext'_away _ _ (fun i j => ?_) _ _
      unfold wEPR
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left]; exact (jx_jr ES EH A _ _).symm
      | right j => rw [Fin.append_right]; exact jr_jb ES EH A _ _
    have e4 : ext' wEPR y f ∘ ja ES EH A = f ∘ ja ES EH A := by
      refine ext'_away _ _ (fun i j => ?_) _ _
      unfold wEPR
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left]; exact (jx_ja ES EH A _ _).symm
      | right j => rw [Fin.append_right]; exact ja_jb ES EH A _ _
    have ey : BBExt.eprBits n y = if y1 = y2 then cc n else 0 := by
      unfold BBExt.eprBits
      have : (∀ i : Fin n, y (Fin.castAdd n i) = y (Fin.natAdd n i)) ↔ y1 = y2 := by
        simp only [yl, yr, funext_iff]
      simp only [this]
      rfl
    unfold proj T
    rw [e1, e2, e3, e4, ey]
    split_ifs
    · rw [cc_star]; ring
    · simp
  simp only [key]
  unfold Sx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

lemma epr_num (χ : Bits (Fin n) → Bits (RR ES EH A) → Bits (Fin n) → Bits (Fin n) → ℂ) :
    (inner' (T ES EH A χ) (onWires wEPR (proj (BBExt.eprBits n)) *ᵥ T ES EH A χ)).re =
      ∑ h, ∑ a, Complex.normSq (Sx χ h a) := by
  have key : inner' (T ES EH A χ) (onWires wEPR (proj (BBExt.eprBits n)) *ᵥ T ES EH A χ) =
      ∑ h, ∑ a, star (Sx χ h a) * Sx χ h a := by
    unfold inner'
    have e1 : ∀ f : Bits (XX ES EH A), star (T ES EH A χ f) *
          (onWires wEPR (proj (BBExt.eprBits n)) *ᵥ T ES EH A χ) f =
        (fun x h a b => star (χ x h a b) * ((if x = b then cc n else 0) * Sx χ h a))
          (f ∘ jx ES EH A) (f ∘ jr ES EH A) (f ∘ ja ES EH A) (f ∘ jb ES EH A) := by
      intro f
      rw [epr_apply]
      have : BBExt.eprBits n (f ∘ wEPR (ES := ES) (EH := EH) (A := A)) =
          if f ∘ jx ES EH A = f ∘ jb ES EH A then cc n else 0 := by
        unfold BBExt.eprBits
        have h : (∀ i : Fin n, (f ∘ wEPR (ES := ES) (EH := EH) (A := A)) (Fin.castAdd n i) =
              (f ∘ wEPR (ES := ES) (EH := EH) (A := A)) (Fin.natAdd n i)) ↔
            f ∘ jx ES EH A = f ∘ jb ES EH A := by
          simp only [Function.comp, wEPR, Fin.append_left, Fin.append_right, funext_iff]
        simp only [h]
        rfl
      rw [this]
      rfl
    simp only [e1]
    rw [sum_coords ES EH A (fun x h a b =>
      star (χ x h a b) * ((if x = b then cc n else 0) * Sx χ h a))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ x : Bits (Fin n), (∑ b, star (χ x h a b) * ((if x = b then cc n else 0) * Sx χ h a)) =
        star (cc n * χ x h a x) * Sx χ h a := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl, star_mul', cc_star]; ring
      · intro b _ hb
        rw [if_neg hb.symm, zero_mul, mul_zero]
      · simp
    simp only [this]
    rw [← Finset.sum_mul, ← star_sum]
    rfl
  rw [key, Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

end epr

/-! ### the success numerators of the two extractors -/

section nums

variable {n m : ℕ} (E : BBExt n n m m n) (B : MSAdv n n m m)

noncomputable def uu (φ : Bits (Fin n ⊕ B.W) → ℂ) (a : Bits (Fin E.k)) (x : Bits (Fin n))
    (w : Bits (B.W ⊕ Fin E.k)) : ℂ :=
  φ (Sum.elim x (w ∘ Sum.inl)) * (if w ∘ Sum.inr = a then 1 else 0)

noncomputable def sN (Q : Matrix (Bits (B.W ⊕ Fin E.k)) (Bits (B.W ⊕ Fin E.k)) ℂ)
    (u : Bits (Fin n) → Bits (B.W ⊕ Fin E.k) → ℂ) : ℝ :=
  ∑ x : Bits (Fin n), ∑ w : Bits (B.W ⊕ Fin E.k),
    if w ∘ (Sum.inr ∘ E.out) = x then Complex.normSq ((Q *ᵥ u x) w) else 0

noncomputable def hU (u : Bits (Fin n) → Bits (B.W ⊕ Fin E.k) → ℂ) (x : Bits (Fin n)) :
    Bits (B.W ⊕ Fin E.k) → ℂ :=
  ∑ a, hadamard (Fin n) x a • u a

def eX : Fin n ⊕ (B.W ⊕ Fin E.k) ≃ (Fin n ⊕ B.W) ⊕ Fin E.k := (Equiv.sumAssoc _ _ _).symm

noncomputable def ask (ω : GSample n n m m) : Bits (Fin E.k) :=
  Function.extend E.skW (BBExt.skVal ω) 0

lemma ext_iff {α β : Type} (f : α → β) (hf : Function.Injective f) (v : α → ZMod 2)
    (g : Bits β) :
    ((∀ j, g (f j) = v j) ∧ (∀ x, (∀ j, f j ≠ x) → g x = 0)) ↔ g = Function.extend f v 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    funext x
    by_cases h : ∃ j, f j = x
    · obtain ⟨j, rfl⟩ := h
      rw [hf.extend_apply, h1]
    · rw [Function.extend_apply' _ _ _ h, h2 x (fun j e => h ⟨j, e⟩)]
      rfl
  · rintro rfl
    refine ⟨fun j => hf.extend_apply _ _ _, fun x hx => ?_⟩
    rw [Function.extend_apply' _ _ _ (fun ⟨j, e⟩ => hx j e)]
    rfl

lemma output_red (hE : E.Valid) (mode : GameMode) (ω : GSample n n m m)
    (gsB : GCirc B.W (n + n + n) m m) (hB : ∀ θ, B.g1M θ = gsB)
    (f : Bits ((Fin n ⊕ B.W) ⊕ Fin E.k)) :
    (E.output B mode ω : Bits ((Fin n ⊕ B.W) ⊕ Fin E.k) → ℂ) f =
      (Qm B E.impl gsB E.prog *ᵥ uu E B (B.afterM0 mode ω) (ask E ω) (f ∘ eX E B ∘ Sum.inl))
        (f ∘ eX E B ∘ Sum.inr) := by
  have hσ : Function.Injective (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) (id : Fin E.k → Fin E.k)) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩
  rw [output_eq E B mode ω (ask E ω) (fun g => ext_iff E.skW hE.skW_inj _ g),
    run_red E B gsB hB]
  refine (lift_mulVec hσ _ _ _).trans ?_
  have e1 : f ∘ Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id = f ∘ eX E B ∘ Sum.inr := by
    funext q
    rcases q with q | q <;> rfl
  rw [e1]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine congrArg (Qm B E.impl gsB E.prog (f ∘ eX E B ∘ Sum.inr) y * ·) ?_
  unfold anc uu
  have a1 : ext' (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id) y f ∘ Sum.inl =
      Sum.elim (f ∘ eX E B ∘ Sum.inl) (y ∘ Sum.inl) := by
    funext q
    rcases q with i | w
    · refine ext'_off _ _ _ _ (fun j => ?_)
      rcases j with j | j <;> simp
    · exact ext'_at hσ y f (.inl w)
  have a2 : ext' (Sum.map (Sum.inr : B.W → Fin n ⊕ B.W) id) y f ∘ Sum.inr = y ∘ Sum.inr := by
    funext j
    exact ext'_at hσ y f (.inr j)
  rw [a1, a2]

lemma std_eq (hE : E.Valid) (mode : GameMode) (ω : GSample n n m m)
    (gsB : GCirc B.W (n + n + n) m m) (hB : ∀ θ, B.g1M θ = gsB) :
    stdNum E B mode ω =
      sN E B (Qm B E.impl gsB E.prog) (uu E B (B.afterM0 mode ω) (ask E ω)) := by
  classical
  unfold stdNum sN
  rw [← sum_split (eX E B)]
  refine Finset.sum_congr rfl fun f _ => ?_
  have c : (∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr (E.out i))) ↔
      (f ∘ eX E B ∘ Sum.inr) ∘ (Sum.inr ∘ E.out) = f ∘ eX E B ∘ Sum.inl := by
    rw [funext_iff]
    exact forall_congr' fun i => eq_comm
  refine if_congr c ?_ rfl
  exact congrArg Complex.normSq (output_red E B hE mode ω gsB hB f)

lemma had_eq (hE : E.Valid) (mode : GameMode) (ω : GSample n n m m)
    (gsB : GCirc B.W (n + n + n) m m) (hB : ∀ θ, B.g1M θ = gsB) :
    hadNum E B mode ω =
      sN E B (Qm B E.impl gsB E.prog) (hU E B (uu E B (B.afterM0 mode ω) (ask E ω))) := by
  classical
  unfold hadNum sN
  rw [← sum_split (eX E B)]
  refine Finset.sum_congr rfl fun f _ => ?_
  have c : (∀ i, f (Sum.inl (Sum.inl i)) = f (Sum.inr (E.out i))) ↔
      (f ∘ eX E B ∘ Sum.inr) ∘ (Sum.inr ∘ E.out) = f ∘ eX E B ∘ Sum.inl := by
    rw [funext_iff]
    exact forall_congr' fun i => eq_comm
  refine if_congr c ?_ rfl
  refine congrArg Complex.normSq ?_
  set w : Fin n → (Fin n ⊕ B.W) ⊕ Fin E.k := fun i => .inl (.inl i) with hw
  have winj : Function.Injective w := fun a b h => Sum.inl_injective (Sum.inl_injective h)
  show (onWires w (hadamard (Fin n)) *ᵥ (E.output B mode ω :
    Bits ((Fin n ⊕ B.W) ⊕ Fin E.k) → ℂ)) f = _
  rw [onWires_eq_lift, lift_mulVec winj]
  unfold hU
  rw [mulVec_sum]
  simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : f ∘ w = f ∘ eX E B ∘ Sum.inl := rfl
  rw [e1]
  refine congrArg (hadamard (Fin n) (f ∘ eX E B ∘ Sum.inl) a * ·) ?_
  rw [output_red E B hE mode ω gsB hB]
  have a1 : ext' w a f ∘ eX E B ∘ Sum.inl = a := by
    funext i
    exact ext'_at winj a f i
  have a2 : ext' w a f ∘ eX E B ∘ Sum.inr = f ∘ eX E B ∘ Sum.inr := by
    funext q
    refine ext'_off _ _ _ _ (fun j => ?_)
    rcases q with q | q <;> simp [hw, eX]
  rw [a1, a2]

end nums

/-! ### one sample -/

section sample

variable {n m : ℕ} {ES EH : BBExt n n m m n} {A : MSAdv n n m m}

noncomputable def QS : Matrix (Bits (A.W ⊕ Fin ES.k)) (Bits (A.W ⊕ Fin ES.k)) ℂ :=
  Qm A ES.impl (A.g1M 0) ES.prog
noncomputable def QH : Matrix (Bits (A.W ⊕ Fin EH.k)) (Bits (A.W ⊕ Fin EH.k)) ℂ :=
  Qm A EH.impl (A.g1M 1) EH.prog

def eRS : (A.W ⊕ Fin ES.k) ⊕ (Fin EH.k ⊕ Fin 3) ≃ RR ES EH A where
  toFun := Sum.elim (Sum.map id (fun j => .inl (.inl j)))
    (Sum.elim (fun j => .inr (.inl (.inr j))) (fun t => .inr (.inr t)))
  invFun
    | .inl w => .inl (.inl w)
    | .inr (.inl (.inl j)) => .inl (.inr j)
    | .inr (.inl (.inr j)) => .inr (.inl j)
    | .inr (.inr t) => .inr (.inr t)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _)) <;> rfl

def eRH : (A.W ⊕ Fin EH.k) ⊕ (Fin ES.k ⊕ Fin 3) ≃ RR ES EH A where
  toFun := Sum.elim (Sum.map id (fun j => .inl (.inr j)))
    (Sum.elim (fun j => .inr (.inl (.inl j))) (fun t => .inr (.inr t)))
  invFun
    | .inl w => .inl (.inl w)
    | .inr (.inl (.inr j)) => .inl (.inr j)
    | .inr (.inl (.inl j)) => .inr (.inl j)
    | .inr (.inr t) => .inr (.inr t)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _)) <;> rfl

variable (φ : Bits (Fin n ⊕ A.W) → ℂ) (sk : SK (n + n + n) → ZMod 2)

noncomputable def kS : Bits (Fin ES.k) := Function.extend ES.skW sk 0
noncomputable def kH : Bits (Fin EH.k) := Function.extend EH.skW sk 0

variable (hS : ES.Valid) (hH : EH.Valid) (hA : ∀ θ, ∀ g ∈ A.g1M θ, g.WellFormed)

include hS hH in
lemma bB_iff (h : Bits (RR ES EH A)) :
    h ∘ Sum.inr = bB (ES := ES) (EH := EH) sk ↔
      (∀ j, h (.inr (.inl (.inl j))) = kS (ES := ES) sk j) ∧
      (∀ j, h (.inr (.inl (.inr j))) = kH (EH := EH) sk j) ∧ (∀ t, h (.inr (.inr t)) = 0) := by
  have b1 : ∀ j, bB (ES := ES) (EH := EH) sk (.inl (.inl j)) = kS sk j := fun j => a1_S hS sk j
  have b2 : ∀ j, bB (ES := ES) (EH := EH) sk (.inl (.inr j)) = kH sk j := fun j => a1_H hS hH sk j
  have b3 : ∀ t, bB (ES := ES) (EH := EH) sk (.inr t) = 0 := fun t => a1_fl sk t
  constructor
  · intro e
    exact ⟨fun j => (congrFun e (.inl (.inl j))).trans (b1 j),
      fun j => (congrFun e (.inl (.inr j))).trans (b2 j),
      fun t => (congrFun e (.inr t)).trans (b3 t)⟩
  · rintro ⟨h1, h2, h3⟩
    funext q
    rcases q with (j | j) | t
    · exact (h1 j).trans (b1 j).symm
    · exact (h2 j).trans (b2 j).symm
    · exact (h3 t).trans (b3 t).symm

noncomputable def gS : Bits (Fin EH.k ⊕ Fin 3) := Sum.elim (kH (EH := EH) sk) 0
noncomputable def gH : Bits (Fin ES.k ⊕ Fin 3) :=
  Sum.elim (kS (ES := ES) sk) (Function.update 0 0 1)

include hS hH in
lemma psi0_S (x : Bits (Fin n)) :
    psi0 (ES := ES) (EH := EH) (A := A) φ sk x =
      fun h => uu ES A φ (kS sk) x (h ∘ rS) *
        (if h ∘ eRS ∘ Sum.inr = gS (EH := EH) sk then 1 else 0) := by
  funext h
  unfold psi0 uu
  have e1 : (h ∘ rS) ∘ Sum.inl = h ∘ Sum.inl := rfl
  rw [e1, mul_assoc]
  refine congrArg (φ (Sum.elim x (h ∘ Sum.inl)) * ·) ?_
  have iff : h ∘ Sum.inr = bB (ES := ES) (EH := EH) sk ↔
      (h ∘ rS) ∘ Sum.inr = kS (ES := ES) sk ∧ h ∘ eRS ∘ Sum.inr = gS (EH := EH) sk := by
    rw [bB_iff sk hS hH]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨funext h1, funext fun q => ?_⟩
      rcases q with j | t
      · exact h2 j
      · exact h3 t
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => congrFun h1 j, fun j => congrFun h2 (.inl j), fun t => congrFun h2 (.inr t)⟩
  simp only [iff, ite_and]
  split_ifs <;> simp

include hS hH in
lemma psi0_H (x : Bits (Fin n)) :
    XfR (ES := ES) (EH := EH) (A := A) *ᵥ psi0 φ sk x =
      fun h => uu EH A φ (kH sk) x (h ∘ rH) *
        (if h ∘ eRH ∘ Sum.inr = gH (ES := ES) sk then 1 else 0) := by
  funext h
  have xa : (XfR (ES := ES) (EH := EH) (A := A) *ᵥ psi0 φ sk x) h =
      psi0 φ sk x (Function.update h flg (h flg + 1)) := by
    unfold XfR
    exact x_apply _ _ _
  rw [xa]
  unfold psi0 uu
  set h' := Function.update h (flg (ES := ES) (EH := EH) (A := A)) (h flg + 1) with hh'
  have off : ∀ r : RR ES EH A, r ≠ flg → h' r = h r := fun r hr => Function.update_of_ne hr _ _
  have e0 : h' ∘ Sum.inl = (h ∘ rH) ∘ Sum.inl := by
    funext w
    exact off _ (by simp [flg])
  rw [e0, mul_assoc]
  refine congrArg (φ (Sum.elim x ((h ∘ rH) ∘ Sum.inl)) * ·) ?_
  have k : ∀ z : ZMod 2, z + 1 = 0 ↔ z = 1 := by decide
  have iff : h' ∘ Sum.inr = bB (ES := ES) (EH := EH) sk ↔
      (h ∘ rH) ∘ Sum.inr = kH (EH := EH) sk ∧ h ∘ eRH ∘ Sum.inr = gH (ES := ES) sk := by
    rw [bB_iff sk hS hH]
    have o1 : ∀ j, h' (.inr (.inl (.inl j))) = h (.inr (.inl (.inl j))) :=
      fun j => off _ (by simp [flg])
    have o2 : ∀ j, h' (.inr (.inl (.inr j))) = h (.inr (.inl (.inr j))) :=
      fun j => off _ (by simp [flg])
    have o3 : ∀ t : Fin 3, t ≠ 0 → h' (.inr (.inr t)) = h (.inr (.inr t)) :=
      fun t ht => off _ (by simp [flg, ht])
    have o4 : h' (.inr (.inr 0)) = h (.inr (.inr 0)) + 1 := by
      rw [hh']
      exact Function.update_self _ _ _
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨funext fun j => (o2 j).symm.trans (h2 j), funext fun q => ?_⟩
      rcases q with j | t
      · exact (o1 j).symm.trans (h1 j)
      · show h (.inr (.inr t)) = (Function.update 0 0 1 : Fin 3 → ZMod 2) t
        by_cases ht : t = 0
        · subst ht
          rw [Function.update_self]
          exact (k _).1 (o4.symm.trans (h3 0))
        · rw [Function.update_of_ne ht]
          exact (o3 t ht).symm.trans (h3 t)
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => (o1 j).trans (congrFun h2 (.inl j)),
        fun j => (o2 j).trans (congrFun h1 j), fun t => ?_⟩
      have := congrFun h2 (.inr t)
      change h (.inr (.inr t)) = (Function.update 0 0 1 : Fin 3 → ZMod 2) t at this
      by_cases ht : t = 0
      · subst ht
        rw [Function.update_self] at this
        rw [o4]
        exact (k _).2 this
      · rw [Function.update_of_ne ht] at this
        exact (o3 t ht).trans this
  simp only [iff, ite_and]
  split_ifs <;> simp

include hS hH in
lemma NS_psi (x : Bits (Fin n)) :
    NS (ES := ES) (EH := EH) (A := A) *ᵥ psi0 φ sk x =
      fun h => (QS *ᵥ uu ES A φ (kS sk) x) (h ∘ rS) *
        (if h ∘ eRS ∘ Sum.inr = gS (EH := EH) sk then 1 else 0) := by
  rw [psi0_S φ sk hS hH]
  unfold NS
  refine lift_tensor rS_inj _ _ (fun h => if h ∘ eRS ∘ Sum.inr = gS (EH := EH) sk then 1 else 0)
    (fun f g hfg => ?_)
  have : f ∘ eRS ∘ Sum.inr = g ∘ eRS ∘ Sum.inr := by
    funext q
    refine hfg _ (fun j e => ?_)
    exact Sum.inl_ne_inr (eRS.injective e : (Sum.inl j : _ ⊕ (Fin EH.k ⊕ Fin 3)) = Sum.inr q)
  rw [this]

include hS hH in
lemma MH_psi (x : Bits (Fin n)) :
    MH (ES := ES) (EH := EH) (A := A) *ᵥ psi0 φ sk x =
      fun h => (QH *ᵥ uu EH A φ (kH sk) x) (h ∘ rH) *
        (if h ∘ eRH ∘ Sum.inr = gH (ES := ES) sk then 1 else 0) := by
  unfold MH
  rw [← mulVec_mulVec, psi0_H φ sk hS hH]
  unfold NH
  refine lift_tensor rH_inj _ _ (fun h => if h ∘ eRH ∘ Sum.inr = gH (ES := ES) sk then 1 else 0)
    (fun f g hfg => ?_)
  have : f ∘ eRH ∘ Sum.inr = g ∘ eRH ∘ Sum.inr := by
    funext q
    refine hfg _ (fun j e => ?_)
    exact Sum.inl_ne_inr (eRH.injective e : (Sum.inl j : _ ⊕ (Fin ES.k ⊕ Fin 3)) = Sum.inr q)
  rw [this]

lemma normSq_ite (z : ℂ) (p : Prop) [Decidable p] :
    Complex.normSq (z * if p then 1 else 0) = if p then Complex.normSq z else 0 := by
  split_ifs <;> simp

lemma pick {C : Type} [Fintype C] [DecidableEq C] (E : BBExt n n m m n)
    (e : (A.W ⊕ Fin E.k) ⊕ C ≃ RR ES EH A) (g : Bits C)
    (x : Bits (Fin n)) (o : Fin n → RR ES EH A) (ho : o = e ∘ Sum.inl ∘ Sum.inr ∘ E.out)
    (v : Bits (A.W ⊕ Fin E.k) → ℂ) :
    ∑ h : Bits (RR ES EH A), (if h ∘ o = x then
        Complex.normSq (v (h ∘ e ∘ Sum.inl) * if h ∘ e ∘ Sum.inr = g then 1 else 0) else 0) =
      ∑ w : Bits (A.W ⊕ Fin E.k), if w ∘ (Sum.inr ∘ E.out) = x then Complex.normSq (v w) else 0 := by
  rw [← sum_fixed e g (fun w => if w ∘ (Sum.inr ∘ E.out) = x then Complex.normSq (v w) else 0)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : h ∘ o = (h ∘ e ∘ Sum.inl) ∘ (Sum.inr ∘ E.out) := by
    rw [ho]
    rfl
  rw [this, normSq_ite]
  split_ifs <;> rfl

lemma pick_all {C : Type} [Fintype C] [DecidableEq C] {D : Type} [Fintype D] [DecidableEq D]
    (e : D ⊕ C ≃ RR ES EH A) (g : Bits C) (v : Bits D → ℂ) :
    ∑ h : Bits (RR ES EH A),
        Complex.normSq (v (h ∘ e ∘ Sum.inl) * if h ∘ e ∘ Sum.inr = g then 1 else 0) =
      ∑ w, Complex.normSq (v w) := by
  rw [← sum_fixed e g (fun w => Complex.normSq (v w))]
  exact Finset.sum_congr rfl fun h _ => normSq_ite _ _

end sample

end QubitTracking.Dev.Q713L
end

section
/-! The per-sample fidelity bound of Theorem 7.9. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-- The sum of normalised squares of a family. -/
noncomputable def fam {α β : Type} [Fintype α] [Fintype β] (u : α → β → ℂ) : ℝ :=
  ∑ x, ∑ w, Complex.normSq (u x w)

lemma fam_iso {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (Q : Matrix β β ℂ)
    (hQ : Qᴴ * Q = 1) (u : α → β → ℂ) : fam (fun x => Q *ᵥ u x) = fam u := by
  unfold fam
  exact Finset.sum_congr rfl fun x _ =>
    Q713BCore.iso_of_conjTranspose_mul Q hQ (u x)

lemma fam_had {n : ℕ} {β : Type} [Fintype β] (u : Bits (Fin n) → β → ℂ) :
    fam (fun x w => ∑ a, hadamard (Fin n) x a * u a w) = fam u := by
  unfold fam
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : (hadamard (Fin n))ᴴ * hadamard (Fin n) = 1 := by rw [had_star, had_mul_had]
  exact Q713BCore.iso_of_conjTranspose_mul _ h (fun a => u a w)

lemma sum_slice {R X G : Type} [Fintype R] [Fintype X] [DecidableEq X] [Fintype G]
    (e : R ≃ X × G) (o : R → X) (he : ∀ r, (e r).1 = o r) (F : R → ℝ) (x : X) :
    ∑ g, F (e.symm (x, g)) = ∑ r, if o r = x then F r else 0 := by
  have h := Equiv.sum_comp e.symm (fun r => if o r = x then F r else 0)
  rw [← h, Fintype.sum_prod_type]
  have k : ∀ p, o (e.symm p) = p.1 := fun p => by rw [← he, Equiv.apply_symm_apply]
  simp only [k]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

lemma sub_unit {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix a a ℂ) (h : Mᴴ * M = 1) {c : Type} [Fintype c] [DecidableEq c]
    (e : c ≃ a) (f : b ≃ a) :
    (M.submatrix e f)ᴴ * M.submatrix e f = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

lemma sub_unit' {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix a a ℂ) (h : Mᴴ * M = 1) {c : Type} [Fintype c] [DecidableEq c]
    (e : c ≃ a) (f : b ≃ a) :
    M.submatrix e f * (M.submatrix e f)ᴴ = 1 := by
  have h' : M * Mᴴ = 1 := mul_eq_one_comm.1 h
  rw [conjTranspose_submatrix, submatrix_mul_equiv, h', submatrix_one_equiv]

lemma wop_eq {n : ℕ} {R γ : Type} [Fintype R] [DecidableEq R] [Fintype γ] [DecidableEq γ]
    (e : R ≃ Bits (Fin n) × γ) (o : R → Bits (Fin n)) (he : ∀ r, (e r).1 = o r)
    (M : Matrix R R ℂ) (f : R × Unit ≃ R) (a : Bits (Fin n)) :
    (M.submatrix e.symm f)ᴴ * kroneckerMap (· * ·) (sigmaZ a) (1 : Matrix γ γ ℂ) *
        M.submatrix e.symm f =
      (Mᴴ * diagonal (fun r => sgn (a ⬝ᵥ o r)) * M).submatrix f f := by
  have hk : kroneckerMap (· * ·) (sigmaZ a) (1 : Matrix γ γ ℂ) =
      (diagonal fun r => sgn (a ⬝ᵥ o r)).submatrix e.symm e.symm := by
    rw [submatrix_diagonal_equiv]
    ext p q
    have k : o (e.symm p) = p.1 := by rw [← he, Equiv.apply_symm_apply]
    rw [kroneckerMap_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [diagonal_apply_eq, one_apply_eq, mul_one]
      unfold sigmaZ
      rw [if_pos rfl]
      show _ = sgn (a ⬝ᵥ o (e.symm p))
      rw [k]
    · rw [diagonal_apply_ne _ hpq]
      unfold sigmaZ
      by_cases h1 : p.1 = q.1
      · rw [one_apply_ne (fun h2 => hpq (Prod.ext h1 h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [hk, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

lemma pauli_apply {n : ℕ} (a b y y' : Bits (Fin n)) :
    (sigmaX a * sigmaZ b) y y' = if a = y + y' then sgn (b ⬝ᵥ y') else 0 := by
  rw [mul_apply, Finset.sum_eq_single y']
  · unfold sigmaX sigmaZ
    rw [if_pos rfl]
    have : y = y' + a ↔ a = y + y' := by
      have k : ∀ p q r : ZMod 2, p = q + r ↔ r = p + q := by decide
      constructor
      · intro h
        funext i
        exact (k _ _ _).1 (congrFun h i)
      · intro h
        funext i
        exact (k _ _ _).2 (congrFun h i)
    simp only [this]
    split_ifs <;> simp
  · intro z _ hz
    unfold sigmaZ
    rw [if_neg hz, mul_zero]
  · simp

lemma cc_sq (n : ℕ) : cc n * cc n = ((2 : ℂ) ^ n)⁻¹ := by
  unfold cc
  rw [← mul_inv, ← mul_pow]
  congr 2
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

section sample

variable {n m : ℕ} {ES EH : BBExt n n m m n} {A : MSAdv n n m m}
variable (φ : Bits (Fin n ⊕ A.W) → ℂ) (sk : SK (n + n + n) → ZMod 2)

noncomputable def numE : ℝ :=
  ∑ h : Bits (RR ES EH A), ∑ a : Bits (Fin n),
    Complex.normSq (Sx (chiF (ES := ES) (EH := EH) (A := A) φ sk) h a)

noncomputable def sS : ℝ :=
  sN ES A (QS (ES := ES) (A := A)) (uu ES A φ (kS (ES := ES) sk))

noncomputable def sH : ℝ :=
  sN EH A (QH (EH := EH) (A := A)) (hU EH A (uu EH A φ (kH (EH := EH) sk)))

lemma normSq_phi :
    ∑ x : Bits (Fin n), ∑ v : Bits A.W, Complex.normSq (φ (Sum.elim x v)) = normSq φ := by
  unfold normSq
  rw [← sum_split (Equiv.refl (Fin n ⊕ A.W)) (fun x v => Complex.normSq (φ (Sum.elim x v)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 2
  funext q
  rcases q with q | q <;> rfl

lemma fam_u (E : BBExt n n m m n) (a : Bits (Fin E.k)) : fam (uu E A φ a) = normSq φ := by
  rw [← normSq_phi φ]
  unfold fam
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_fixed (Equiv.refl (A.W ⊕ Fin E.k)) a (fun v => Complex.normSq (φ (Sum.elim x v)))]
  exact Finset.sum_congr rfl fun h _ => normSq_ite _ _

lemma sN_le (E : BBExt n n m m n) (Q : Matrix (Bits (A.W ⊕ Fin E.k)) (Bits (A.W ⊕ Fin E.k)) ℂ)
    (u : Bits (Fin n) → Bits (A.W ⊕ Fin E.k) → ℂ) : sN E A Q u ≤ fam (fun x => Q *ᵥ u x) := by
  unfold sN fam
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · exact le_refl _
  · exact Complex.normSq_nonneg _

variable (hS : ES.Valid) (hH : EH.Valid) (hA : ∀ θ, ∀ g ∈ A.g1M θ, g.WellFormed)

include hS hA in
lemma QS_unit : (QS (ES := ES) (A := A))ᴴ * QS (ES := ES) (A := A) = 1 :=
  Qm_unit ⟨hA 0, hS.impl_wf⟩ _ hS.prog_wf hS.ctrl_free

include hH hA in
lemma QH_unit : (QH (EH := EH) (A := A))ᴴ * QH (EH := EH) (A := A) = 1 :=
  Qm_unit ⟨hA 1, hH.impl_wf⟩ _ hH.prog_wf hH.ctrl_free

include hS hA in
lemma sS_le : sS (ES := ES) φ sk ≤ normSq φ := by
  refine (sN_le _ _ _).trans ?_
  rw [fam_iso _ (QS_unit hS hA), fam_u]

lemma fam_hU (E : BBExt n n m m n) (u : Bits (Fin n) → Bits (A.W ⊕ Fin E.k) → ℂ) :
    fam (hU E A u) = fam u := by
  have : hU E A u = fun x w => ∑ a, hadamard (Fin n) x a * u a w := by
    funext x w
    unfold hU
    rw [Finset.sum_apply]
    rfl
  rw [this, fam_had]

include hH hA in
lemma sH_le : sH (EH := EH) φ sk ≤ normSq φ := by
  refine (sN_le _ _ _).trans ?_
  rw [fam_iso _ (QH_unit hH hA), fam_hU, fam_u]

lemma numE_nonneg : 0 ≤ numE (ES := ES) (EH := EH) (A := A) φ sk :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

include hS hH hA in
lemma sample_bound (C : ℝ)
    (hC : ∀ (n : ℕ) (β γ : Type) [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        (ψ : Bits (Fin n) × β → ℂ), normSq ψ = 1 →
        ∀ (UX UZ : Matrix (Bits (Fin n) × γ) β ℂ), IsIsometry UX → IsIsometry UZ →
        ∀ ε : ℝ,
          1 - ε ≤ eqOverlap (actRight UZ ψ) →
          1 - ε ≤ eqOverlap (actLeft (hadamard (Fin n)) (actRight UX ψ)) →
          (∃ (H' : Type) (_ : Fintype H') (_ : DecidableEq H')
              (Φ : Matrix (H' × Bits (Fin n)) β ℂ),
            IsIsometry Φ ∧ 1 - C * Real.sqrt ε ≤ eprOverlap (actRight Φ ψ)) ∧
          ∀ (α : Type) [Fintype α] [DecidableEq α] (α₀ : α)
            (VX VZ : Matrix (Bits (Fin n) × γ) (β × α) ℂ),
            VXᴴ * VX = 1 → VX * VXᴴ = 1 → VZᴴ * VZ = 1 → VZ * VZᴴ = 1 →
            (∀ g h, VX g (h, α₀) = UX g h) → (∀ g h, VZ g (h, α₀) = UZ g h) →
            let Wop : Matrix (Bits (Fin n) × γ) (β × α) ℂ → Bits (Fin n) → Matrix (β × α) (β × α) ℂ :=
              fun V a => Vᴴ * kroneckerMap (· * ·) (sigmaZ a) (1 : Matrix γ γ ℂ) * V
            let Φ : Matrix (((β × α) × Bits (Fin n)) × Bits (Fin n)) β ℂ :=
              rigidityIso (Wop VX) (Wop VZ) *
                (Matrix.of fun (p : β × α) (h : β) => if p.1 = h ∧ p.2 = α₀ then (1 : ℂ) else 0)
            IsIsometry Φ ∧ 1 - C * Real.sqrt ε ≤ eprOverlap (actRight Φ ψ)) :
    normSq φ - C * Real.sqrt (normSq φ *
        ((normSq φ - sS (ES := ES) φ sk) + (normSq φ - sH (EH := EH) φ sk))) ≤
      numE (ES := ES) (EH := EH) (A := A) φ sk := by
  set p := normSq φ with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases hp0.lt_or_eq with hpos | hzero
  swap
  · rw [← hzero]
    simp only [zero_mul, Real.sqrt_zero, mul_zero, sub_zero]
    exact numE_nonneg _ _
  have hsS : sS (ES := ES) φ sk ≤ p := sS_le φ sk hS hA
  have hsH : sH (EH := EH) φ sk ≤ p := sH_le φ sk hH hA
  have oSinj : Function.Injective (oS : Fin n → RR ES EH A) := fun a b h =>
    hS.out_inj (Sum.inr_injective (rS_inj h))
  have oHinj : Function.Injective (oH : Fin n → RR ES EH A) := fun a b h =>
    hH.out_inj (Sum.inr_injective (rH_inj h))
  have card : ∀ o : Fin n → RR ES EH A, Function.Injective o →
      Fintype.card {i : RR ES EH A // ∀ j, o j ≠ i} = Fintype.card (RR ES EH A) - n := by
    intro o ho
    have e1 : Fintype.card {i : RR ES EH A // ∀ j, o j ≠ i} =
        Fintype.card {i : RR ES EH A // ¬ i ∈ Set.range o} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [Set.mem_range])
    rw [e1, Fintype.card_subtype_compl, Set.card_range_of_injective ho, Fintype.card_fin]
  let κ : {i : RR ES EH A // ∀ j, oS j ≠ i} ≃ {i : RR ES EH A // ∀ j, oH j ≠ i} :=
    Fintype.equivOfCardEq (by rw [card _ oSinj, card _ oHinj])
  let γ : Type := {i : RR ES EH A // ∀ j, (oS : Fin n → RR ES EH A) j ≠ i} → ZMod 2
  haveI : Fintype γ := by dsimp only [γ]; infer_instance
  haveI : DecidableEq γ := by dsimp only [γ]; infer_instance
  let eS : Bits (RR ES EH A) ≃ Bits (Fin n) × γ := QubitTracking.Dev.C.splitE oS oSinj
  let eH : Bits (RR ES EH A) ≃ Bits (Fin n) × γ :=
    (QubitTracking.Dev.C.splitE oH oHinj).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr κ.symm (Equiv.refl _)))
  have heS : ∀ r, (eS r).1 = r ∘ oS := fun r => rfl
  have heH : ∀ r, (eH r).1 = r ∘ oH := fun r => rfl
  let f : Bits (RR ES EH A) × Unit ≃ Bits (RR ES EH A) := Equiv.prodPUnit _
  have uNS : (NS (ES := ES) (EH := EH) (A := A))ᴴ * NS (ES := ES) (EH := EH) (A := A) = 1 :=
    lift_unit rS_inj _ (QS_unit hS hA)
  have uMH : (MH (ES := ES) (EH := EH) (A := A))ᴴ * MH (ES := ES) (EH := EH) (A := A) = 1 :=
    unit_mul (lift_unit rH_inj _ (QH_unit hH hA)) (gate_unit _ trivial)
  set r : ℝ := Real.sqrt p with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hr2 : Complex.normSq ((r : ℂ)⁻¹) = p⁻¹ := by
    rw [map_inv₀, Complex.normSq_ofReal, hr, Real.mul_self_sqrt hp0]
  let ψ : Bits (Fin n) × Bits (RR ES EH A) → ℂ := fun q => (r : ℂ)⁻¹ * psi0 φ sk q.1 q.2
  have psiN : ∀ x, ∑ h, Complex.normSq (psi0 (ES := ES) (EH := EH) (A := A) φ sk x h) =
      ∑ w, Complex.normSq (uu ES A φ (kS (ES := ES) sk) x w) := by
    intro x
    rw [psi0_S φ sk hS hH]
    exact pick_all eRS (gS (EH := EH) sk) _
  have nψ : normSq ψ = 1 := by
    unfold normSq
    rw [Fintype.sum_prod_type]
    simp only [ψ, map_mul, hr2, ← Finset.mul_sum, psiN]
    have : ∑ x, ∑ w, Complex.normSq (uu ES A φ (kS (ES := ES) sk) x w) = p := fam_u φ ES _
    rw [this, inv_mul_cancel₀ hpos.ne']
  let VZ : Matrix (Bits (Fin n) × γ) (Bits (RR ES EH A) × Unit) ℂ :=
    (NS (ES := ES) (EH := EH) (A := A)).submatrix eS.symm f
  let VX : Matrix (Bits (Fin n) × γ) (Bits (RR ES EH A) × Unit) ℂ :=
    (MH (ES := ES) (EH := EH) (A := A)).submatrix eH.symm f
  let UZ : Matrix (Bits (Fin n) × γ) (Bits (RR ES EH A)) ℂ :=
    (NS (ES := ES) (EH := EH) (A := A)).submatrix eS.symm id
  let UX : Matrix (Bits (Fin n) × γ) (Bits (RR ES EH A)) ℂ :=
    (MH (ES := ES) (EH := EH) (A := A)).submatrix eH.symm id
  have iUZ : IsIsometry UZ := sub_unit _ uNS eS.symm (Equiv.refl _)
  have iUX : IsIsometry UX := sub_unit _ uMH eH.symm (Equiv.refl _)
  have aZ : ∀ (x : Bits (Fin n)) (q : Bits (Fin n) × γ),
      actRight UZ ψ (x, q) = (r : ℂ)⁻¹ * (NS *ᵥ psi0 φ sk x) (eS.symm q) := by
    intro x q
    unfold actRight mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    show NS (eS.symm q) h * ((r : ℂ)⁻¹ * psi0 φ sk x h) = _
    ring
  have aX : ∀ (x : Bits (Fin n)) (q : Bits (Fin n) × γ),
      actRight UX ψ (x, q) = (r : ℂ)⁻¹ * (MH *ᵥ psi0 φ sk x) (eH.symm q) := by
    intro x q
    unfold actRight mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    show MH (eH.symm q) h * ((r : ℂ)⁻¹ * psi0 φ sk x h) = _
    ring
  have eqZ : eqOverlap (actRight UZ ψ) = p⁻¹ * sS (ES := ES) φ sk := by
    unfold eqOverlap sS sN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [aZ, map_mul, hr2, ← Finset.mul_sum]
    congr 1
    rw [sum_slice eS (fun h => h ∘ oS) heS
      (fun h => Complex.normSq ((NS *ᵥ psi0 φ sk x) h)) x, NS_psi φ sk hS hH]
    exact pick ES eRS (gS (EH := EH) sk) x oS rfl _
  have hadvec : ∀ x : Bits (Fin n),
      (fun h => ∑ a, hadamard (Fin n) x a * (MH *ᵥ psi0 (ES := ES) (EH := EH) (A := A) φ sk a) h) =
      fun h => (QH *ᵥ hU EH A (uu EH A φ (kH (EH := EH) sk)) x) (h ∘ rH) *
        (if h ∘ eRH ∘ Sum.inr = gH (ES := ES) sk then 1 else 0) := by
    intro x
    funext h
    simp only [MH_psi φ sk hS hH, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold hU
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_smul]
    rfl
  have eqX : eqOverlap (actLeft (hadamard (Fin n)) (actRight UX ψ)) =
      p⁻¹ * sH (EH := EH) φ sk := by
    unfold eqOverlap sH sN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∀ q, actLeft (hadamard (Fin n)) (actRight UX ψ) (x, q) =
        (r : ℂ)⁻¹ * ∑ a, hadamard (Fin n) x a *
          (MH *ᵥ psi0 (ES := ES) (EH := EH) (A := A) φ sk a) (eH.symm q) := by
      intro q
      unfold actLeft
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      show hadamard (Fin n) x a * actRight UX ψ (a, q) = _
      rw [aX]
      ring
    simp only [e, map_mul, hr2, ← Finset.mul_sum]
    congr 1
    rw [sum_slice eH (fun h => h ∘ oH) heH (fun h => Complex.normSq
      (∑ a, hadamard (Fin n) x a * (MH *ᵥ psi0 (ES := ES) (EH := EH) (A := A) φ sk a) h)) x]
    have := fun h => congrFun (hadvec x) h
    simp only [this]
    exact pick EH eRH (gH (ES := ES) sk) x oH rfl _
  set ε : ℝ := p⁻¹ * ((p - sS (ES := ES) φ sk) + (p - sH (EH := EH) φ sk)) with hε
  have pp : p⁻¹ * p = 1 := inv_mul_cancel₀ hpos.ne'
  have hZ : 1 - ε ≤ eqOverlap (actRight UZ ψ) := by
    rw [eqZ, ← pp, hε, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hp0)
  have hX : 1 - ε ≤ eqOverlap (actLeft (hadamard (Fin n)) (actRight UX ψ)) := by
    rw [eqX, ← pp, hε, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hp0)
  have main := ((hC n (Bits (RR ES EH A)) γ ψ nψ UX UZ iUX iUZ ε hZ hX).2 Unit () VX VZ
    (sub_unit _ uMH eH.symm f) (sub_unit' _ uMH eH.symm f)
    (sub_unit _ uNS eS.symm f) (sub_unit' _ uNS eS.symm f)
    (fun _ _ => rfl) (fun _ _ => rfl)).2
  have wX : ∀ a, VXᴴ * kroneckerMap (· * ·) (sigmaZ a) (1 : Matrix γ γ ℂ) * VX =
      (Xr (ES := ES) (EH := EH) (A := A) a).submatrix f f :=
    fun a => wop_eq eH (fun h => h ∘ oH) heH _ f a
  have wZ : ∀ b, VZᴴ * kroneckerMap (· * ·) (sigmaZ b) (1 : Matrix γ γ ℂ) * VZ =
      (Zr (ES := ES) (EH := EH) (A := A) b).submatrix f f :=
    fun b => wop_eq eS (fun h => h ∘ oS) heS _ f b
  simp only [wX, wZ] at main
  set Φ : Matrix (((Bits (RR ES EH A) × Unit) × Bits (Fin n)) × Bits (Fin n))
      (Bits (RR ES EH A)) ℂ :=
    rigidityIso (fun a => (Xr (ES := ES) (EH := EH) (A := A) a).submatrix f f)
        (fun b => (Zr (ES := ES) (EH := EH) (A := A) b).submatrix f f) *
      (Matrix.of fun (p : Bits (RR ES EH A) × Unit) (h : Bits (RR ES EH A)) =>
        if p.1 = h ∧ True then (1 : ℂ) else 0) with hΦ
  have Φap : ∀ o h0, Φ o h0 = rigidityIso
      (fun a => (Xr (ES := ES) (EH := EH) (A := A) a).submatrix f f)
      (fun b => (Zr (ES := ES) (EH := EH) (A := A) b).submatrix f f) o (h0, ()) := by
    intro o h0
    rw [hΦ, mul_apply, Finset.sum_eq_single (h0, ())]
    · simp
    · intro q _ hq
      have : ¬ (q.1 = h0 ∧ True) := fun h => hq (Prod.ext h.1 rfl)
      rw [of_apply, if_neg this, mul_zero]
    · simp
  have act : ∀ (x : Bits (Fin n)) (h : Bits (RR ES EH A)) (u : Unit) (y y' : Bits (Fin n)),
      actRight Φ ψ (x, (((h, u), y), y')) = (r : ℂ)⁻¹ * chiF φ sk x h y y' := by
    intro x h u y y'
    have rig : ∀ h0, Φ (((h, u), y), y') h0 =
        ∑ b : Bits (Fin n), ((2 : ℂ) ^ n)⁻¹ *
          ((Xr (ES := ES) (EH := EH) (A := A) (y + y') * Zr (ES := ES) (EH := EH) (A := A) b :
              Matrix (Bits (RR ES EH A)) (Bits (RR ES EH A)) ℂ) h h0 *
            (sgn (b ⬝ᵥ y') * cc n)) := by
      intro h0
      rw [Φap]
      unfold rigidityIso
      rw [Finset.mul_sum, Finset.sum_eq_single (y + y')]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [submatrix_mul_equiv, pauli_apply, if_pos rfl]
        rfl
      · intro a _ ha
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
        rw [pauli_apply, if_neg ha, zero_mul, mul_zero]
      · simp
    unfold actRight chiF
    simp only [rig, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cc_sq, dotProduct_comm y' b]
    unfold mulVec dotProduct
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h0 _ => ?_
    show _ * ((r : ℂ)⁻¹ * psi0 φ sk x h0) = _
    ring
  have ov : eprOverlap (actRight Φ ψ) = p⁻¹ * numE (ES := ES) (EH := EH) (A := A) φ sk := by
    unfold eprOverlap numE Sx
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_unique, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ x : Bits (Fin n), ((Real.sqrt 2 : ℂ) ^ n)⁻¹ *
          actRight Φ ψ (x, (((h, default), y), x)) =
        (r : ℂ)⁻¹ * ∑ x, cc n * chiF φ sk x h y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [act]
      unfold cc
      ring
    rw [this, map_mul, hr2]
  rw [ov] at main
  have h1 : p * (1 - C * Real.sqrt ε) ≤ numE (ES := ES) (EH := EH) (A := A) φ sk := by
    have := mul_le_mul_of_nonneg_left main hp0
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  have h2 : Real.sqrt (p * ((p - sS (ES := ES) φ sk) + (p - sH (EH := EH) φ sk))) =
      p * Real.sqrt ε := by
    have : p * ((p - sS (ES := ES) φ sk) + (p - sH (EH := EH) φ sk)) = p ^ 2 * ε := by
      rw [hε]
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp0]
  rw [h2]
  linarith [h1]

end sample

end QubitTracking.Dev.Q713L
end

section
/-! The games, the averaging and the proof of the repaired Theorem 7.9. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking QubitTracking.Dev.Q713D QubitTracking.Dev.F45 PPADSIS.SubexpSIS

section games

variable {n m : ℕ} (A : MSAdv n n m m)

/-- `A` with the stage bases of the search game fixed. -/
def asS : MSAdv n n m m := { A with g1M := fun _ => A.g1M 0, g2M := fun _ => A.g2M 1 }
/-- `A` with the stage bases of the dual game fixed. -/
def asD : MSAdv n n m m := { A with g1M := fun _ => A.g1M 1, g2M := fun _ => A.g2M 0 }

lemma asS_valid (h : A.Valid .indep) : (asS A).Valid .search where
  vin_inj := h.vin_inj
  abort_out := h.abort_out
  split0 := h.split0
  split1 := h.split1
  split2 := h.split2
  ans0 := h.ans0
  ans1 := h.ans1
  c0M := h.c0M
  c1M _ := h.c1M 0
  c0L := h.c0L
  c0R := h.c0R
  c2M _ := h.c2M 1
  c1L := h.c1L
  c1R := h.c1R
  noTheta _ := ⟨rfl, rfl⟩

lemma asD_valid (h : A.Valid .indep) : (asD A).Valid .dual where
  vin_inj := h.vin_inj
  abort_out := h.abort_out
  split0 := h.split0
  split1 := h.split1
  split2 := h.split2
  ans0 := h.ans0
  ans1 := h.ans1
  c0M := h.c0M
  c1M _ := h.c1M 1
  c0L := h.c0L
  c0R := h.c0R
  c2M _ := h.c2M 0
  c1L := h.c1L
  c1R := h.c1R
  noTheta _ := ⟨rfl, rfl⟩

lemma asS_size : (asS A).size ≤ A.size := by
  show A.g0M.length + max (A.g1M 0).length (A.g1M 0).length + A.g0L.length + A.g0R.length +
    max (A.g2M 1).length (A.g2M 1).length + A.g1L.length + A.g1R.length ≤
    A.g0M.length + max (A.g1M 0).length (A.g1M 1).length + A.g0L.length + A.g0R.length +
    max (A.g2M 0).length (A.g2M 1).length + A.g1L.length + A.g1R.length
  omega

lemma asD_size : (asD A).size ≤ A.size := by
  show A.g0M.length + max (A.g1M 1).length (A.g1M 1).length + A.g0L.length + A.g0R.length +
    max (A.g2M 0).length (A.g2M 0).length + A.g1L.length + A.g1R.length ≤
    A.g0M.length + max (A.g1M 0).length (A.g1M 1).length + A.g0L.length + A.g0R.length +
    max (A.g2M 0).length (A.g2M 1).length + A.g1L.length + A.g1R.length
  omega

/-- Replace the sampled stage bases. -/
def setT (ω : GSample n n m m) (t : ZMod 2 × ZMod 2) : GSample n n m m :=
  (ω.1, ω.2.1, ω.2.2.1, t.1, t.2, ω.2.2.2.2.2.1, ω.2.2.2.2.2.2)

lemma circ_orc {ι κ : Type} [Fintype ι] [DecidableEq ι] {inLen outLen : κ → ℕ}
    (o1 o2 : OracleAssign κ inLen outLen) (gs : List (Gate ι κ inLen outLen))
    (h : ∀ g ∈ gs, ∀ k, g.Queries k → o1 k = o2 k) : circMat o1 gs = circMat o2 gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [circMat_cons, circMat_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have : g.mat o1 = g.mat o2 := by
      cases g with
      | one c U => rfl
      | two c t U => rfl
      | query k inp out =>
        show queryMat (o1 k) inp out = queryMat (o2 k) inp out
        rw [h _ List.mem_cons_self k rfl]
    rw [this]

lemma afterM0_indep (hv : A.Valid .indep) (mode mode' : GameMode) (ω : GSample n n m m)
    (t : ZMod 2 × ZMod 2) : A.afterM0 mode ω = A.afterM0 mode' (setT ω t) := by
  have e : A.gmat (gOrc mode ω) A.g0M = A.gmat (gOrc mode' (setT ω t)) A.g0M := by
    unfold MSAdv.gmat
    refine circ_orc _ _ _ (fun g hg k hk => ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    have : k = .memT ∨ k = .memS := by
      refine hv.c0M.2 g' hg' k ?_
      cases g' with
      | one c U => exact hk
      | two c t U => exact hk
      | query o inp out => exact hk
    rcases this with rfl | rfl <;> rfl
  unfold MSAdv.afterM0
  rw [e]
  rfl

lemma circ_isoL {ι κ : Type} [Fintype ι] [DecidableEq ι] {inLen outLen : κ → ℕ}
    (orc : OracleAssign κ inLen outLen) (gs : List (Gate ι κ inLen outLen))
    (h : ∀ g ∈ gs, g.WellFormed) : Q713BCore.Iso (circMat orc gs) := by
  induction gs with
  | nil =>
    intro ψ
    rw [circMat_nil, one_mulVec]
  | cons g gs ih =>
    intro ψ
    rw [circMat_cons, ← mulVec_mulVec, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Q713BCore.gate_iso orc g (h g List.mem_cons_self)]

lemma gmat_isoL (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m))
    (gs : GCirc A.W (n + n + n) m m) (h : ∀ g ∈ gs, g.WellFormed) :
    Q713BCore.Iso (A.gmat orc gs) := by
  unfold MSAdv.gmat
  refine circ_isoL _ _ (fun g hg => ?_)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact wf_map _ Sum.inr_injective _ (h g' hg')

open Classical in
noncomputable def wt (B : MSAdv n n m m) (mode : GameMode) (ω : GSample n n m m) : ℝ :=
  ∑ f : Bits (Fin n ⊕ B.W),
    if (∀ j, f (Sum.inr (B.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (B.b0R j)) = ω.2.2.2.2.2.1 j) ∧
        (∀ j, f (Sum.inr (B.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (B.b1R j)) = ω.2.2.2.2.2.2 j)
    then Complex.normSq (B.finalSt mode ω f) else 0

lemma winProb_eq (B : MSAdv n n m m) (mode : GameMode) :
    B.winProb mode = avg (wt B mode) := by
  unfold MSAdv.winProb wt
  rfl

lemma wt_le (hv : A.Valid .indep) (ω : GSample n n m m) :
    wt A .indep ω ≤ normSq (A.afterM0 .indep ω) := by
  have h1 : wt A .indep ω ≤ normSq (A.finalSt .indep ω) := by
    unfold wt normSq
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs
    · exact le_refl _
    · exact Complex.normSq_nonneg _
  refine h1.trans (le_of_eq ?_)
  unfold MSAdv.finalSt MSAdv.beforeSplit
  rw [gmat_isoL A _ A.g1R (fun g hg => (hv.c1R g hg).1),
    gmat_isoL A _ A.g1L (fun g hg => (hv.c1L g hg).1),
    gmat_isoL A _ (A.g2M _) (fun g hg => (hv.c2M _ g hg).1),
    gmat_isoL A _ A.g0R (fun g hg => (hv.c0R.1 g hg).1),
    gmat_isoL A _ A.g0L (fun g hg => (hv.c0L.1 g hg).1),
    gmat_isoL A _ (A.g1M _) (fun g hg => ((hv.c1M _).1 g hg).1)]

lemma wt_asS (ω : GSample n n m m) (hv : A.Valid .indep) :
    wt (asS A) .search ω = wt A .indep (setT ω (0, 1)) := by
  have o : gOrc (ne := n) (m0 := m) (m1 := m) .search ω = gOrc .indep (setT ω (0, 1)) := by
    funext k
    cases k <;> rfl
  have a : (asS A).afterM0 .search ω = A.afterM0 .indep (setT ω (0, 1)) :=
    afterM0_indep A hv .search .indep ω (0, 1)
  have f : (asS A).finalSt .search ω = A.finalSt .indep (setT ω (0, 1)) := by
    unfold MSAdv.finalSt MSAdv.beforeSplit
    rw [a, o]
    rfl
  unfold wt
  rw [f]
  rfl

lemma avg_setT (F : GSample n n m m → ℝ) :
    avg (fun ω => ∑ t : ZMod 2 × ZMod 2, F (setT ω t)) = 4 * avg F := by
  let σ : GSample n n m m × (ZMod 2 × ZMod 2) → GSample n n m m × (ZMod 2 × ZMod 2) :=
    fun p => (setT p.1 p.2, (p.1.2.2.2.1, p.1.2.2.2.2.1))
  have inv : Function.Involutive σ := fun p => rfl
  have h : ∑ ω : GSample n n m m, ∑ t : ZMod 2 × ZMod 2, F (setT ω t) =
      ∑ ω : GSample n n m m, ∑ _t : ZMod 2 × ZMod 2, F ω := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Equiv.sum_comp (Function.Involutive.toPerm σ inv) (fun p => F p.1)
  have c : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  unfold avg
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

lemma avg_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω)
    (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_sub {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib, mul_sub]

lemma avg_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, mul_add]

lemma avg_const_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun ω => c * f ω) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma avg_sqrt {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) :
    avg (fun ω => Real.sqrt (f ω * g ω)) ≤ Real.sqrt (avg f * avg g) := by
  unfold avg
  set c : ℝ := (Fintype.card Ω : ℝ)⁻¹ with hc
  have c0 : 0 ≤ c := inv_nonneg.2 (Nat.cast_nonneg _)
  have e : c * ∑ ω, f ω * (c * ∑ ω, g ω) = 0 ∨ True := Or.inr trivial
  have r : Real.sqrt (c * (∑ ω, f ω) * (c * ∑ ω, g ω)) =
      c * (Real.sqrt (∑ ω, f ω) * Real.sqrt (∑ ω, g ω)) := by
    have : c * (∑ ω, f ω) * (c * ∑ ω, g ω) = c ^ 2 * ((∑ ω, f ω) * ∑ ω, g ω) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0,
      Real.sqrt_mul (Finset.sum_nonneg fun ω _ => hf ω)]
  rw [r]
  refine mul_le_mul_of_nonneg_left ?_ c0
  have := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) this
  exact Real.sqrt_mul (hf ω) _

/-- The losing probability in the search game is at most four times that of the independent
game, and likewise for any fixed pair of bases. -/
lemma loss_le (hv : A.Valid .indep) (B : MSAdv n n m m) (mode : GameMode) (t0 : ZMod 2 × ZMod 2)
    (hw : ∀ ω, wt B mode ω = wt A .indep (setT ω t0))
    (hP : B.notAbortProb mode = A.notAbortProb .indep) (hpos : 0 < A.notAbortProb .indep) :
    B.lossGivenNotAbort mode ≤ 4 * A.lossGivenNotAbort .indep := by
  set p : GSample n n m m → ℝ := fun ω => normSq (A.afterM0 .indep ω) with hp
  have hPp : A.notAbortProb .indep = avg p := rfl
  have pT : ∀ ω t, p (setT ω t) = p ω := fun ω t => by
    simp only [hp]
    rw [← afterM0_indep A hv .indep .indep ω t]
  have key : avg (fun ω => p ω - wt A .indep (setT ω t0)) ≤
      4 * avg (fun ω => p ω - wt A .indep ω) := by
    rw [← avg_setT (fun ω => p ω - wt A .indep ω)]
    refine avg_mono fun ω => ?_
    have nn : ∀ t, 0 ≤ p (setT ω t) - wt A .indep (setT ω t) := fun t =>
      sub_nonneg.2 (wt_le A hv _)
    have := Finset.single_le_sum (fun t _ => nn t) (Finset.mem_univ t0)
    rwa [pT] at this
  rw [avg_sub, avg_sub] at key
  unfold MSAdv.lossGivenNotAbort
  rw [winProb_eq, winProb_eq, hP]
  have e : wt B mode = fun ω => wt A .indep (setT ω t0) := funext hw
  rw [e]
  rw [hPp] at hpos ⊢
  rw [one_sub_div hpos.ne', one_sub_div hpos.ne', mul_div_assoc']
  exact div_le_div_of_nonneg_right key hpos.le

lemma loss_nonneg (hv : A.Valid .indep) (hpos : 0 < A.notAbortProb .indep) :
    0 ≤ A.lossGivenNotAbort .indep := by
  unfold MSAdv.lossGivenNotAbort
  rw [sub_nonneg, div_le_one hpos, winProb_eq]
  exact avg_mono fun ω => wt_le A hv ω

end games

/-! ### assembly -/

lemma neg_sqrt (νS νH : ℕ → ℝ) (hS : Negligible νS) (hH : Negligible νH) (K : ℝ) (hK : 0 ≤ K) :
    Negligible (fun l => K * Real.sqrt (νS l + νH l)) := by
  refine ⟨fun l => mul_nonneg hK (Real.sqrt_nonneg _), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hS.2 (2 * c + 2) (by linarith)
  obtain ⟨b, hb⟩ := hH.2 (2 * c + 2) (by linarith)
  obtain ⟨d, hd⟩ := exists_nat_ge (2 * K ^ 2 + 2)
  refine ⟨max (max a b) d, fun l hl => ?_⟩
  have h1 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h2 := hb l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl)
  have hld : (d : ℝ) ≤ l := by exact_mod_cast le_trans (le_max_right _ _) hl
  have hl2 : 2 * K ^ 2 + 2 ≤ (l : ℝ) := le_trans hd hld
  have hl0 : (0 : ℝ) < l := by nlinarith
  have hl1 : (1 : ℝ) ≤ l := by nlinarith
  set y : ℝ := (l : ℝ) ^ (-c) with hy
  have y0 : 0 ≤ y := Real.rpow_nonneg hl0.le _
  have split : (l : ℝ) ^ (-(2 * c + 2)) = y ^ 2 * ((l : ℝ) ^ 2)⁻¹ := by
    have : -(2 * c + 2) = (-c) + (-c) + (-(2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_add hl0, Real.rpow_add hl0, ← hy,
      Real.rpow_neg hl0.le ((2 : ℕ) : ℝ), Real.rpow_natCast, sq y]
  have sum : K ^ 2 * (νS l + νH l) ≤ y ^ 2 := by
    have : νS l + νH l ≤ 2 * (y ^ 2 * ((l : ℝ) ^ 2)⁻¹) := by
      rw [← split]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left this (sq_nonneg K)) ?_
    have e : K ^ 2 * (2 * (y ^ 2 * ((l : ℝ) ^ 2)⁻¹)) = y ^ 2 * (2 * K ^ 2 / (l : ℝ) ^ 2) := by
      ring
    rw [e]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  dsimp only
  have : K * Real.sqrt (νS l + νH l) = Real.sqrt (K ^ 2 * (νS l + νH l)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  rw [this]
  calc Real.sqrt (K ^ 2 * (νS l + νH l)) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt sum
    _ = y := Real.sqrt_sq y0

lemma fourth_root (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma qm_upd {n m k : ℕ} (A : MSAdv n n m m) (f g : ZMod 2 → GCirc A.W (n + n + n) m m)
    (impl : (o : GOrc) → List (Gate (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin k)
      Empty Empty.elim Empty.elim))
    (gs : GCirc A.W (n + n + n) m m) (L : List (ExtStep k)) :
    Qm ({ A with g1M := f, g2M := g } : MSAdv n n m m) impl gs L = Qm A impl gs L := by
  unfold Qm
  refine congrArg (fun F => List.foldl F 1 L) (funext fun acc => funext fun s => ?_)
  refine congrArg (· * acc) ?_
  cases s with
  | gate g' => rfl
  | call θ inv c =>
    have e : redSub ({ A with g1M := f, g2M := g } : MSAdv n n m m) impl gs = redSub A impl gs := by
      unfold redSub
      refine List.flatMap_congr fun g' _ => ?_
      cases g' <;> rfl
    cases c with
    | none =>
      unfold redStep
      dsimp only
      rw [e]
    | some c =>
      unfold redStep
      dsimp only
      rw [e]
      rfl

lemma num_asS {n m : ℕ} (E : BBExt n n m m n) (A : MSAdv n n m m)
    (ψ : Bits (Fin n ⊕ A.W) → ℂ) (ω : GSample n n m m) :
    sN E (asS A) (Qm (asS A) E.impl (A.g1M 0) E.prog) (uu E (asS A) ψ (ask E ω)) =
      sS (ES := E) (A := A) ψ (BBExt.skVal ω) := by
  unfold asS
  rw [qm_upd]
  unfold sS QS
  cases A
  rfl

lemma num_asD {n m : ℕ} (E : BBExt n n m m n) (A : MSAdv n n m m)
    (ψ : Bits (Fin n ⊕ A.W) → ℂ) (ω : GSample n n m m) :
    sN E (asD A) (Qm (asD A) E.impl (A.g1M 1) E.prog) (hU E (asD A) (uu E (asD A) ψ (ask E ω))) =
      sH (EH := E) (A := A) ψ (BBExt.skVal ω) := by
  unfold asD
  rw [qm_upd]
  unfold sH QH
  cases A
  rfl

section one

variable {n m : ℕ} (ES EH : BBExt n n m m n) (hS : ES.Valid) (hH : EH.Valid)
  (A : MSAdv n n m m) (hv : A.Valid .indep) (hpos : 0 < A.notAbortProb .indep)

include hS hH hv hpos in
lemma epr_bound (C : ℝ) (hC0 : 0 ≤ C)
    (hsample : ∀ (φ : Bits (Fin n ⊕ A.W) → ℂ) (sk : SK (n + n + n) → ZMod 2),
      normSq φ - C * Real.sqrt (normSq φ *
          ((normSq φ - sS (ES := ES) φ sk) + (normSq φ - sH (EH := EH) φ sk))) ≤
        numE (ES := ES) (EH := EH) (A := A) φ sk) :
    1 - C * Real.sqrt ((1 - ES.stdSucc (asS A) .search) + (1 - EH.hadSucc (asD A) .dual)) ≤
      (extC ES EH).eprSucc A .indep := by
  have hA : ∀ θ, ∀ g ∈ A.g1M θ, g.WellFormed := fun θ g hg => ((hv.c1M θ).1 g hg).1
  set φ : GSample n n m m → Bits (Fin n ⊕ A.W) → ℂ := fun ω => A.afterM0 .indep ω with hφ
  set sk : GSample n n m m → SK (n + n + n) → ZMod 2 := fun ω => BBExt.skVal ω with hsk
  set p : GSample n n m m → ℝ := fun ω => normSq (φ ω) with hp
  set s1 : GSample n n m m → ℝ := fun ω => sS (ES := ES) (A := A) (φ ω) (sk ω) with hs1
  set s2 : GSample n n m m → ℝ := fun ω => sH (EH := EH) (A := A) (φ ω) (sk ω) with hs2
  set num : GSample n n m m → ℝ :=
    fun ω => numE (ES := ES) (EH := EH) (A := A) (φ ω) (sk ω) with hnum
  set P := A.notAbortProb .indep with hP
  have hPp : P = avg p := rfl
  have aS : ∀ ω, (asS A).afterM0 .search ω = φ ω := fun ω => by
    show A.afterM0 .search ω = _
    exact afterM0_indep A hv .search .indep ω (ω.2.2.2.1, ω.2.2.2.2.1)
  have aD : ∀ ω, (asD A).afterM0 .dual ω = φ ω := fun ω => by
    show A.afterM0 .dual ω = _
    exact afterM0_indep A hv .dual .indep ω (ω.2.2.2.1, ω.2.2.2.2.1)
  have PS : (asS A).notAbortProb .search = P := by
    unfold MSAdv.notAbortProb
    refine congrArg avg (funext fun ω => ?_)
    rw [aS]
    rfl
  have PD : (asD A).notAbortProb .dual = P := by
    unfold MSAdv.notAbortProb
    refine congrArg avg (funext fun ω => ?_)
    rw [aD]
    rfl
  have std : ES.stdSucc (asS A) .search = avg s1 / P := by
    have e : ES.stdSucc (asS A) .search =
        (avg fun ω => stdNum ES (asS A) .search ω) / (asS A).notAbortProb .search := rfl
    rw [e, PS]
    refine congrArg (fun F => avg F / P) (funext fun ω => ?_)
    rw [std_eq ES (asS A) hS .search ω (A.g1M 0) (fun _ => rfl), aS]
    exact num_asS ES A (φ ω) ω
  have had : EH.hadSucc (asD A) .dual = avg s2 / P := by
    have e : EH.hadSucc (asD A) .dual =
        (avg fun ω => hadNum EH (asD A) .dual ω) / (asD A).notAbortProb .dual := rfl
    rw [e, PD]
    refine congrArg (fun F => avg F / P) (funext fun ω => ?_)
    rw [had_eq EH (asD A) hH .dual ω (A.g1M 1) (fun _ => rfl), aD]
    exact num_asD EH A (φ ω) ω
  have epr : (extC ES EH).eprSucc A .indep = avg num / P := by
    unfold BBExt.eprSucc
    rw [← hP]
    refine congrArg (fun F => avg F / P) (funext fun ω => ?_)
    have out : ((extC ES EH).output A .indep ω : Bits (XX ES EH A) → ℂ) =
        T ES EH A (chiF (ES := ES) (EH := EH) (A := A) (φ ω) (sk ω)) := by
      have h1 := output_eq (extC ES EH) A .indep ω (a0 (ES := ES) (EH := EH) (sk ω))
        (fun g => ext_iff (extC ES EH).skW (extC_valid hS hH).skW_inj _ g)
      exact h1.trans (run_prog hS hH hA (φ ω) (sk ω))
    show (inner' ((extC ES EH).output A .indep ω : Bits (XX ES EH A) → ℂ)
      (onWires (wEPR (ES := ES) (EH := EH) (A := A)) (proj (BBExt.eprBits n)) *ᵥ
        ((extC ES EH).output A .indep ω : Bits (XX ES EH A) → ℂ))).re = _
    rw [out, epr_num]
    rfl
  have p0 : ∀ ω, 0 ≤ p ω := fun ω => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have l1 : ∀ ω, s1 ω ≤ p ω := fun ω => sS_le (φ ω) (sk ω) hS hA
  have l2 : ∀ ω, s2 ω ≤ p ω := fun ω => sH_le (φ ω) (sk ω) hH hA
  set d : GSample n n m m → ℝ := fun ω => (p ω - s1 ω) + (p ω - s2 ω) with hd
  have d0 : ∀ ω, 0 ≤ d ω := fun ω => add_nonneg (sub_nonneg.2 (l1 ω)) (sub_nonneg.2 (l2 ω))
  have step : P - C * Real.sqrt (P * avg d) ≤ avg num := by
    have h1 : avg (fun ω => p ω - C * Real.sqrt (p ω * d ω)) ≤ avg num :=
      avg_mono fun ω => hsample (φ ω) (sk ω)
    rw [avg_sub, avg_const_mul] at h1
    have h2 := avg_sqrt p d p0 d0
    rw [← hPp] at h1 h2
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h2 hC0) _) h1
  set X : ℝ := (1 - ES.stdSucc (asS A) .search) + (1 - EH.hadSucc (asD A) .dual) with hX
  have dX : avg d = P * X := by
    rw [hd, avg_add, avg_sub, avg_sub, ← hPp, hX, std, had]
    field_simp
  have : Real.sqrt (P * avg d) = P * Real.sqrt X := by
    have : P * avg d = P ^ 2 * X := by rw [dX]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  rw [this] at step
  rw [epr, le_div_iff₀ hpos]
  linarith [step]

end one

end QubitTracking.Dev.Q713L

namespace QubitTracking

open Dev.Q713L PPADSIS.SubexpSIS Dev.Q713D in
theorem chk_theorem_7_9_repaired (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l) :
    ∃ E : (l : ℕ) → BBExt (n l) (n l) (m l) (m l) (n l), BBEfficient E ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l), MSEfficient A .indep →
          (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
            ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .indep) →
          ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
            ∀ l, 1 - C * ((A l).lossGivenNotAbort .indep) ^ (1 / 4 : ℝ) - ν l ≤
              (E l).eprSucc (A l) .indep := by
  obtain ⟨ES, hES, hSmain⟩ := lemma_7_1 n m hn hm hnl
  obtain ⟨EH, hEH, hHmain⟩ := corollary_7_5 n m hn hm hnl
  obtain ⟨C0, C0pos, hC⟩ := corollary_7_7
  obtain ⟨pS, pSb, hpS⟩ := hES
  obtain ⟨pH, pHb, hpH⟩ := hEH
  refine ⟨fun l => extC (ES l) (EH l), ?_, C0 * Real.sqrt (8 * Real.sqrt 2), ?_, ?_⟩
  · refine ⟨fun l => 400 * (pS l + pH l) +
      (5 * ((n l + n l + n l) * (n l + n l + n l) + (n l + n l + n l) + (n l + n l + n l)) +
        20 * n l + 20), ?_, fun l => ⟨extC_valid (hpS l).1 (hpH l).1, ?_⟩⟩
    · have n3 : PolyBounded (fun l => n l + n l + n l) := pb_add (pb_add hn hn) hn
      exact pb_add (pb_mul (pb_const 400) (pb_add pSb pHb))
        (pb_add (pb_add (pb_mul (pb_const 5) (pb_add (pb_add (pb_mul n3 n3) n3) n3))
          (pb_mul (pb_const 20) hn)) (pb_const 20))
    · refine (extC_cost (ES := ES l) (EH := EH l)).trans ?_
      have a := (hpS l).2
      have b := (hpH l).2
      dsimp only
      omega
  · exact mul_pos C0pos (Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))))
  · intro A hAeff hAna
    obtain ⟨pA, pAb, hpA⟩ := hAeff
    obtain ⟨q, qb, hq⟩ := hAna
    have pos : ∀ l, 0 < (A l).notAbortProb .indep := by
      intro l
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (q l) : (0 : ℝ) ≤ q l) h
      linarith [hq l]
    have PS : ∀ l, (asS (A l)).notAbortProb .search = (A l).notAbortProb .indep := by
      intro l
      unfold MSAdv.notAbortProb
      refine congrArg avg (funext fun ω => ?_)
      exact congrArg normSq (afterM0_indep (A l) (hpA l).1 .search .indep ω
        (ω.2.2.2.1, ω.2.2.2.2.1))
    have PD : ∀ l, (asD (A l)).notAbortProb .dual = (A l).notAbortProb .indep := by
      intro l
      unfold MSAdv.notAbortProb
      refine congrArg avg (funext fun ω => ?_)
      exact congrArg normSq (afterM0_indep (A l) (hpA l).1 .dual .indep ω
        (ω.2.2.2.1, ω.2.2.2.2.1))
    obtain ⟨νS, nS, bS⟩ := hSmain (fun l => asS (A l))
      ⟨pA, pAb, fun l => ⟨asS_valid _ (hpA l).1, (asS_size _).trans (hpA l).2⟩⟩
      ⟨q, qb, fun l => by rw [PS]; exact hq l⟩
    obtain ⟨νH, nH, bH⟩ := hHmain (fun l => asD (A l))
      ⟨pA, pAb, fun l => ⟨asD_valid _ (hpA l).1, (asD_size _).trans (hpA l).2⟩⟩
      ⟨q, qb, fun l => by rw [PD]; exact hq l⟩
    refine ⟨fun l => C0 * Real.sqrt (νS l + νH l), neg_sqrt νS νH nS nH C0 C0pos.le,
      fun l => ?_⟩
    have hv := (hpA l).1
    have hS := (hpS l).1
    have hH := (hpH l).1
    have hA : ∀ θ, ∀ g ∈ (A l).g1M θ, g.WellFormed := fun θ g hg => ((hv.c1M θ).1 g hg).1
    have main := epr_bound (ES l) (EH l) hS hH (A l) hv (pos l) C0 C0pos.le
      (fun φ sk => sample_bound φ sk hS hH hA C0 hC)
    set ε := (A l).lossGivenNotAbort .indep with hε
    have ε0 : 0 ≤ ε := loss_nonneg (A l) hv (pos l)
    have lS : (asS (A l)).lossGivenNotAbort .search ≤ 4 * ε :=
      loss_le (A l) hv (asS (A l)) .search (0, 1) (fun ω => wt_asS (A l) ω hv) (PS l) (pos l)
    have lD : (asD (A l)).lossGivenNotAbort .dual ≤ 4 * ε := by
      refine loss_le (A l) hv (asD (A l)) .dual (1, 0) (fun ω => ?_) (PD l) (pos l)
      have o : gOrc (ne := n l) (m0 := m l) (m1 := m l) .dual ω =
          gOrc .indep (setT ω (1, 0)) := by
        funext k
        cases k <;> rfl
      have a : (asD (A l)).afterM0 .dual ω = (A l).afterM0 .indep (setT ω (1, 0)) :=
        afterM0_indep (A l) hv .dual .indep ω (1, 0)
      have f : (asD (A l)).finalSt .dual ω = (A l).finalSt .indep (setT ω (1, 0)) := by
        unfold MSAdv.finalSt MSAdv.beforeSplit
        rw [a, o]
        rfl
      unfold wt
      rw [f]
      rfl
    have root : ∀ x : ℝ, x ≤ 4 * ε → Real.sqrt x ≤ 2 * Real.sqrt ε := by
      intro x hx
      refine (Real.sqrt_le_sqrt hx).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have XS := bS l
    have XH := bH l
    set X : ℝ := (1 - (ES l).stdSucc (asS (A l)) .search) +
      (1 - (EH l).hadSucc (asD (A l)) .dual) with hX
    have Xle : X ≤ (8 * Real.sqrt 2) * Real.sqrt ε + (νS l + νH l) := by
      have k : 0 ≤ 2 * Real.sqrt 2 := by positivity
      have a := mul_le_mul_of_nonneg_left (root _ lS) k
      have b := mul_le_mul_of_nonneg_left (root _ lD) k
      rw [hX]
      linarith
    have nn : 0 ≤ νS l + νH l := add_nonneg (nS.1 l) (nH.1 l)
    have sq : Real.sqrt X ≤
        Real.sqrt (8 * Real.sqrt 2) * ε ^ (1 / 4 : ℝ) + Real.sqrt (νS l + νH l) := by
      have h1 : 0 ≤ (8 * Real.sqrt 2) * Real.sqrt ε := by positivity
      have sub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
        intro a b ha hb
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
          mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
      refine (Real.sqrt_le_sqrt Xle).trans ((sub _ _ h1 nn).trans (le_of_eq ?_))
      rw [Real.sqrt_mul (by positivity), fourth_root ε ε0]
    have fin := mul_le_mul_of_nonneg_left sq C0pos.le
    dsimp only
    rw [mul_add, ← mul_assoc] at fin
    linarith

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_theorem_7_9_repaired := @QubitTracking.chk_theorem_7_9_repaired
