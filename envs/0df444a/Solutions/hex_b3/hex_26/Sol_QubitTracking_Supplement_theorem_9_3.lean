-- Prove2me | solution 1 for QubitTracking.Supplement.theorem_9_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:33:52.558821+00:00
-- url     : https://prove2.me/submissions/5cff0796-8dbc-4763-88e7-83390470639a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_d3.hex_be.Def_QubitTracking_sched95
import Theorems.hex_cc.hex_4b.Thm_QubitTracking_fact_4_5
import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92
import Definitions.hex_37.hex_fb.Def_QubitTracking_Supplement_ndDist95
import Theorems.hex_09.hex_c6.Thm_QubitTracking_Supplement_theorem_9_3_extraction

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

lemma normSq_run (M : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (M g)) (ψ : β → ℂ) :
    normSq (run M L ψ) = normSq ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih =>
    rw [run_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h g List.mem_cons_self]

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

variable {κ : Type} {inLen outLen : κ → ℕ}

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
  have F := QubitTracking.fact_4_5 n n n (3 * n) (by omega)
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

lemma wf_map {ι ι' : Type} {κ : Type} {inL outL : κ → ℕ} (e : ι → ι') (he : Function.Injective e)
    (g : Gate ι κ inL outL) (h : g.WellFormed) : (g.map e).WellFormed := by
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun hc => h (he hc)
  | query k inp out =>
    change Function.Injective (Sum.elim (e ∘ inp) (e ∘ out))
    rw [← Sum.comp_elim]
    exact he.comp h

lemma normSq_init_le {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ)
    (ω : Omega95 n m lam σ.N) : normSq (initState95 P ω) ≤ 1 := by
  classical
  let C : Bits (Fin n ⊕ P.Cell) → Prop := fun f =>
    (∀ i j, f (Sum.inr (P.chalL i j)) = ω.2.2.2.2.2.1 i j) ∧
      (∀ i j, f (Sum.inr (P.chalR i j)) = ω.2.2.2.2.2.2 i j) ∧
      (∀ c, (∀ j, P.input j ≠ c) → (∀ i j, P.chalL i j ≠ c) → (∀ i j, P.chalR i j ≠ c) →
        f (Sum.inr c) = 0)
  let g : Bits (Fin n ⊕ P.Cell) → Bits (Fin n) × Bits (Fin (3 * n)) := fun f =>
    (fun j => f (Sum.inl j), fun j => f (Sum.inr (P.input j)))
  let F : Bits (Fin n) × Bits (Fin (3 * n)) → ℝ := fun p =>
    Complex.normSq (anchorVec n n n ω.1 ω.2.1 ω.2.2.1 p)
  have e : normSq (initState95 P ω) = ∑ f ∈ Finset.univ.filter C, F (g f) := by
    rw [Finset.sum_filter]
    unfold normSq
    refine Finset.sum_congr rfl (fun f _ => ?_)
    unfold initState95
    rw [map_mul]
    by_cases h : C f
    · rw [if_pos h, if_pos h, map_one, mul_one]
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  have inj : Set.InjOn g (Finset.univ.filter C : Set (Bits (Fin n ⊕ P.Cell))) := by
    intro f hf f' hf' h
    rw [Finset.coe_filter] at hf hf'
    obtain ⟨_, h1, h2, h3⟩ := hf
    obtain ⟨_, h1', h2', h3'⟩ := hf'
    funext w
    rcases w with a | c
    · exact congrFun (congrArg Prod.fst h) a
    · by_cases hi : ∃ j, P.input j = c
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun (congrArg Prod.snd h) j
      by_cases hl : ∃ i j, P.chalL i j = c
      · obtain ⟨i, j, rfl⟩ := hl
        rw [h1, h1']
      by_cases hr : ∃ i j, P.chalR i j = c
      · obtain ⟨i, j, rfl⟩ := hr
        rw [h2, h2']
      rw [h3 c (fun j hj => hi ⟨j, hj⟩) (fun i j hj => hl ⟨i, j, hj⟩)
          (fun i j hj => hr ⟨i, j, hj⟩),
        h3' c (fun j hj => hi ⟨j, hj⟩) (fun i j hj => hl ⟨i, j, hj⟩)
          (fun i j hj => hr ⟨i, j, hj⟩)]
  rw [e, ← Finset.sum_image inj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)) (le_of_eq ?_)
  exact normSq_anchor ω.1 ω.2.1 ω.2.2.1

lemma accProb_le_one {n m lam : ℕ} {σ : Sched} (P : Prover95 n m lam σ) (hP : P.Valid) :
    accProb95 P ≤ 1 := by
  classical
  unfold accProb95 avg
  have key : ∀ ω : Omega95 n m lam σ.N,
      (∑ f : Bits (Fin n ⊕ P.Cell),
        if Accepts95 P ω f then
          Complex.normSq (P.finalState (Fin n) (fun _ _ => orc95 ω) (initState95 P ω) f)
        else 0) ≤ 1 := by
    intro ω
    have h1 : normSq (P.finalState (Fin n) (fun _ _ => orc95 ω) (initState95 P ω)) ≤ 1 := by
      rw [finalState_run, normSq_run]
      · exact normSq_init_le P ω
      · intro g hg
        exact gate_iso _ _ (wf_map _ Sum.inr_injective _ (hP.wellFormed g hg))
    refine le_trans (Finset.sum_le_sum (fun f _ => ?_)) h1
    split_ifs
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => key ω)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
  exact inv_mul_le_one

/-! ## The "in particular" clause -/

lemma extracts_mono {n m lam : ℕ} {σ : Sched} {P : Prover95 n m lam σ} {L : ℝ → ℝ}
    {Δ t η β β' : ℝ} (h : ExtractsAt95 P L Δ t η β) (hη : 0 ≤ η) (hβ : β' ≤ β) :
    ExtractsAt95 P L Δ t η β' := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h1, le_trans (mul_le_mul_of_nonneg_right hβ (hη.trans h1)) h2⟩

lemma asym (q p : ℕ → ℕ) (hq : PolyBounded q) (hq1 : ∀ l, 1 ≤ q l) (hp : PolyBounded p)
    (C : ℝ) (hC : 0 < C) (ν : ℕ → ℝ) (hν : Negligible ν) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (η γ : ℝ), 1 ≤ (p l : ℝ) * η → η ≤ 1 →
      (l : ℝ) * (q l : ℝ) ^ 4 ≤ γ →
        1 - 1 / (q l : ℝ) ≤ 1 - C * (Real.log (1 / η) / γ) ^ (1 / 4 : ℝ) - ν l := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨d, hd⟩ := hq
  obtain ⟨l1, h1⟩ := hν.2 ((d : ℝ) + 1) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_ge ((64 * (k : ℝ) * C ^ 4) ^ 2)
  refine ⟨max (max l1 (2 ^ (d + 1))) (max M 2), fun l hl η γ hpη hη1 hγ => ?_⟩
  have hl1 : l1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hld : 2 ^ (d + 1) ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hlM : M ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hl2 : 2 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
  have hqpos : (0 : ℝ) < q l := by exact_mod_cast hq1 l
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hppos : (0 : ℝ) ≤ p l := Nat.cast_nonneg _
  have hηpos : 0 < η := by
    by_contra h
    have : (p l : ℝ) * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hppos (not_lt.1 h)
    linarith
  have hp0 : (0 : ℝ) < p l := by
    rcases hppos.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpη
      linarith
  -- the negligible part
  have hνb : ν l ≤ 1 / (2 * (q l : ℝ)) := by
    refine le_trans (h1 l hl1) ?_
    have e : (l : ℝ) ^ (-((d : ℝ) + 1)) = ((l : ℝ) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg hlpos.le, ← Real.rpow_natCast]
      norm_num
    rw [e, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hq' : (q l : ℝ) ≤ ((l : ℝ) + 2) ^ d := by exact_mod_cast hd l
    have h3 : ((l : ℝ) + 2) ^ d ≤ (2 * l) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have h4 : ((2 : ℝ) ^ (d + 1)) ≤ l := by exact_mod_cast hld
    calc 2 * (q l : ℝ) ≤ 2 * (2 * l) ^ d := by linarith
      _ = 2 ^ (d + 1) * (l : ℝ) ^ d := by rw [mul_pow, pow_succ]; ring
      _ ≤ l * (l : ℝ) ^ d := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (l : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  -- the logarithm
  have hlog0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rwa [le_div_iff₀ hηpos, one_mul])
  have hlog1 : Real.log (1 / η) ≤ k * Real.log ((l : ℝ) + 2) := by
    have h2 : 1 / η ≤ p l := by
      rw [div_le_iff₀ hηpos]; exact hpη
    have h3 : (p l : ℝ) ≤ ((l : ℝ) + 2) ^ k := by exact_mod_cast hk l
    have := Real.log_le_log (by positivity) (h2.trans h3)
    rwa [Real.log_pow] at this
  have hlog2 : Real.log ((l : ℝ) + 2) ≤ 2 * Real.sqrt (2 * l) := by
    have hx : (0 : ℝ) < (l : ℝ) + 2 := by positivity
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
    rw [Real.log_sqrt hx.le] at this
    have h4 : Real.sqrt ((l : ℝ) + 2) ≤ Real.sqrt (2 * l) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsq : 64 * (k : ℝ) * C ^ 4 ≤ Real.sqrt l := by
    refine Real.le_sqrt_of_sq_le (hM.trans ?_)
    exact_mod_cast hlM
  have hs2 : Real.sqrt (2 * l) ≤ 2 * Real.sqrt l := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hlpos.le]
    linarith
  have hmain : Real.log (1 / η) * (16 * C ^ 4) ≤ l := by
    have h5 : Real.log (1 / η) ≤ k * (2 * (2 * Real.sqrt l)) :=
      hlog1.trans (mul_le_mul_of_nonneg_left (hlog2.trans (by linarith)) (Nat.cast_nonneg _))
    calc Real.log (1 / η) * (16 * C ^ 4)
        ≤ (k * (2 * (2 * Real.sqrt l))) * (16 * C ^ 4) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (64 * (k : ℝ) * C ^ 4) * Real.sqrt l := by ring
      _ ≤ Real.sqrt l * Real.sqrt l := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      _ = l := Real.mul_self_sqrt hlpos.le
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  set a : ℝ := 1 / (2 * C * q l) with ha
  have ha0 : 0 ≤ a := by positivity
  have hx : Real.log (1 / η) / γ ≤ a ^ 4 := by
    rw [div_le_iff₀ hγpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hγ (by positivity))
    have e : a ^ 4 * ((l : ℝ) * (q l : ℝ) ^ 4) = l / (16 * C ^ 4) := by
      rw [ha]
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    exact hmain
  have hroot : (Real.log (1 / η) / γ) ^ (1 / 4 : ℝ) ≤ a := by
    have h6 := Real.rpow_le_rpow (div_nonneg hlog0 hγpos.le) hx (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h7 : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
      rw [one_div]
      exact_mod_cast Real.pow_rpow_inv_natCast ha0 (show (4 : ℕ) ≠ 0 by norm_num)
    rwa [h7] at h6
  have hCa : C * a = 1 / (2 * (q l : ℝ)) := by
    rw [ha]; field_simp
  have := mul_le_mul_of_nonneg_left hroot hC.le
  rw [hCa] at this
  have e2 : 1 / (q l : ℝ) = 1 / (2 * (q l : ℝ)) + 1 / (2 * (q l : ℝ)) := by
    field_simp
    ring
  linarith

lemma gamma_ge (l q : ℕ) :
    (l : ℝ) * (q : ℝ) ^ 4 ≤ ((max 1 ⌈(1 : ℝ) * (l : ℝ) * (q : ℝ) ^ 4⌉₊ : ℕ) : ℝ) := by
  rw [one_mul, Nat.cast_max]
  exact le_trans (Nat.le_ceil _) (le_max_right _ _)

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

def Stmt93 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
      ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
        ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
          ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
            (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
              ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                ∀ l, ExtractsAt95 (P l) (fun _ => L) (Δ l) t (accProb95 (P l))
                  (1 - C * (Real.log (1 / accProb95 (P l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                    - ν l)

theorem red93 (H : Stmt93) :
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
                      (1 - 1 / (q l : ℝ))) := by
  refine ⟨?_, H, ?_⟩
  · intro n m Δ γ hpar L hL t
    obtain ⟨hn, hm, _, hΔ, _, hγ⟩ := hpar
    exact family_nd n m (fun l => sched92 L t (Δ l) (γ l)) L
      (fun l i => t + (i : ℝ) * (Δ l / ((γ l : ℝ) + 2)))
      (fun l => served92 L t (Δ l) (γ l) hL (hΔ l).1) hn hm hγ
  · intro q hq hq1
    obtain ⟨C, hC, H'⟩ := H
    refine ⟨1, one_pos, fun n m Δ hpar L hL t P hP p hp' hη => ?_⟩
    obtain ⟨ν, hν, hext⟩ := H' n m Δ _ hpar L hL t P hP p hp' hη
    obtain ⟨l₀, h0⟩ := asym q p hq hq1 hp' C hC ν hν
    refine ⟨l₀, fun l hl => ?_⟩
    obtain ⟨_, _, hval⟩ := hP
    have hacc := accProb_le_one (P l) (hval l).1
    have hpos : 0 ≤ accProb95 (P l) := by
      by_contra h
      have : (p l : ℝ) * accProb95 (P l) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 h).le
      have := hη l
      linarith
    exact extracts_mono (hext l) hpos (h0 l hl _ _ (hη l) hacc (gamma_ge l (q l)))

end QubitTracking.Dev.Q713E
end

section
set_option autoImplicit false

namespace QubitTracking.Supplement

theorem chk_theorem_9_3 :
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
                      (1 - 1 / (q l : ℝ))) :=
  QubitTracking.Dev.Q713E.red93 @QubitTracking.Supplement.theorem_9_3_extraction

end QubitTracking.Supplement
end

theorem solution : type_of% @QubitTracking.Supplement.chk_theorem_9_3 := @QubitTracking.Supplement.chk_theorem_9_3
