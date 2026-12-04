-- Prove2me | solution 1 for QubitTracking.theorem_7_9
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:39:46.653204+00:00
-- url     : https://prove2.me/submissions/02d7fa80-d4a0-49ed-af73-f9f7ea6d8566

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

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

lemma gate_mat_local (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (f f' : Bits ι) (hM : g.mat orc f f' ≠ 0) (i : ι) (hi : ¬ g.Touches i) : f i = f' i := by
  cases g with
  | one c U =>
    simp only [Gate.mat, onWires] at hM
    split_ifs at hM with h
    · exact h i (fun _ e => hi e.symm)
    · exact absurd rfl hM
  | two c₁ c₂ U =>
    simp only [Gate.mat, onWires] at hM
    split_ifs at hM with h
    · refine h i (fun j e => hi ?_)
      fin_cases j <;> simp [pairWires] at e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · exact absurd rfl hM
  | query k inp out =>
    simp only [Gate.mat, queryMat] at hM
    split_ifs at hM with h
    · exact h.1 i (fun j e => hi (Or.inr ⟨j, e⟩))
    · exact absurd rfl hM

/-- `M` is block diagonal for the key `K`. -/
def Keeps {α β : Type*} (K : α → β) (M : Matrix α α ℂ) : Prop :=
  ∀ f g, M f g ≠ 0 → K f = K g

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

omit [Fintype α] in
lemma keeps_one : Keeps K (1 : Matrix α α ℂ) := fun f g h => by
  rw [Matrix.one_apply] at h
  split_ifs at h with e
  · rw [e]
  · exact absurd rfl h

omit [DecidableEq α] in
lemma keeps_mul {M N : Matrix α α ℂ} (hM : Keeps K M) (hN : Keeps K N) : Keeps K (M * N) := by
  intro f g h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hM _ _ (left_ne_zero_of_mul hk)).trans (hN _ _ (right_ne_zero_of_mul hk))

omit [Fintype α] [DecidableEq α] in
lemma keeps_conjTranspose {M : Matrix α α ℂ} (hM : Keeps K M) : Keeps K Mᴴ := by
  intro f g h
  rw [Matrix.conjTranspose_apply] at h
  exact (hM g f (fun e => h (by rw [e, star_zero]))).symm

omit [Fintype α] [DecidableEq α] in
lemma keeps_add {M N : Matrix α α ℂ} (hM : Keeps K M) (hN : Keeps K N) : Keeps K (M + N) := by
  intro f g h
  rw [Matrix.add_apply] at h
  by_cases e : M f g = 0
  · rw [e, zero_add] at h
    exact hN _ _ h
  · exact hM _ _ e

omit [Fintype α] in
lemma keeps_diagonal (d : α → ℂ) : Keeps K (Matrix.diagonal d) := by
  intro f g h
  rw [Matrix.diagonal_apply] at h
  split_ifs at h with e
  · rw [e]
  · exact absurd rfl h

end Keeps

lemma foldl_closed {α β : Type*} [Monoid β] (P : β → Prop) (F : α → β)
    (hmul : ∀ a b, P a → P b → P (a * b)) (l : List α) (hl : ∀ x ∈ l, P (F x)) (acc : β)
    (hacc : P acc) : P (l.foldl (fun acc x => F x * acc) acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
      (hmul _ _ (hl a List.mem_cons_self) hacc)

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

def notF (v : Bits (Fin 1)) : Bits (Fin 1) := fun i => v i + 1

lemma notF_inv : Function.Involutive notF := fun v => by
  funext i
  simp only [notF, add_assoc, CharTwo.add_self_eq_zero, add_zero]

def cnotF (v : Bits (Fin 2)) : Bits (Fin 2) := ![v 0, v 1 + v 0]

lemma cnotF_inv : Function.Involutive cnotF := fun v => by
  funext i
  fin_cases i <;> simp [cnotF, add_assoc, CharTwo.add_self_eq_zero]

def notG (c : ι) : Gate ι κ inLen outLen := .one c (permU notF notF_inv)

def cnotG (c t : ι) : Gate ι κ inLen outLen := .two c t (permU cnotF cnotF_inv)

lemma not_mat (orc : OracleAssign κ inLen outLen) (c : ι) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((notG c : Gate ι κ inLen outLen).mat orc) σ ∧
      ∀ g, σ g = Function.update g c (g c + 1) := by
  have hinv : Function.Involutive (fun g : Bits ι => Function.update g c (g c + 1)) := by
    intro g
    simp [add_assoc, CharTwo.add_self_eq_zero]
  refine ⟨hinv.toPerm _, ?_, fun g => rfl⟩
  have e : (notG c : Gate ι κ inLen outLen).mat orc =
      permM (fun g : Bits ι => Function.update g c (g c + 1)) := by
    ext f g
    show onWires (fun _ : Fin 1 => c) (permM notF) f g = _
    unfold onWires permM
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      dsimp only
      by_cases hi : i = c
      · subst hi
        rw [Function.update_self]
        exact congrFun h2 0
      · rw [Function.update_of_ne hi]
        exact h1 i (fun _ e => hi e.symm)
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      all_goals dsimp only
      · rw [Function.update_of_ne (fun e => hi 0 e.symm)]
      · funext j
        simp [notF]
  intro ψ h
  rw [e]
  exact permM_mulVec _ hinv.injective ψ h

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

/-! ### The anchor state -/

section Anchor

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

lemma colSpan_mono {d : ℕ} (U : GL (Fin d) (ZMod 2)) {k k' : ℕ} (h : k ≤ k') :
    colSpan U k ≤ colSpan U k' :=
  Submodule.span_mono (fun _ ⟨j, hj, e⟩ => ⟨j, lt_of_lt_of_le hj h, e⟩)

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

variable {n : ℕ} (U : GL (Fin (n + n + n)) (ZMod 2)) (u' v' : Bits (Fin n))

lemma blk_mid_high (x : Bits (Fin n)) (j : Fin (n + n + n)) (hj : n + n ≤ (j : ℕ)) :
    blk (nh := n) (ns := n) (d := n + n + n) 0 x 0 j = 0 := by
  unfold blk
  rw [dif_neg (by omega), dif_neg (by omega)]
  split_ifs <;> rfl

lemma blk_mid_val (x : Bits (Fin n)) (i : Fin n) (h : n + (i : ℕ) < n + n + n) :
    blk (nh := n) (ns := n) (d := n + n + n) 0 x 0 ⟨n + i, h⟩ = x i := by
  unfold blk
  have hi := i.2
  rw [dif_neg (by simp), dif_pos (by simp)]
  congr 1
  ext
  simp

/-- A vessel value in the support lies in `T + v`. -/
lemma supp_memT (x : Bits (Fin n)) (b : Bits (Fin (n + n + n)))
    (h : anchorVec n n n U u' v' (x, b) ≠ 0) : b - anchorV n n n U v' ∈ anchorT n n U := by
  unfold anchorVec at h
  simp only at h
  split_ifs at h with hs
  · have h1 := colSpan_mono U (Nat.le_add_right n n) hs
    have h2 := mulVec_mem_colSpan U (n + n) (blk (nh := n) (ns := n) 0 x 0) (blk_mid_high x)
    have := Submodule.add_mem _ h1 h2
    unfold anchorT
    convert this using 1
    abel
  · exact absurd rfl h

/-- The vessel value determines the anchor value. -/
lemma supp_anchor (x : Bits (Fin n)) (b : Bits (Fin (n + n + n)))
    (h : anchorVec n n n U u' v' (x, b) ≠ 0) (i : Fin n) :
    x i = ((↑U⁻¹ : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
      (b - anchorV n n n U v')) ⟨n + i, by omega⟩ := by
  unfold anchorVec at h
  simp only at h
  split_ifs at h with hs
  · have h0 := inv_mulVec_colSpan U n _ hs ⟨n + i, by omega⟩ (by simp)
    rw [sub_right_comm, Matrix.mulVec_sub, inv_mulVec_mulVec, Pi.sub_apply, blk_mid_val,
      sub_eq_zero] at h0
    exact h0.symm
  · exact absurd rfl h

/-- The value of the amplitude on the support. -/
lemma anchor_normSq (x y : Bits (Fin n)) :
    Complex.normSq (anchorVec n n n U u' v' (x,
      (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
        + anchorV n n n U v'
        + (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
          blk (ne := n) (ns := n) y 0 0)) = ((2 : ℝ) ^ (n + n))⁻¹ := by
  have hs : (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
      blk (ne := n) (ns := n) y 0 0 ∈ anchorS n U := by
    refine mulVec_mem_colSpan U n _ (fun j hj => ?_)
    unfold blk
    rw [dif_neg (by omega)]
    split_ifs <;> rfl
  unfold anchorVec
  simp only
  have e : ∀ a b c : Bits (Fin (n + n + n)), a + b + c - a - b = c := fun a b c => by abel
  rw [e, if_pos hs, Complex.normSq_mul, map_inv₀, map_pow, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num)]
  have : Complex.normSq (sgn ((U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
      blk (ne := n) (ns := n) y 0 0 ⬝ᵥ anchorU n n n U u')) = 1 := by
    unfold sgn
    rw [map_pow, Complex.normSq_neg, map_one, one_pow]
  rw [this, mul_one]

end Anchor

/-! ### The adversary -/

inductive Wire (d m : ℕ) : Type
  | vin (j : Fin d)
  | abort
  | z (j : Fin d)
  | w (j : Fin d)
  | o (s : Bool) (j : Fin (m + 1))
  | b (s side : Bool) (j : Fin m)
  deriving DecidableEq, Fintype

section Adv

variable (n m : ℕ)

abbrev Circ : Type := GCirc (Wire (n + n + n) m) (n + n + n) m m

def circ0 : Circ n m :=
  .query .memS (fun j => .w j) (fun _ : Fin 1 => .abort) :: notG .abort ::
    (List.finRange (n + n + n)).map (fun j => cnotG (.vin j) (.z j))

def inW (θ : ZMod 2) (j : Fin (n + n + n)) : Wire (n + n + n) m :=
  if θ = 0 then .z j else .w j

def copies (s : Bool) : Circ n m :=
  (List.finRange m).map (fun j => cnotG (.o s j.castSucc) (.b s false j)) ++
    (List.finRange m).map (fun j => cnotG (.o s j.castSucc) (.b s true j))

def circ1 (θ : ZMod 2) : Circ n m :=
  .query .stage0 (inW n m θ) (fun j : Fin (m + 1) => .o false j) :: copies n m false

def circ2 (θ : ZMod 2) : Circ n m :=
  .query .stage1 (inW n m θ) (fun j : Fin (m + 1) => .o true j) :: copies n m true

def isM' : Wire (n + n + n) m → Bool
  | .z _ => true
  | .w _ => true
  | .o s _ => s
  | .b s _ _ => s
  | _ => false

def isM : Wire (n + n + n) m → Bool
  | .vin _ => false
  | .abort => false
  | _ => true

def adv (on : Bool) : MSAdv n n m m where
  W := Wire (n + n + n) m
  vin := .vin
  abortW := .abort
  wL := Finset.univ.image .vin
  wM := Finset.univ.filter (fun x => isM n m x = true)
  wR := ∅
  wML := Finset.univ.image (.b false false)
  wM' := Finset.univ.filter (fun x => isM' n m x = true)
  wMR := Finset.univ.image (.b false true)
  b0L := .b false false
  b0R := .b false true
  wM'L := Finset.univ.image (.b true false)
  wM'R := Finset.univ.image (.b true true)
  b1L := .b true false
  b1R := .b true true
  g0M := if on then circ0 n m else []
  g1M := fun θ => if on then circ1 n m θ else []
  g0L := []
  g0R := []
  g2M := fun θ => if on then circ2 n m θ else []
  g1L := []
  g1R := []

lemma in_out_inj (θ : ZMod 2) (s : Bool) :
    Function.Injective (Sum.elim (inW n m θ) (fun j : Fin (m + 1) => Wire.o s j)) := by
  rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr, inW] at h
  · split_ifs at h <;> cases h <;> rfl
  · split_ifs at h
  · split_ifs at h
  · cases h; rfl

lemma mem_copies (s : Bool) (g : Gate (Wire (n + n + n) m) GOrc (gInLen (n + n + n))
    (gOutLen m m)) (hg : g ∈ copies n m s) :
    ∃ (j : Fin m) (side : Bool), g = cnotG (.o s j.castSucc) (.b s side j) := by
  unfold copies at hg
  rcases List.mem_append.1 hg with h | h <;> obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
  · exact ⟨j, false, rfl⟩
  · exact ⟨j, true, rfl⟩

lemma w_abort_inj {α : Type} {k : ℕ} (f : Fin k → α) (x : α) (hf : Function.Injective f)
    (hx : ∀ a, f a ≠ x) : Function.Injective (Sum.elim f (fun _ : Fin 1 => x)) := by
  rintro (a | a) (c | c) h
  · exact congrArg _ (hf h)
  · exact absurd h (hx a)
  · exact absurd h.symm (hx c)
  · exact congrArg _ (Subsingleton.elim a c)

lemma adv_valid (on : Bool) : (adv n m on).Valid .indep := by
  have c0 : MSAdv.CircOn (Finset.univ) (circ0 n m) ∧
      MSAdv.CircQueries (fun o => o = .memT ∨ o = .memS) (circ0 n m) := by
    constructor
    · intro g hg
      refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
      unfold circ0 at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact w_abort_inj (fun j => Wire.w j) .abort (fun a b h => by cases h; rfl)
          (fun a h => by cases h)
      rcases List.mem_cons.1 hg with rfl | hg
      · trivial
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
      exact fun h => by cases h
    · intro g hg o ho
      unfold circ0 at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inr (Eq.symm ho)
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ho.elim
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
      exact ho.elim
  have cc : ∀ (s : Bool) (S : Finset (Wire (n + n + n) m)),
      (∀ j, Wire.o s j ∈ S) → (∀ side j, Wire.b s side j ∈ S) →
      MSAdv.CircOn S (copies n m s) := by
    intro s S ho hb g hg
    obtain ⟨j, side, rfl⟩ := mem_copies n m s g hg
    refine ⟨fun h => (by cases h), fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact ho _
    · exact hb _ _
  have cs : ∀ (s : Bool) (k : GOrc) (θ : ZMod 2) (S : Finset (Wire (n + n + n) m))
      (g : Gate (Wire (n + n + n) m) GOrc (gInLen (n + n + n)) (gOutLen m m))
      (inp : Fin (gInLen (n + n + n) k) → Wire (n + n + n) m)
      (out : Fin (gOutLen m m k) → Wire (n + n + n) m),
      g = .query k inp out → Function.Injective (Sum.elim inp out) →
      (∀ j, inp j ∈ S) → (∀ j, out j ∈ S) → g.WellFormed ∧ ∀ w, g.Touches w → w ∈ S := by
    intro s k θ S g inp out e hinj hi ho
    subst e
    refine ⟨hinj, fun x hx => ?_⟩
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hi j
    · exact ho j
  have c1 : ∀ θ, MSAdv.CircOn (adv n m on).wM (circ1 n m θ) ∧
      MSAdv.CircQueries (m0 := m) (m1 := m) (d := n + n + n) (fun o => o ≠ .stage1)
        (circ1 n m θ) := by
    intro θ
    constructor
    · intro g hg
      unfold circ1 at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · refine cs false .stage0 θ _ _ _ _ rfl (in_out_inj n m θ false) (fun j => ?_)
          (fun j => ?_)
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          unfold inW
          split_ifs <;> rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · exact cc false _ (fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) g hg
    · intro g hg o ho
      unfold circ1 at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · intro h
        have : GOrc.stage0 = o := ho
        rw [h] at this
        cases this
      · obtain ⟨j, side, rfl⟩ := mem_copies n m false g hg
        exact ho.elim
  have c2 : ∀ θ, MSAdv.CircOn (adv n m on).wM' (circ2 n m θ) := by
    intro θ g hg
    unfold circ2 at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine cs true .stage1 θ _ _ _ _ rfl (in_out_inj n m θ true) (fun j => ?_) (fun j => ?_)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        unfold inW
        split_ifs <;> rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · exact cc true _ (fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) g hg
  have nil : ∀ S : Finset (Wire (n + n + n) m),
      MSAdv.CircOn (m0 := m) (m1 := m) (d := n + n + n) S [] :=
    fun S g hg => absurd hg List.not_mem_nil
  have nilq : ∀ ok : GOrc → Prop,
      MSAdv.CircQueries (W := Wire (n + n + n) m) (m0 := m) (m1 := m) (d := n + n + n) ok [] :=
    fun ok g hg => absurd hg List.not_mem_nil
  refine
    { vin_inj := fun a b h => by cases h; rfl
      abort_out := ?_
      split0 := ?_
      split1 := ?_
      split2 := ?_
      ans0 := ?_
      ans1 := ?_
      c0M := ?_
      c1M := ?_
      c0L := ⟨nil _, nilq _⟩
      c0R := ⟨nil _, nilq _⟩
      c2M := ?_
      c1L := nil _
      c1R := nil _
      noTheta := ?_ }
  · show Wire.abort ∉ Finset.univ.image Wire.vin ∪
        Finset.univ.filter (fun x => isM n m x = true) ∪ ∅
    intro h
    rw [Finset.union_empty, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨j, _, e⟩ := Finset.mem_image.1 h
      cases e
    · have := (Finset.mem_filter.1 h).2
      cases this
  · show Disjoint (Finset.univ.image Wire.vin) (Finset.univ.filter (fun x => isM n m x = true)) ∧
      Disjoint (Finset.univ.image Wire.vin) ∅ ∧
      Disjoint (Finset.univ.filter (fun x => isM n m x = true)) ∅
    refine ⟨?_, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    intro h
    have := (Finset.mem_filter.1 h).2
    cases this
  · show Finset.univ.image (Wire.b false false) ⊆ Finset.univ.filter (fun x => isM n m x = true) ∧
      Finset.univ.filter (fun x => isM' n m x = true) ⊆
        Finset.univ.filter (fun x => isM n m x = true) ∧
      Finset.univ.image (Wire.b false true) ⊆ Finset.univ.filter (fun x => isM n m x = true) ∧
      Disjoint (Finset.univ.image (Wire.b false false))
        (Finset.univ.filter (fun x => isM' n m x = true)) ∧
      Disjoint (Finset.univ.image (Wire.b (d := n + n + n) (m := m) false false))
        (Finset.univ.image (Wire.b false true)) ∧
      Disjoint (Finset.univ.filter (fun x => isM' n m x = true))
        (Finset.univ.image (Wire.b false true))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      cases x <;> first | rfl | cases this
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      intro h
      have := (Finset.mem_filter.1 h).2
      cases this
    · rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, _, e⟩ := Finset.mem_image.1 hy
      cases e
    · rw [Finset.disjoint_right]
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      intro h
      have := (Finset.mem_filter.1 h).2
      cases this
  · show Finset.univ.image (Wire.b true false) ⊆ Finset.univ.filter (fun x => isM' n m x = true) ∧
      Finset.univ.image (Wire.b true true) ⊆ Finset.univ.filter (fun x => isM' n m x = true) ∧
      Disjoint (Finset.univ.image (Wire.b (d := n + n + n) (m := m) true false))
        (Finset.univ.image (Wire.b true true))
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, _, e⟩ := Finset.mem_image.1 hy
      cases e
  · refine ⟨fun a b h => by cases h; rfl, fun a b h => by cases h; rfl,
      fun j => ?_, fun j => ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · refine ⟨fun a b h => by cases h; rfl, fun a b h => by cases h; rfl,
      fun j => ?_, fun j => ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · cases on
    · exact ⟨nil _, nilq _⟩
    · exact c0
  · intro θ
    cases on
    · exact ⟨nil _, nilq _⟩
    · exact c1 θ
  · intro θ
    cases on
    · exact nil _
    · exact c2 θ
  · rintro (h | h) <;> cases h

/-! #### The initial state -/

variable (on : Bool) (ω : GSample n n m m)

abbrev G : Type := Bits (Fin n ⊕ Wire (n + n + n) m)

lemma init_supp (h : G n m) (hh : (adv n m on).init ω h ≠ 0) :
    anchorVec n n n ω.1 ω.2.1 ω.2.2.1
        (fun j => h (Sum.inl j), fun j => h (Sum.inr (.vin j))) ≠ 0 ∧
      ∀ x : Wire (n + n + n) m, (∀ j, Wire.vin j ≠ x) → h (Sum.inr x) = 0 := by
  unfold MSAdv.init at hh
  refine ⟨left_ne_zero_of_mul hh, ?_⟩
  have := right_ne_zero_of_mul hh
  split_ifs at this with c
  · exact c
  · exact absurd rfl this

lemma init_normSq : 1 ≤ normSq ((adv n m on).init ω) := by
  classical
  set bv : Bits (Fin n) → Bits (Fin n) → Bits (Fin (n + n + n)) := fun x y =>
    (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
      + anchorV n n n ω.1 ω.2.2.1
      + (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
          blk (ne := n) (ns := n) y 0 0 with hbv
  set F : Bits (Fin n) × Bits (Fin n) → G n m := fun p =>
    Sum.elim p.1 (fun x => match x with
      | .vin j => bv p.1 p.2 j
      | _ => 0) with hF
  have hFinj : Function.Injective F := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have hx : x = x' := funext fun i => congrFun e (Sum.inl i)
    subst hx
    have hb : bv x y = bv x y' := funext fun j => congrFun e (Sum.inr (.vin j))
    simp only [hbv, add_right_inj] at hb
    have hb' := congrArg (fun z => (↑(ω.1)⁻¹ :
      Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ z) hb
    simp only [inv_mulVec_mulVec] at hb'
    refine Prod.ext rfl (funext fun i => ?_)
    have := congrFun hb' ⟨i, by omega⟩
    simpa [blk, i.2] using this
  have hval : ∀ p, Complex.normSq ((adv n m on).init ω (F p)) = ((2 : ℝ) ^ (n + n))⁻¹ := by
    intro p
    have h0 : ∀ x : Wire (n + n + n) m, (∀ j, Wire.vin j ≠ x) → F p (Sum.inr x) = 0 := by
      intro x hx
      cases x with
      | vin j => exact absurd rfl (hx j)
      | _ => rfl
    have e : (adv n m on).init ω (F p) =
        anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (p.1, bv p.1 p.2) := by
      unfold MSAdv.init
      have c : ∀ w : (adv n m on).W, (∀ j, (adv n m on).vin j ≠ w) → F p (Sum.inr w) = 0 := h0
      split_ifs with d
      · rw [mul_one]
        rfl
      · exact absurd c d
    rw [e]
    exact anchor_normSq ω.1 ω.2.1 ω.2.2.1 p.1 p.2
  have hsum : ∑ p, Complex.normSq ((adv n m on).init ω (F p)) = 1 := by
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, ← pow_add]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  rw [← hsum]
  unfold normSq
  calc ∑ p, Complex.normSq ((adv n m on).init ω (F p))
      = ∑ f ∈ Finset.univ.image F, Complex.normSq ((adv n m on).init ω f) :=
        (Finset.sum_image (f := fun f => Complex.normSq ((adv n m on).init ω f))
          (fun a _ b _ e => hFinj e)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Complex.normSq_nonneg _)

/-! #### The action of `𝒜⁰_M` -/

lemma acts0 (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m)) :
    ∃ Φ : G n m ≃ G n m,
      Acts (circMat orc ((circ0 n m).map (Gate.map (Sum.inr : _ → Fin n ⊕ Wire (n + n + n) m)))) Φ ∧
      (∀ h i, Φ h (Sum.inl i) = h (Sum.inl i)) ∧
      (∀ h j, Φ h (Sum.inr (.vin j)) = h (Sum.inr (.vin j))) ∧
      (∀ h j, Φ h (Sum.inr (.z j)) = h (Sum.inr (.z j)) + h (Sum.inr (.vin j))) ∧
      (∀ h j, Φ h (Sum.inr (.w j)) = h (Sum.inr (.w j))) ∧
      (∀ h s j, Φ h (Sum.inr (.o s j)) = h (Sum.inr (.o s j))) ∧
      (∀ h s side j, Φ h (Sum.inr (.b s side j)) = h (Sum.inr (.b s side j))) ∧
      (∀ h, Φ h (Sum.inr .abort) = h (Sum.inr .abort) +
        orc .memS (fun j => h (Sum.inr (.w j))) (0 : Fin 1) + 1) := by
  set e : Wire (n + n + n) m → Fin n ⊕ Wire (n + n + n) m := Sum.inr with he
  have hmap : (circ0 n m).map (Gate.map e) =
      Gate.query .memS (fun j => e (.w j)) (fun _ : Fin 1 => e .abort) :: notG (e .abort) ::
        (List.finRange (n + n + n)).map (fun j => cnotG (e (.vin j)) (e (.z j))) := by
    simp only [circ0, List.map_cons, List.map_map]
    rfl
  have hinj : Function.Injective (Sum.elim (fun j : Fin (n + n + n) => e (.w j))
      (fun _ : Fin 1 => e .abort)) :=
    w_abort_inj _ _ (fun a b h => by cases h; rfl) (fun a h => by cases h)
  obtain ⟨σ1, a1, q1, q2⟩ := query_acts orc .memS (fun j : Fin (n + n + n) => e (.w j))
    (fun _ : Fin 1 => e .abort) hinj
  obtain ⟨σ2, a2, n1⟩ := not_mat (ι := Fin n ⊕ Wire (n + n + n) m) orc (e .abort)
  obtain ⟨Φ3, a3, c1, c2⟩ := cnots_acts (ι := Fin n ⊕ Wire (n + n + n) m) orc
    (fun j : Fin (n + n + n) => e (.vin j)) (fun j => e (.z j))
    (fun i j h => by simp [he] at h) (fun a b h => by simpa [he] using h)
    _ (List.nodup_finRange _)
  refine ⟨σ1.trans (σ2.trans Φ3), ?_, ?_⟩
  · rw [hmap]
    exact acts_cons orc _ _ _ _ a1 (acts_cons orc _ _ _ _ a2 a3)
  have keep : ∀ h x, x ≠ e .abort → (∀ j, x ≠ e (.z j)) →
      (σ1.trans (σ2.trans Φ3)) h x = h x := by
    intro h x hx hz
    rw [Equiv.trans_apply, Equiv.trans_apply, c2 _ _ (fun j _ => (hz j).symm), n1,
      Function.update_of_ne hx, q2 _ _ (fun _ => hx.symm)]
  have keep' : ∀ h x, x ≠ e .abort → (σ2 (σ1 h)) x = h x := by
    intro h x hx
    rw [n1, Function.update_of_ne hx, q2 _ _ (fun _ => hx.symm)]
  refine ⟨fun h i => keep h _ (by simp [he]) (by simp [he]),
    fun h j => keep h _ (by simp [he]) (by simp [he]), fun h j => ?_,
    fun h j => keep h _ (by simp [he]) (by simp [he]),
    fun h s j => keep h _ (by simp [he]) (by simp [he]),
    fun h s side j => keep h _ (by simp [he]) (by simp [he]), fun h => ?_⟩
  · have := c1 (σ2 (σ1 h)) j (List.mem_finRange j)
    rw [keep' h _ (by simp [he]), keep' h _ (by simp [he])] at this
    exact this
  · rw [Equiv.trans_apply, Equiv.trans_apply, c2 _ (Sum.inr .abort) (fun j _ => by simp [he]), n1,
      Function.update_self, q1 h (0 : Fin 1)]
    rfl

/-! #### The action of `𝒜¹_M`, `𝒜²_M` -/

lemma acts12 (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m)) (s : Bool) (k : GOrc)
    (hk : gOutLen m m k = m + 1) (θ : ZMod 2)
    (inp : Fin (n + n + n) → Fin n ⊕ Wire (n + n + n) m)
    (hinp : inp = fun j => Sum.inr (inW n m θ j))
    (val : Bits (Fin (n + n + n)) → Bits (Fin (m + 1)))
    (hval : ∀ q (j : Fin (m + 1)), orc k q (Fin.cast hk.symm j) = val q j)
    (inp' : Fin (gInLen (n + n + n) k) → Fin n ⊕ Wire (n + n + n) m)
    (hinp' : inp' = inp)
    (out : Fin (gOutLen m m k) → Fin n ⊕ Wire (n + n + n) m)
    (hout : out = fun j => Sum.inr (.o s (Fin.cast hk j))) :
    ∃ Φ : G n m ≃ G n m,
      Acts (circMat orc (Gate.query k inp' out ::
        (copies n m s).map (Gate.map (Sum.inr : _ → Fin n ⊕ Wire (n + n + n) m)))) Φ ∧
      (∀ h side j, Φ h (Sum.inr (.b s side j)) = h (Sum.inr (.b s side j)) +
        (h (Sum.inr (.o s j.castSucc)) + val (h ∘ inp) j.castSucc)) ∧
      (∀ h x, (∀ j, x ≠ Sum.inr (.o s j)) → (∀ side j, x ≠ Sum.inr (.b s side j)) →
        Φ h x = h x) := by
  set e : Wire (n + n + n) m → Fin n ⊕ Wire (n + n + n) m := Sum.inr with he
  have hmap : (copies n m s).map (Gate.map e) =
      (List.finRange m).map (fun j => cnotG (e (.o s j.castSucc)) (e (.b s false j))) ++
      (List.finRange m).map (fun j => cnotG (e (.o s j.castSucc)) (e (.b s true j))) := by
    simp only [copies, List.map_append, List.map_map]
    rfl
  have hmap' : (List.finRange m).map (fun j => (cnotG (e (.o s j.castSucc)) (e (.b s false j)) :
        Gate (Fin n ⊕ Wire (n + n + n) m) GOrc (gInLen (n + n + n)) (gOutLen m m))) ++
      (List.finRange m).map (fun j => cnotG (e (.o s j.castSucc)) (e (.b s true j))) =
      ((List.finRange m).map (fun j => (false, j)) ++
        (List.finRange m).map (fun j => (true, j))).map
        (fun p => cnotG (e (.o s p.2.castSucc)) (e (.b s p.1 p.2))) := by
    simp only [List.map_append, List.map_map]
    rfl
  have hnd : ((List.finRange m).map (fun j => (false, j)) ++
      (List.finRange m).map (fun j => (true, j))).Nodup := by
    refine List.Nodup.append ((List.nodup_finRange m).map (fun a b h => by cases h; rfl))
      ((List.nodup_finRange m).map (fun a b h => by cases h; rfl)) ?_
    intro p h1 h2
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨b, _, h⟩ := List.mem_map.1 h2
    cases h
  have hinj : Function.Injective (Sum.elim inp' out) := by
    subst hinp' hinp hout
    rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have := in_out_inj n m θ s (a₁ := Sum.inl a) (a₂ := Sum.inl c) (Sum.inr_injective h)
      cases this; rfl
    · have := in_out_inj n m θ s (a₁ := Sum.inl a) (a₂ := Sum.inr (Fin.cast hk c))
        (Sum.inr_injective h)
      cases this
    · have := in_out_inj n m θ s (a₁ := Sum.inr (Fin.cast hk a)) (a₂ := Sum.inl c)
        (Sum.inr_injective h)
      cases this
    · injection h with h
      injection h with _ h
      exact congrArg _ (Fin.cast_injective _ h)
  obtain ⟨σ1, a1, q1, q2⟩ := query_acts orc k inp' out hinj
  obtain ⟨Φ2, a2, c1, c2⟩ := cnots_acts (ι := Fin n ⊕ Wire (n + n + n) m) orc
    (fun p : Bool × Fin m => e (.o s p.2.castSucc)) (fun p => e (.b s p.1 p.2))
    (fun i j h => by simp [he] at h)
    (fun a b h => by
      simp only [he, Sum.inr.injEq, Wire.b.injEq, true_and] at h
      exact Prod.ext h.1 h.2) _ hnd
  refine ⟨σ1.trans Φ2, ?_, ?_, ?_⟩
  · rw [hmap, hmap']
    exact acts_cons orc _ _ _ _ a1 a2
  · intro h side j
    have hmem : (side, j) ∈ (List.finRange m).map (fun j => (false, j)) ++
        (List.finRange m).map (fun j => (true, j)) := by
      cases side <;> simp
    have := c1 (σ1 h) (side, j) hmem
    rw [Equiv.trans_apply]
    refine this.trans ?_
    have hb : σ1 h (e (.b s side j)) = h (e (.b s side j)) :=
      q2 h _ (fun i => by simp [hout, he])
    have ho : σ1 h (e (.o s j.castSucc)) =
        h (e (.o s j.castSucc)) + val (h ∘ inp) j.castSucc := by
      have hq := q1 h (Fin.cast hk.symm j.castSucc)
      have e1 : out (Fin.cast hk.symm j.castSucc) = e (.o s j.castSucc) := by
        rw [hout]
        simp [he]
      rw [e1, hval, hinp'] at hq
      exact hq
    show σ1 h (e (.b s side j)) + σ1 h (e (.o s j.castSucc)) = _
    rw [hb, ho]
  · intro h x ho hb
    rw [Equiv.trans_apply, c2 _ _ (fun p _ => (hb p.1 p.2).symm),
      q2 _ _ (fun i => by rw [hout]; exact (ho _).symm)]

end Adv

/-! #### The adversary wins whenever it does not abort -/

section Win

variable (n m : ℕ) (ω : GSample n n m m)

lemma stage_answer (θ : ZMod 2) (q : G n m) (b : Bits (Fin m))
    (hz : (fun j => q (Sum.inr (.z j))) - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1)
    (hw : (fun j => q (Sum.inr (.w j))) - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1))
    [Decidable (cosetMem ω.1 ω.2.1 ω.2.2.1 θ (q ∘ fun j => Sum.inr (inW n m θ j)))]
    (j : Fin m) :
    encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 θ (q ∘ fun j => Sum.inr (inW n m θ j))
      then some b else none) j.castSucc = b j := by
  have hc : cosetMem ω.1 ω.2.1 ω.2.2.1 θ (q ∘ fun j => Sum.inr (inW n m θ j)) := by
    unfold cosetMem
    split_ifs with h
    · have e : (q ∘ fun j => Sum.inr (inW n m θ j)) = fun j => q (Sum.inr (.z j)) := by
        funext i
        simp [inW, h]
      rw [e]
      exact hz
    · have e : (q ∘ fun j => Sum.inr (inW n m θ j)) = fun j => q (Sum.inr (.w j)) := by
        funext i
        simp [inW, h]
      rw [e]
      exact hw
  rw [if_pos hc]
  simp [encOpt]

lemma afterM0_supp (g : G n m) (hg : (adv n m true).afterM0 .indep ω g ≠ 0) :
    (fun j => g (Sum.inr (.z j))) - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1 ∧
    (fun j => g (Sum.inr (.w j))) - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1) ∧
    (∀ s j, g (Sum.inr (.o s j)) = 0) ∧ (∀ s side j, g (Sum.inr (.b s side j)) = 0) ∧
    anchorVec n n n ω.1 ω.2.1 ω.2.2.1
      (fun i => g (Sum.inl i), fun j => g (Sum.inr (.vin j))) ≠ 0 := by
  classical
  obtain ⟨Φ, hA, k1, k2, k3, k4, k5, k6, k7⟩ := acts0 n m (gOrc .indep ω)
  have hg' : (if g (Sum.inr .abort) = 0 then
      (circMat (gOrc .indep ω) ((circ0 n m).map (Gate.map Sum.inr)) *ᵥ
        (adv n m true).init ω) g else 0) ≠ 0 := hg
  split_ifs at hg' with hab
  swap
  · exact absurd rfl hg'
  obtain ⟨h, rfl⟩ := Φ.surjective g
  have hh : (adv n m true).init ω h ≠ 0 := by
    have := hA ((adv n m true).init ω) h
    rw [← this]
    exact hg'
  obtain ⟨hv, h0⟩ := init_supp n m true ω h hh
  have hz : ∀ j, h (Sum.inr (.z j)) = 0 := fun j => h0 _ (fun _ e => by cases e)
  have hw : ∀ j, h (Sum.inr (.w j)) = 0 := fun j => h0 _ (fun _ e => by cases e)
  have ho : ∀ s j, h (Sum.inr (.o s j)) = 0 := fun s j => h0 _ (fun _ e => by cases e)
  have hb : ∀ s side j, h (Sum.inr (.b s side j)) = 0 :=
    fun s side j => h0 _ (fun _ e => by cases e)
  have ha : h (Sum.inr .abort) = 0 := h0 _ (fun _ e => by cases e)
  refine ⟨?_, ?_, fun s j => by rw [k5, ho], fun s side j => by rw [k6, hb], ?_⟩
  · have e : (fun j => Φ h (Sum.inr (.z j))) = fun j => h (Sum.inr (.vin j)) := by
      funext j
      rw [k3, hz, zero_add]
    rw [e]
    exact supp_memT ω.1 ω.2.1 ω.2.2.1 _ _ hv
  · have e : (fun j => Φ h (Sum.inr (.w j))) = 0 := by
      funext j
      rw [k4, hw]
      rfl
    rw [e]
    have e' : (fun j => h (Sum.inr (.w j))) = (0 : Bits (Fin (n + n + n))) := funext hw
    rw [k7, ha, zero_add, e'] at hab
    by_contra hc
    have : gOrc .indep ω .memS (0 : Bits (Fin (n + n + n))) (0 : Fin 1) = 0 := by
      show (if (0 : Bits (Fin (n + n + n))) - anchorU n n n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)
        then (1 : ZMod 2) else 0) = 0
      rw [if_neg hc]
    rw [this, zero_add] at hab
    exact one_ne_zero hab
  · have e1 : (fun i => Φ h (Sum.inl i)) = fun i => h (Sum.inl i) := funext (k1 h)
    have e2 : (fun j => Φ h (Sum.inr (.vin j))) = fun j => h (Sum.inr (.vin j)) := funext (k2 h)
    rw [e1, e2]
    exact hv

lemma win_term :
    (∑ f : G n m,
      open Classical in
      if (∀ j, f (Sum.inr (.b false false j)) = ω.2.2.2.2.2.1 j ∧
            f (Sum.inr (.b false true j)) = ω.2.2.2.2.2.1 j) ∧
          (∀ j, f (Sum.inr (.b true false j)) = ω.2.2.2.2.2.2 j ∧
            f (Sum.inr (.b true true j)) = ω.2.2.2.2.2.2 j)
      then Complex.normSq ((adv n m true).finalSt .indep ω f) else 0) =
    normSq ((adv n m true).afterM0 .indep ω) := by
  classical
  obtain ⟨Φ1, a1, p1, q1⟩ := acts12 n m (gOrc .indep ω) false .stage0 rfl ω.2.2.2.1 _ rfl
    (fun q => encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 q
      then some ω.2.2.2.2.2.1 else none)) (fun _ _ => rfl)
    (fun j => Sum.inr (inW n m ω.2.2.2.1 j)) rfl
    (fun j : Fin (m + 1) => Sum.inr (.o false j)) rfl
  obtain ⟨Φ2, a2, p2, q2⟩ := acts12 n m (gOrc .indep ω) true .stage1 rfl ω.2.2.2.2.1 _ rfl
    (fun q => encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.2.1 q
      then some ω.2.2.2.2.2.2 else none)) (fun _ _ => rfl)
    (fun j => Sum.inr (inW n m ω.2.2.2.2.1 j)) rfl
    (fun j : Fin (m + 1) => Sum.inr (.o true j)) rfl
  have A1 : Acts ((adv n m true).gmat (gOrc .indep ω) (circ1 n m ω.2.2.2.1)) Φ1 := a1
  have A2 : Acts ((adv n m true).gmat (gOrc .indep ω) (circ2 n m ω.2.2.2.2.1)) Φ2 := a2
  have hfin : ∀ g, (adv n m true).finalSt .indep ω (Φ2 (Φ1 g)) =
      (adv n m true).afterM0 .indep ω g := by
    intro g
    have e : (adv n m true).finalSt .indep ω =
        (adv n m true).gmat (gOrc .indep ω) (circ2 n m ω.2.2.2.2.1) *ᵥ
          ((adv n m true).gmat (gOrc .indep ω) (circ1 n m ω.2.2.2.1) *ᵥ
            (adv n m true).afterM0 .indep ω) := by
      have hnil : (adv n m true).gmat (gOrc .indep ω) [] = 1 := rfl
      have hg1 : (adv n m true).g1R = [] := rfl
      have hg2 : (adv n m true).g1L = [] := rfl
      have hg3 : (adv n m true).g0R = [] := rfl
      have hg4 : (adv n m true).g0L = [] := rfl
      unfold MSAdv.finalSt MSAdv.beforeSplit
      rw [hg1, hg2, hg3, hg4, hnil]
      simp only [Matrix.one_mulVec]
      rfl
    rw [e]
    exact (A2 _ _).trans (A1 _ _)
  unfold normSq
  refine (Fintype.sum_equiv (Φ1.trans Φ2) _ _ (fun g => ?_)).symm
  rw [Equiv.trans_apply, hfin]
  by_cases hg : (adv n m true).afterM0 .indep ω g = 0
  · rw [hg, map_zero]
    split_ifs <;> rfl
  rw [if_pos]
  obtain ⟨hz, hw, ho, hb, _⟩ := afterM0_supp n m ω g hg
  have z1 : ∀ j, Φ1 g (Sum.inr (.z j)) = g (Sum.inr (.z j)) :=
    fun j => q1 g _ (by simp) (by simp)
  have w1 : ∀ j, Φ1 g (Sum.inr (.w j)) = g (Sum.inr (.w j)) :=
    fun j => q1 g _ (by simp) (by simp)
  have B1 : ∀ side j, Φ2 (Φ1 g) (Sum.inr (.b false side j)) = ω.2.2.2.2.2.1 j := by
    intro side j
    rw [q2 _ _ (by simp) (by simp), p1, hb, ho, zero_add, zero_add]
    exact stage_answer n m ω _ g _ hz hw j
  have B2 : ∀ side j, Φ2 (Φ1 g) (Sum.inr (.b true side j)) = ω.2.2.2.2.2.2 j := by
    intro side j
    have hb' : Φ1 g (Sum.inr (.b true side j)) = 0 := by
      rw [q1 g _ (by simp) (by simp), hb]
    have ho' : Φ1 g (Sum.inr (.o true j.castSucc)) = 0 := by
      rw [q1 g _ (by simp) (by simp), ho]
    rw [p2, hb', ho', zero_add, zero_add]
    refine stage_answer n m ω _ (Φ1 g) _ ?_ ?_ j
    · rw [funext z1]
      exact hz
    · rw [funext w1]
      exact hw
  exact ⟨fun j => ⟨B1 false j, B1 true j⟩, fun j => ⟨B2 false j, B2 true j⟩⟩

lemma win_eq : (adv n m true).winProb .indep = (adv n m true).notAbortProb .indep := by
  unfold MSAdv.winProb MSAdv.notAbortProb
  congr 1
  funext ω
  exact win_term n m ω

lemma notAbort_on_pos : 0 < (adv n m true).notAbortProb .indep := by
  classical
  unfold MSAdv.notAbortProb avg
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) ?_
  set ω0 : GSample n n m m := (1, 0, 0, 0, 0, 0, 0) with hω
  refine Finset.sum_pos' (fun ω _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    ⟨ω0, Finset.mem_univ _, ?_⟩
  obtain ⟨Φ, hA, k1, k2, k3, k4, k5, k6, k7⟩ := acts0 n m (gOrc .indep ω0)
  refine Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨Φ 0, Finset.mem_univ _, ?_⟩
  refine Complex.normSq_pos.2 ?_
  have hblk : ∀ {a b c : ℕ}, blk (d := n + n + n) (nh := a) (ne := b) (ns := c) 0 0 0 = 0 := by
    intro a b c
    funext i
    unfold blk
    split_ifs <;> rfl
  have hU : anchorU n n n ω0.1 ω0.2.1 = 0 := by
    show anchorU n n n ω0.1 0 = 0
    unfold anchorU
    rw [hblk, Matrix.mulVec_zero]
  have hV : anchorV n n n ω0.1 ω0.2.2.1 = 0 := by
    show anchorV n n n ω0.1 0 = 0
    unfold anchorV
    rw [hblk, Matrix.mulVec_zero]
  have hab : Φ 0 (Sum.inr .abort) = 0 := by
    rw [k7]
    have : gOrc .indep ω0 .memS (0 : Bits (Fin (n + n + n))) (0 : Fin 1) = 1 := by
      show (if (0 : Bits (Fin (n + n + n))) - anchorU n n n ω0.1 ω0.2.1 ∈ perp (anchorS n ω0.1)
        then (1 : ZMod 2) else 0) = 1
      rw [if_pos]
      rw [hU, sub_zero]
      exact Submodule.zero_mem _
    show (0 : ZMod 2) + gOrc .indep ω0 .memS (0 : Bits (Fin (n + n + n))) (0 : Fin 1) + 1 = 0
    rw [this, zero_add]
    rfl
  have e : (adv n m true).afterM0 .indep ω0 (Φ 0) = (adv n m true).init ω0 0 := by
    show (if Φ 0 (Sum.inr .abort) = 0 then
      (circMat (gOrc .indep ω0) ((circ0 n m).map (Gate.map Sum.inr)) *ᵥ
        (adv n m true).init ω0) (Φ 0) else 0) = _
    rw [if_pos hab]
    exact hA _ _
  rw [e]
  have e2 : (adv n m true).init ω0 0 =
      anchorVec n n n ω0.1 ω0.2.1 ω0.2.2.1 ((0 : Bits (Fin n)), (0 : Bits (Fin (n + n + n)))) := by
    unfold MSAdv.init
    have c : ∀ w : (adv n m true).W, (∀ j, (adv n m true).vin j ≠ w) →
        (0 : Bits (Fin n ⊕ (adv n m true).W)) (Sum.inr w) = 0 := fun _ _ => rfl
    split_ifs
    rw [mul_one]
    rfl
  rw [e2]
  unfold anchorVec
  simp only
  have hs : (0 : Bits (Fin (n + n + n))) -
      (ω0.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) (0 : Bits (Fin n)) (0 : Bits (Fin n)) (0 : Bits (Fin n))
      - anchorV n n n ω0.1 ω0.2.2.1 = 0 := by
    rw [hblk, Matrix.mulVec_zero, hV, sub_zero, sub_zero]
  rw [hs, if_pos (Submodule.zero_mem _), zero_dotProduct]
  refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ ?_)) ?_
  · exact_mod_cast (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2))
  · simp [sgn]

lemma notAbort_off : 1 ≤ (adv n m false).notAbortProb .indep := by
  unfold MSAdv.notAbortProb avg
  have h : ∀ ω : GSample n n m m, 1 ≤ normSq ((adv n m false).afterM0 .indep ω) := by
    intro ω
    have e : (adv n m false).afterM0 .indep ω = (adv n m false).init ω := by
      funext f
      have hg : (adv n m false).gmat (gOrc .indep ω) (adv n m false).g0M = 1 := rfl
      unfold MSAdv.afterM0
      rw [hg, Matrix.one_mulVec]
      split_ifs with c
      · rfl
      · by_contra hc
        obtain ⟨_, h0⟩ := init_supp n m false ω f (Ne.symm hc)
        exact c (h0 .abort (fun _ e => by cases e))
    rw [e]
    exact init_normSq n m false ω
  have hs : (Fintype.card (GSample n n m m) : ℝ) ≤
      ∑ ω : GSample n n m m, normSq ((adv n m false).afterM0 .indep ω) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun ω (_ : ω ∈ Finset.univ) => h ω)
    simpa using this
  have hc : (0 : ℝ) < Fintype.card (GSample n n m m) := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_mul_eq_div, one_le_div hc]
  exact hs

end Win

/-! ### The extractor cannot do better than `2^{-n}` -/

section Extract

variable (n m : ℕ) (E : BBExt n n m m n)

/-- The anchor bits and the vessel bits. -/
def key (f : Bits (E.XW (adv n m true))) :
    Bits (Fin n) × Bits (Fin (n + n + n)) :=
  (fun i => f (Sum.inl (Sum.inl i)), fun j => f (Sum.inl (Sum.inr (Wire.vin j))))

/-- Properties of the substituted gates of one black-box run. -/
lemma subst_gates (hE : E.Valid) (θ : ZMod 2)
    (g : Gate (E.XW (adv n m true)) Empty Empty.elim Empty.elim)
    (hg : g ∈ E.substCirc (adv n m true) θ) :
    g.WellFormed ∧ (∀ i : Fin n, ¬ g.Touches (Sum.inl (Sum.inl i))) ∧
      (∀ j, ¬ g.Touches (Sum.inl (Sum.inr (Wire.vin j)))) ∧
      (∀ c : Fin E.k, (∀ o, ∀ g' ∈ E.impl o, ¬ g'.Touches (Sum.inr (Sum.inr c))) →
        ¬ g.Touches (Sum.inr c)) := by
  unfold BBExt.substCirc at hg
  obtain ⟨g0, hg0, hg⟩ := List.mem_flatMap.1 hg
  have hg0' : g0 ∈ circ1 n m θ := hg0
  unfold circ1 at hg0'
  rcases List.mem_cons.1 hg0' with rfl | hc
  · simp only at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    have wf' := hE.impl_wf _ g' hg'
    have hio := in_out_inj n m θ false
    set F : Fin (n + n + n) ⊕ Fin (m + 1) ⊕ Fin E.k → E.XW (adv n m true) :=
      Sum.elim (fun j => Sum.inl (Sum.inr (inW n m θ j)))
        (Sum.elim (fun j : Fin (m + 1) => Sum.inl (Sum.inr (Wire.o false j))) Sum.inr) with hF
    show (Gate.map F g').WellFormed ∧ (∀ i : Fin n, ¬ (Gate.map F g').Touches (Sum.inl (Sum.inl i)))
      ∧ (∀ j, ¬ (Gate.map F g').Touches (Sum.inl (Sum.inr (Wire.vin j))))
      ∧ (∀ c : Fin E.k, (∀ o, ∀ g' ∈ E.impl o, ¬ g'.Touches (Sum.inr (Sum.inr c))) →
        ¬ (Gate.map F g').Touches (Sum.inr c))
    have Finj : Function.Injective F := by
      rintro (a | a | a) (b | b | b) h <;>
        simp only [hF, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · have := hio (a₁ := Sum.inl a) (a₂ := Sum.inl b) (Sum.inr_injective h)
        cases this; rfl
      · have := hio (a₁ := Sum.inl a) (a₂ := Sum.inr b) (Sum.inr_injective h)
        cases this
      · have := hio (a₁ := Sum.inr a) (a₂ := Sum.inl b) (Sum.inr_injective h)
        cases this
      · cases h; rfl
      · rw [h]
    have touch : ∀ y, (Gate.map F g').Touches y → ∃ x, g'.Touches x ∧ F x = y := by
      intro y hy
      cases g' with
      | one c U => exact ⟨c, rfl, Eq.symm hy⟩
      | two c₁ c₂ U =>
        rcases hy with h | h
        · exact ⟨c₁, Or.inl rfl, h.symm⟩
        · exact ⟨c₂, Or.inr rfl, h.symm⟩
      | query k inp out => exact k.elim
    have Fa : ∀ (x) (i : Fin n), F x ≠ Sum.inl (Sum.inl i) := by
      rintro (a | a | a) i h
      · simp only [hF, Sum.elim_inl, Sum.inl.injEq] at h
        cases h
      · simp only [hF, Sum.elim_inr, Sum.elim_inl, Sum.inl.injEq] at h
        cases h
      · simp only [hF, Sum.elim_inr] at h
        cases h
    have Fv : ∀ x j, F x ≠ Sum.inl (Sum.inr (Wire.vin j)) := by
      rintro (a | a | a) j h
      · simp only [hF, Sum.elim_inl, Sum.inl.injEq] at h
        have h' := Sum.inr_injective (Sum.inl_injective h)
        unfold inW at h'
        split_ifs at h'
      · simp only [hF, Sum.elim_inr, Sum.elim_inl, Sum.inl.injEq] at h
        have h' := Sum.inr_injective (Sum.inl_injective h)
        cases h'
      · simp only [hF, Sum.elim_inr] at h
        cases h
    refine ⟨?_, fun i h => ?_, fun j h => ?_, fun c hc h => ?_⟩
    · cases g' with
      | one c U => trivial
      | two c₁ c₂ U => exact fun h => wf' (Finj h)
      | query k inp out => exact k.elim
    · obtain ⟨x, _, e⟩ := touch _ h
      exact Fa x i e
    · obtain ⟨x, _, e⟩ := touch _ h
      exact Fv x j e
    · obtain ⟨x, hx, e⟩ := touch _ h
      have : x = Sum.inr (Sum.inr c) := by
        rcases x with a | a | a <;> simp only [hF, Sum.elim_inl, Sum.elim_inr] at e
        · cases e
        · cases e
        · cases e; rfl
      subst this
      exact hc _ g' hg' hx
  · obtain ⟨j, side, rfl⟩ := mem_copies n m false g0 hc
    simp only [cnotG] at hg
    rw [List.mem_singleton] at hg
    subst hg
    have key' : ∀ y : E.XW (adv n m true),
        (∀ w : Wire (n + n + n) m, y = Sum.inl (Sum.inr w) →
          w ≠ Wire.o false j.castSucc ∧ w ≠ Wire.b false side j) →
        y = Sum.inl (Sum.inr (Wire.o false j.castSucc)) ∨
          y = Sum.inl (Sum.inr (Wire.b false side j)) → False := by
      intro y hy h
      rcases h with h | h
      · exact (hy _ h).1 rfl
      · exact (hy _ h).2 rfl
    refine ⟨?_, fun i h => ?_, fun j' h => ?_, fun c _ h => ?_⟩
    · intro h
      have h' := Sum.inr_injective (Sum.inl_injective h)
      cases h'
    · exact key' _ (fun w h => by cases h) h
    · refine key' _ (fun w h => ?_) h
      have h' := Sum.inr_injective (Sum.inl_injective h)
      subst h'
      exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
    · exact key' _ (fun w h => by cases h) h

/-- Every program step is unitary and preserves the anchor and vessel bits. -/
lemma step_ok (hE : E.Valid) (s : ExtStep E.k) (hs : s ∈ E.prog) :
    E.stepMat (adv n m true) s ∈ Matrix.unitaryGroup (Bits (E.XW (adv n m true))) ℂ ∧
      Keeps (key n m E) (E.stepMat (adv n m true) s) := by
  classical
  have gate_keeps : ∀ (g : Gate (E.XW (adv n m true)) Empty Empty.elim Empty.elim),
      (∀ i : Fin n, ¬ g.Touches (Sum.inl (Sum.inl i))) →
      (∀ j, ¬ g.Touches (Sum.inl (Sum.inr (Wire.vin j)))) →
      Keeps (key n m E) (g.mat (fun e => e.elim)) := by
    intro g h1 h2 f f' h
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · exact gate_mat_local _ g f f' h _ (h1 i)
    · exact gate_mat_local _ g f f' h _ (h2 j)
  cases s with
  | gate g =>
    have wf := hE.prog_wf g hs
    have t : ∀ y : E.XW (adv n m true), (g.map Sum.inr).Touches y → ∃ x, Sum.inr x = y := by
      intro y hy
      cases g with
      | one c U => exact ⟨c, Eq.symm hy⟩
      | two c₁ c₂ U =>
        rcases hy with h | h
        · exact ⟨c₁, h.symm⟩
        · exact ⟨c₂, h.symm⟩
      | query k inp out => exact k.elim
    have wf' : (g.map (Sum.inr : Fin E.k → E.XW (adv n m true))).WellFormed := by
      cases g with
      | one c U => trivial
      | two c₁ c₂ U => exact fun h => wf (Sum.inr_injective h)
      | query k inp out => exact k.elim
    refine ⟨gate_mat_unitary _ _ wf', gate_keeps _ (fun i h => ?_) (fun j h => ?_)⟩
    · obtain ⟨x, e⟩ := t _ h
      cases e
    · obtain ⟨x, e⟩ := t _ h
      cases e
  | call θ inv ctrl =>
    set V := circMat (fun e => e.elim) (E.substCirc (adv n m true) θ) with hV
    set M := (if inv = true then Vᴴ else V) with hM
    have closed : ∀ P : Matrix (Bits (E.XW (adv n m true))) (Bits (E.XW (adv n m true))) ℂ → Prop,
        P 1 → (∀ a b, P a → P b → P (a * b)) → (∀ a, P a → P aᴴ) →
        (∀ g ∈ E.substCirc (adv n m true) θ, P (g.mat (fun e => e.elim))) → P M := by
      intro P h1 hmul hstar hg
      have hVP : P V := foldl_closed P _ hmul _ hg 1 h1
      rw [hM]
      split_ifs
      · exact hstar _ hVP
      · exact hVP
    have Mu : M ∈ Matrix.unitaryGroup (Bits (E.XW (adv n m true))) ℂ := by
      refine closed (fun X => X ∈ Matrix.unitaryGroup (Bits (E.XW (adv n m true))) ℂ)
        (one_mem _) (fun a b => mul_mem) (fun a ha => ?_) (fun g hg => ?_)
      · exact Unitary.star_mem ha
      · exact gate_mat_unitary _ _ (subst_gates n m E hE θ g hg).1
    have Mk : Keeps (key n m E) M := by
      refine closed (Keeps (key n m E)) (keeps_one _) (fun a b => keeps_mul _)
        (fun a => keeps_conjTranspose _) (fun g hg => ?_)
      obtain ⟨_, h1, h2, _⟩ := subst_gates n m E hE θ g hg
      exact gate_keeps g h1 h2
    cases ctrl with
    | none => exact ⟨Mu, Mk⟩
    | some c =>
      have cfree := hE.ctrl_free θ inv c hs
      have Mc : Keeps (fun f : Bits (E.XW (adv n m true)) => f (Sum.inr c)) M := by
        refine closed (Keeps (fun f : Bits (E.XW (adv n m true)) => f (Sum.inr c)))
          (keeps_one _) (fun a b => keeps_mul _) (fun a => keeps_conjTranspose _) (fun g hg => ?_)
        obtain ⟨_, _, _, h3⟩ := subst_gates n m E hE θ g hg
        intro f f' h
        exact gate_mat_local _ g f f' h _ (h3 c cfree)
      set P : ZMod 2 → Matrix (Bits (E.XW (adv n m true))) (Bits (E.XW (adv n m true))) ℂ :=
        fun b => Matrix.diagonal fun f => if f (Sum.inr c) = b then 1 else 0 with hP
      show P 0 + P 1 * M * P 1 ∈ _ ∧ Keeps (key n m E) (P 0 + P 1 * M * P 1)
      constructor
      swap
      · exact keeps_add _ (keeps_diagonal _ _)
          (keeps_mul _ (keeps_mul _ (keeps_diagonal _ _) Mk) (keeps_diagonal _ _))
      have comm : ∀ b, P b * M = M * P b := by
        intro b
        ext f f'
        simp only [hP]
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases h : M f f' = 0
        · simp [h]
        · have e : f (Sum.inr c) = f' (Sum.inr c) := Mc f f' h
          rw [e, mul_comm]
      have PP : ∀ a b, P a * P b = if a = b then P a else 0 := by
        intro a b
        simp only [hP]
        rw [Matrix.diagonal_mul_diagonal]
        split_ifs with h
        · subst h
          congr 1
          funext f
          split_ifs <;> simp
        · rw [← Matrix.diagonal_zero]
          congr 1
          funext f
          by_cases h1 : f (Sum.inr c) = a
          · rw [if_pos h1, if_neg (fun e => h (h1.symm.trans e)), mul_zero]
          · rw [if_neg h1, zero_mul]
      have Psum : P 0 + P 1 = 1 := by
        simp only [hP]
        rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
        congr 1
        funext f
        have : ∀ x : ZMod 2, ((if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) : ℂ) = 1 := by
          intro x
          have h2 : x = 0 ∨ x = 1 := by revert x; decide
          rcases h2 with rfl | rfl <;> simp
        exact this _
      have Pstar : ∀ b, star (P b) = P b := by
        intro b
        simp only [hP]
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        congr 1
        funext f
        simp only [Pi.star_apply]
        split_ifs <;> simp
      have N : P 0 + P 1 * M * P 1 = P 0 + M * P 1 := by
        rw [comm 1, mul_assoc, PP, if_pos rfl]
      have Ms : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.1 Mu
      rw [N, Matrix.mem_unitaryGroup_iff', star_add, star_mul, Pstar, Pstar, add_mul, mul_add,
        mul_add]
      have t1 : P 0 * P 0 = P 0 := by rw [PP, if_pos rfl]
      have t2 : P 0 * (M * P 1) = 0 := by
        rw [← mul_assoc, comm 0, mul_assoc, PP, if_neg (by decide), mul_zero]
      have t3 : P 1 * star M * P 0 = 0 := by
        have := congrArg star t2
        rw [star_mul, star_mul, Pstar, Pstar, star_zero] at this
        exact this
      have t4 : P 1 * star M * (M * P 1) = P 1 := by
        rw [mul_assoc, ← mul_assoc (star M), Ms, one_mul, PP, if_pos rfl]
      rw [t1, t2, t3, t4, add_zero, zero_add, Psum]

lemma prog_ok (hE : E.Valid) :
    E.progMat (adv n m true) ∈ Matrix.unitaryGroup (Bits (E.XW (adv n m true))) ℂ ∧
      Keeps (key n m E) (E.progMat (adv n m true)) := by
  unfold BBExt.progMat
  exact foldl_closed
    (fun X => X ∈ Matrix.unitaryGroup (Bits (E.XW (adv n m true))) ℂ ∧ Keeps (key n m E) X)
    (E.stepMat (adv n m true))
    (fun a b ha hb => ⟨mul_mem ha.1 hb.1, keeps_mul _ ha.2 hb.2⟩) E.prog
    (fun s hs => step_ok n m E hE s hs) 1 ⟨one_mem _, keeps_one _⟩

lemma normSq_dot {β : Type*} [Fintype β] (ψ : β → ℂ) : (normSq ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  unfold normSq dotProduct
  push_cast
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma normSq_unitary {β : Type*} [Fintype β] [DecidableEq β] (M : Matrix β β ℂ)
    (hM : M ∈ Matrix.unitaryGroup β ℂ) (ψ : β → ℂ) : normSq (M *ᵥ ψ) = normSq ψ := by
  have h : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.1 hM
  apply Complex.ofReal_injective
  rw [normSq_dot, normSq_dot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    h, Matrix.vecMul_one]

/-- The ancillas in their initial state. -/
lemma normSq_anc (ω : GSample n n m m) (hE : E.Valid) (ψ : Bits (Fin n ⊕ Wire (n + n + n) m) → ℂ) :
    open Classical in
    normSq (fun f : Bits ((Fin n ⊕ Wire (n + n + n) m) ⊕ Fin E.k) =>
      ψ (fun w => f (Sum.inl w)) *
        (if (∀ j, f (Sum.inr (E.skW j)) = BBExt.skVal ω j) ∧
            (∀ a, (∀ j, E.skW j ≠ a) → f (Sum.inr a) = 0)
          then 1 else 0)) = normSq ψ := by
  classical
  set anc : Fin E.k → ZMod 2 := Function.extend E.skW (BBExt.skVal ω) 0 with hanc
  have hiff : ∀ a : Fin E.k → ZMod 2,
      ((∀ j, a (E.skW j) = BBExt.skVal ω j) ∧ (∀ x, (∀ j, E.skW j ≠ x) → a x = 0)) ↔ a = anc := by
    intro a
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      by_cases h : ∃ j, E.skW j = x
      · obtain ⟨j, rfl⟩ := h
        rw [hanc, hE.skW_inj.extend_apply, h1]
      · rw [hanc, Function.extend_apply' _ _ _ h, h2 x (fun j e => h ⟨j, e⟩)]
        rfl
    · rintro rfl
      refine ⟨fun j => by rw [hanc, hE.skW_inj.extend_apply], fun x hx => ?_⟩
      rw [hanc, Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hx j e)]
      rfl
  unfold normSq
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n ⊕ Wire (n + n + n) m) (Fin E.k) (ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  have hterm : ∀ a : Fin E.k → ZMod 2,
      Complex.normSq (ψ g *
        (if (∀ j, a (E.skW j) = BBExt.skVal ω j) ∧ (∀ x, (∀ j, E.skW j ≠ x) → a x = 0)
          then 1 else 0)) = if a = anc then Complex.normSq (ψ g) else 0 := by
    intro a
    by_cases h : a = anc
    · rw [if_pos ((hiff a).2 h), if_pos h, mul_one]
    · rw [if_neg (fun c => h ((hiff a).1 c)), if_neg h, mul_zero, map_zero]
  refine (Finset.sum_congr rfl (fun a _ => ?_)).trans
    ((Finset.sum_ite_eq' Finset.univ anc (fun _ => Complex.normSq (ψ g))).trans
      (if_pos (Finset.mem_univ _)))
  exact hterm a

lemma output_normSq (hE : E.Valid) (ω : GSample n n m m) :
    normSq (E.output (adv n m true) .indep ω) = normSq ((adv n m true).afterM0 .indep ω) := by
  unfold BBExt.output
  rw [normSq_unitary _ (prog_ok n m E hE).1]
  exact normSq_anc n m E ω hE _

lemma output_supp (hE : E.Valid) (ω : GSample n n m m) (f : Bits (E.XW (adv n m true)))
    (hf : E.output (adv n m true) .indep ω f ≠ 0) :
    anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (key n m E f) ≠ 0 := by
  unfold BBExt.output Matrix.mulVec dotProduct at hf
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have h1 := (prog_ok n m E hE).2 f g (left_ne_zero_of_mul hg)
  have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hg)
  obtain ⟨_, _, _, _, h3⟩ := afterM0_supp n m ω _ h2
  rw [h1]
  exact h3

lemma epr_bound (hE : E.Valid) (ω : GSample n n m m) :
    (inner' (E.output (adv n m true) .indep ω)
        (onWires (Fin.append (fun i : Fin n => (Sum.inl (Sum.inl i) : E.XW (adv n m true)))
            (fun i : Fin n => (Sum.inr (E.out i) : E.XW (adv n m true))))
          (proj (BBExt.eprBits n)) *ᵥ E.output (adv n m true) .indep ω)).re ≤
      ((2 : ℝ) ^ n)⁻¹ * normSq ((adv n m true).afterM0 .indep ω) := by
  classical
  rw [← output_normSq n m E hE ω]
  set ψ := E.output (adv n m true) .indep ω with hψ
  set W := Fin.append (fun i : Fin n => (Sum.inl (Sum.inl i) : E.XW (adv n m true)))
    (fun i : Fin n => (Sum.inr (E.out i) : E.XW (adv n m true))) with hW
  set M := onWires W (proj (BBExt.eprBits n)) with hM
  have hoff : ∀ f g, f ≠ g → star (ψ f) * (M f g * ψ g) = 0 := by
    intro f g hne
    by_contra hc
    have hf : ψ f ≠ 0 := fun e => hc (by rw [e, star_zero, zero_mul])
    have hg : ψ g ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hc)
    have hMfg : M f g ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hc)
    rw [hM] at hMfg
    unfold onWires at hMfg
    split_ifs at hMfg with hag
    swap
    · exact hMfg rfl
    unfold proj at hMfg
    have e1 := left_ne_zero_of_mul hMfg
    have e2 : BBExt.eprBits n (g ∘ W) ≠ 0 := fun e => right_ne_zero_of_mul hMfg (by
      rw [e, star_zero])
    have hep : ∀ x : Bits (E.XW (adv n m true)), BBExt.eprBits n (x ∘ W) ≠ 0 →
        ∀ i, x (Sum.inl (Sum.inl i)) = x (Sum.inr (E.out i)) := by
      intro x hx i
      unfold BBExt.eprBits at hx
      split_ifs at hx with c
      · have := c i
        simpa only [Function.comp_apply, hW, Fin.append_left, Fin.append_right] using this
      · exact absurd rfl hx
    have hvin : ∀ j, f (Sum.inl (Sum.inr (Wire.vin j))) = g (Sum.inl (Sum.inr (Wire.vin j))) := by
      intro j
      refine hag _ (fun t => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) t
      · rw [hW, Fin.append_left]
        intro h
        cases h
      · rw [hW, Fin.append_right]
        intro h
        cases h
    have kf := output_supp n m E hE ω f hf
    have kg := output_supp n m E hE ω g hg
    have hanc : ∀ i, f (Sum.inl (Sum.inl i)) = g (Sum.inl (Sum.inl i)) := by
      intro i
      have a := supp_anchor ω.1 ω.2.1 ω.2.2.1 _ _ kf i
      have b := supp_anchor ω.1 ω.2.1 ω.2.2.1 _ _ kg i
      have e : (fun j => f (Sum.inl (Sum.inr (Wire.vin j)))) =
          fun j => g (Sum.inl (Sum.inr (Wire.vin j))) := funext hvin
      change f (Sum.inl (Sum.inl i)) = (_ *ᵥ ((fun j => f (Sum.inl (Sum.inr (Wire.vin j)))) - _)) _ at a
      change g (Sum.inl (Sum.inl i)) = (_ *ᵥ ((fun j => g (Sum.inl (Sum.inr (Wire.vin j)))) - _)) _ at b
      rw [e] at a
      exact a.trans b.symm
    apply hne
    funext x
    by_cases hx : ∀ t, W t ≠ x
    · exact hag x hx
    · push Not at hx
      obtain ⟨t, rfl⟩ := hx
      refine Fin.addCases (fun i => ?_) (fun i => ?_) t
      · rw [hW, Fin.append_left]
        exact hanc i
      · rw [hW, Fin.append_right, ← hep f e1 i, ← hep g e2 i]
        exact hanc i
  have hdiag : ∀ f, (star (ψ f) * (M f f * ψ f)).re ≤ ((2 : ℝ) ^ n)⁻¹ * Complex.normSq (ψ f) := by
    intro f
    have hMff : M f f = (Complex.normSq (BBExt.eprBits n (f ∘ W)) : ℂ) := by
      rw [hM]
      unfold onWires proj
      rw [if_pos (fun _ _ => rfl), ← Complex.mul_conj]
      rfl
    have e : star (ψ f) * (M f f * ψ f) =
        ((Complex.normSq (BBExt.eprBits n (f ∘ W)) * Complex.normSq (ψ f) : ℝ) : ℂ) := by
      rw [hMff]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self (z := ψ f)]
      show (starRingEnd ℂ) (ψ f) * _ = _
      ring
    rw [e, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    unfold BBExt.eprBits
    split_ifs
    · rw [map_inv₀, map_pow, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    · rw [map_zero]
      positivity
  have hsum : inner' ψ (M *ᵥ ψ) = ∑ f, star (ψ f) * (M f f * ψ f) := by
    unfold inner' Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.mul_sum, Finset.sum_eq_single f]
    · exact fun g _ h => hoff f g h.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsum, Complex.re_sum]
  unfold normSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _ => hdiag f)

lemma epr_le (hE : E.Valid) :
    E.eprSucc (adv n m true) .indep ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hpos := notAbort_on_pos n m
  unfold BBExt.eprSucc
  rw [div_le_iff₀ hpos]
  unfold MSAdv.notAbortProb avg
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun ω _ => epr_bound n m E hE ω)

end Extract

/-! ### The disproof -/

lemma polyBounded_id : PPADSIS.SubexpSIS.PolyBounded (fun l => l) :=
  ⟨1, fun l => by show l ≤ (l + 2) ^ 1; rw [pow_one]; omega⟩

lemma polyBounded_le (p : ℕ → ℕ) (K : ℕ) (h : ∀ l, p l ≤ K) :
    PPADSIS.SubexpSIS.PolyBounded p := by
  refine ⟨K, fun l => (h l).trans ?_⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) K)

end QubitTracking.Dev.C

namespace QubitTracking

open QubitTracking.Dev.C

theorem chk_theorem_7_9_disproof :
    ¬ (∀ (n m : ℕ → ℕ) (_hn : PPADSIS.SubexpSIS.PolyBounded n)
    (_hm : PPADSIS.SubexpSIS.PolyBounded m) (_hnl : ∀ l, l ≤ n l ∧ l ≤ m l),
    ∃ E : (l : ℕ) → BBExt (n l) (n l) (m l) (m l) (n l), BBEfficient E ∧
      ∃ C : ℝ, 0 < C ∧ ∃ l₀ : ℕ,
        ∀ A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l), MSEfficient A .indep →
          (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
            ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .indep) →
          ∀ l ≥ l₀, 1 - C * ((A l).lossGivenNotAbort .indep) ^ (1 / 4 : ℝ) ≤
            (E l).eprSucc (A l) .indep) := by
  intro H
  obtain ⟨E, ⟨pE, _, hE⟩, C, _, l₀, h⟩ :=
    H (fun l => l) (fun l => l) polyBounded_id polyBounded_id (fun l => ⟨le_rfl, le_rfl⟩)
  set L := max l₀ 1 with hL
  set A : (l : ℕ) → MSAdv l l l l := fun l => adv l l (decide (l = L)) with hA
  have hAL : A L = adv L L true := by
    simp only [hA, decide_true]
  have hpos := notAbort_on_pos L L
  have heff : MSEfficient (ne := fun l => l) (n := fun l => l) (m0 := fun l => l)
      (m1 := fun l => l) A .indep := by
    refine ⟨fun l => if l = L then (A L).size else 0,
      polyBounded_le _ (A L).size (fun l => by split_ifs <;> omega), fun l => ?_⟩
    refine ⟨adv_valid l l _, ?_⟩
    try dsimp only
    split_ifs with c
    · rw [c]
    · have : A l = adv l l false := by
        simp only [hA, c, decide_false]
      rw [this]
      exact le_of_eq rfl
  have hinv : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .indep := by
    set K := ⌈((adv L L true).notAbortProb .indep)⁻¹⌉₊ with hK
    refine ⟨fun l => if l = L then K else 1,
      polyBounded_le _ (K + 1) (fun l => by split_ifs <;> omega), fun l => ?_⟩
    try dsimp only
    split_ifs with c
    · rw [c, hAL]
      have h1 : ((adv L L true).notAbortProb .indep)⁻¹ ≤ (K : ℝ) := Nat.le_ceil _
      calc (1 : ℝ) = ((adv L L true).notAbortProb .indep)⁻¹ *
            (adv L L true).notAbortProb .indep := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos.le
    · have : A l = adv l l false := by
        simp only [hA, c, decide_false]
      rw [this, Nat.cast_one, one_mul]
      exact notAbort_off l l
  have key := h A heff hinv L (le_max_left _ _)
  rw [hAL] at key
  have hloss : (adv L L true).lossGivenNotAbort .indep = 0 := by
    unfold MSAdv.lossGivenNotAbort
    rw [win_eq, div_self hpos.ne', sub_self]
  rw [hloss, Real.zero_rpow (by norm_num), mul_zero, sub_zero] at key
  have hle := epr_le L L (E L) (hE L).1
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have h3 : ((2 : ℝ) ^ L)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
  have : (1 : ℝ) ≤ 2⁻¹ := key.trans (hle.trans h3)
  norm_num at this

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_theorem_7_9_disproof :=
  @QubitTracking.chk_theorem_7_9_disproof
