-- Prove2me | solution 1 for QubitTracking.claim_6_19
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:34:00.560508+00:00
-- url     : https://prove2.me/submissions/263f08de-33c5-43ae-be5a-b49ccc9605f7

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Theorems.hex_10.hex_47.Thm_QubitTracking_anchor_direct_product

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

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

lemma Iso.nv {M : Matrix β β ℂ} (h : Iso M) (ψ : β → ℂ) :
    Q713BCore.nv (M *ᵥ ψ) = Q713BCore.nv ψ := by
  rw [nv_eq_sqrt, nv_eq_sqrt, h ψ]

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

lemma run_concat (M : γ → Matrix β β ℂ) (L : List γ) (g : γ) (ψ : β → ℂ) :
    run M (L ++ [g]) ψ = M g *ᵥ run M L ψ := by
  rw [run_append]; rfl

lemma foldl_mul_mulVec [DecidableEq β] (M : γ → Matrix β β ℂ) (L : List γ)
    (A : Matrix β β ℂ) (ψ : β → ℂ) :
    (L.foldl (fun acc g => M g * acc) A) *ᵥ ψ = run M L (A *ᵥ ψ) := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, ih, run_cons, mulVec_mulVec]

/-- The hybrid argument. -/
lemma hybrid (A B : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (A g)) (ψ : β → ℂ)
    (e : Fin L.length → ℝ)
    (he : ∀ i : Fin L.length, nv (A L[i] *ᵥ run B (L.take i) ψ - B L[i] *ᵥ run B (L.take i) ψ) ≤ e i) :
    nv (run A L ψ - run B L ψ) ≤ ∑ i, e i := by
  induction L using List.reverseRecOn with
  | nil => simp [run_nil, nv_zero]
  | append_singleton L g ih =>
    have hlen : (L ++ [g]).length = L.length + 1 := by simp
    rw [← Fin.sum_congr' e hlen.symm, Fin.sum_univ_castSucc]
    have hA : Iso (A g) := h g (by simp)
    have key : run A (L ++ [g]) ψ - run B (L ++ [g]) ψ =
        A g *ᵥ (run A L ψ - run B L ψ) + (A g *ᵥ run B L ψ - B g *ᵥ run B L ψ) := by
      rw [run_concat, run_concat, mulVec_sub]; abel
    rw [key]
    refine le_trans (nv_add_le _ _) (add_le_add ?_ ?_)
    · rw [hA.nv]
      refine ih (fun x hx => h x (List.mem_append_left _ hx)) _ (fun i => ?_)
      have := he (Fin.cast hlen.symm (Fin.castSucc i))
      simpa [List.getElem_append_left, List.take_append_of_le_length (le_of_lt i.2)] using this
    · have := he (Fin.cast hlen.symm (Fin.last _))
      simpa using this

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

/-- A matrix acting away from the wires moved by the translation `v` commutes with it. -/
lemma Loc.shift {T : ι → Prop} {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : Loc T M)
    (v : Bits ι) (hv : ∀ i, T i → v i = 0) (ψ : Bits ι → ℂ) :
    M *ᵥ (fun f => ψ (f + v)) = fun f => (M *ᵥ ψ) (f + v) := by
  funext f
  simp only [mulVec, dotProduct]
  have hvv : ∀ g : Bits ι, g + v + v = g := by
    intro g; funext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let e : Bits ι ≃ Bits ι := ⟨fun g => g + v, fun g => g + v, hvv, hvv⟩
  refine Fintype.sum_equiv e _ _ (fun g => ?_)
  show M f g * ψ (g + v) = M (f + v) (g + v) * ψ (g + v)
  congr 1
  by_cases h : ∀ i, ¬ T i → f i = g i
  · refine hM.inv _ _ _ _ h (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · simp [h i hi]
    · simp [hv i hi]
    · simp [hv i hi]
  · have h1 : M f g = 0 := by
      by_contra h0; exact h (hM.supp f g h0)
    have h2 : M (f + v) (g + v) = 0 := by
      by_contra h0
      refine h (fun i hi => ?_)
      have := hM.supp _ _ h0 i hi
      simpa using this
    rw [h1, h2]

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

/-- Two oracles that agree outside `Z`: the query unitaries differ only on `inp ∈ Z`. -/
lemma query_diff {a c : ℕ} (h₁ h₂ : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (Z : Bits (Fin a) → Prop)
    [DecidablePred Z] (hZ : ∀ q, ¬ Z q → h₁ q = h₂ q) (φ : Bits ι → ℂ) :
    nv (queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ) ≤
      2 * nv (res (fun f => Z (f ∘ inp)) φ) := by
  set D := res (fun f => Z (f ∘ inp)) φ with hD
  have hrest : queryMat h₁ inp out *ᵥ (φ - D) = queryMat h₂ inp out *ᵥ (φ - D) := by
    rw [queryMat_mulVec _ _ _ hw, queryMat_mulVec _ _ _ hw]
    funext f
    by_cases hz : Z (f ∘ inp)
    · have : ∀ h : Bits (Fin a) → Bits (Fin c), (φ - D) (tau h inp out f) = 0 := by
        intro h
        simp only [Pi.sub_apply, hD, res, tau_inp h inp out hw, if_pos hz, sub_self]
      rw [this, this]
    · have : tau h₁ inp out f = tau h₂ inp out f := by
        unfold tau
        rw [hZ _ hz]
      rw [this]
  have key : queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ =
      queryMat h₁ inp out *ᵥ D + (-1 : ℂ) • (queryMat h₂ inp out *ᵥ D) := by
    rw [mulVec_sub, mulVec_sub] at hrest
    rw [neg_one_smul]
    linear_combination (norm := module) hrest
  rw [key]
  refine le_trans (nv_add_le _ _) ?_
  have hs : ∀ v : Bits ι → ℂ, nv ((-1 : ℂ) • v) = nv v := by
    intro v
    simp [nv, WithLp.toLp_neg]
  rw [hs, (queryMat_iso h₁ inp out hw).nv, (queryMat_iso h₂ inp out hw).nv]
  linarith

end Gates

end QubitTracking.Dev.Q713BCore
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

end act

/-! ### the matrices -/

/-! ### Hadamard -/

section hlayer

variable {β : Type} [Fintype β] [DecidableEq β] {κ : Type} {inLen outLen : κ → ℕ}

end hlayer

end QubitTracking.Dev.Q713D
end

section
/-! Lemma 6.20 from Lemma 6.16: the adversary with the stage values reprogrammed to two of the
`2^{m₀}` values. This file: the circuits and their action. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Generic gate actions -/

section Generic

variable {β κ : Type} [Fintype β] [DecidableEq β] {inL outL : κ → ℕ}

/-- A controlled (or plain) NOT: `(control, target)`. -/
def opG (o : Option β × β) : Gate β κ inL outL :=
  match o.1 with
  | none => notG o.2
  | some c => cnotG c o.2

def opV (o : Option β × β) (f : Bits β) : ZMod 2 :=
  match o.1 with
  | none => 1
  | some c => f c

lemma acts_apply {α : Type*} [Fintype α] {M : Matrix α α ℂ} {Φ : α ≃ α} (h : Acts M Φ) (F : α → α)
    (hF : ∀ g, Φ g = F g) (hinv : ∀ g, F (F g) = g) (ψ : α → ℂ) : M *ᵥ ψ = fun g => ψ (F g) := by
  funext g
  have := h ψ (F g)
  rw [hF, hinv] at this
  exact this

lemma not_apply (orc : OracleAssign κ inL outL) (c : β) (ψ : Bits β → ℂ) :
    (notG c : Gate β κ inL outL).mat orc *ᵥ ψ =
      fun f => ψ (fun w => f w + if w = c then 1 else 0) := by
  obtain ⟨σ, h, hσ⟩ := not_mat (inLen := inL) (outLen := outL) orc c
  refine acts_apply h (fun f w => f w + if w = c then 1 else 0) (fun g => ?_) (fun g => ?_) ψ
  · rw [hσ]
    funext w
    by_cases hw : w = c
    · subst hw
      rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne hw, if_neg hw, add_zero]
  · funext w
    dsimp only
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def opValid (o : Option β × β) : Prop := ∀ c, o.1 = some c → c ≠ o.2

lemma op_apply (orc : OracleAssign κ inL outL) (o : Option β × β) (ho : opValid o)
    (ψ : Bits β → ℂ) :
    (opG o : Gate β κ inL outL).mat orc *ᵥ ψ =
      fun f => ψ (fun w => f w + if o.2 = w then opV o f else 0) := by
  obtain ⟨c, t⟩ := o
  cases c with
  | none =>
    show (notG t : Gate β κ inL outL).mat orc *ᵥ ψ = _
    rw [not_apply]
    funext f
    congr 1
    funext w
    simp only [opV, eq_comm]
  | some c =>
    have hct : c ≠ t := ho c rfl
    show (cnotG c t : Gate β κ inL outL).mat orc *ᵥ ψ = _
    obtain ⟨σ, h, hσ⟩ := cnot_mat (inLen := inL) (outLen := outL) orc c t hct
    refine acts_apply h (fun f w => f w + if t = w then f c else 0) (fun g => ?_) (fun g => ?_) ψ
    · rw [hσ]
      funext w
      by_cases hw : w = t
      · subst hw
        rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hw, if_neg (Ne.symm hw), add_zero]
    · funext w
      dsimp only
      rw [if_neg (Ne.symm hct), add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma circMat_nil' (orc : OracleAssign κ inL outL) :
    circMat (ι := β) orc [] = 1 := rfl

/-- A list of controlled NOTs whose controls are never targets. -/
lemma ops_apply (orc : OracleAssign κ inL outL) (L : List (Option β × β))
    (hv : ∀ o ∈ L, ∀ o' ∈ L, ∀ c, o.1 = some c → c ≠ o'.2) (ψ : Bits β → ℂ) :
    circMat orc (L.map opG) *ᵥ ψ =
      fun f => ψ (fun w => f w + (L.map fun o => if o.2 = w then opV o f else 0).sum) := by
  induction L generalizing ψ with
  | nil =>
    funext f
    simp [circMat_nil']
  | cons o L ih =>
    have ho : opValid o := fun c hc => hv o List.mem_cons_self o List.mem_cons_self c hc
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec, op_apply orc o ho,
      ih (fun a ha b hb => hv a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    funext f
    congr 1
    funext w
    have hz : ∀ c, o.1 = some c →
        (L.map fun a => if a.2 = c then opV a f else 0).sum = 0 := by
      intro c hc
      refine List.sum_eq_zero (fun x hx => ?_)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [if_neg]
      exact fun h => hv o List.mem_cons_self a (List.mem_cons_of_mem _ ha) c hc h.symm
    have e : opV o (fun w => f w + (L.map fun a => if a.2 = w then opV a f else 0).sum) =
        opV o f := by
      obtain ⟨c, t⟩ := o
      cases c with
      | none => rfl
      | some c =>
        show f c + (L.map fun a => if a.2 = c then opV a f else 0).sum = f c
        rw [hz c rfl, add_zero]
    rw [e, List.map_cons, List.sum_cons]
    dsimp only
    ring

end Generic

/-! ### The reprogrammed adversary's gates -/

section Repl

variable {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

end Repl

/-! ### The action of the replacement gates -/

section Sem

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

variable (orcA : OracleAssign GOrc (gInLen d) (gOutLen m0 m1))
  (orcB : OracleAssign GOrc (gInLen d) (gOutLen 1 m1))

end Sem

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the reprogrammed adversary and its probabilities. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### The adversary -/

section Adv

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

def Diff : Prop := ∃ i, b' i ≠ b'' i

instance : Decidable (Diff b' b'') := inferInstanceAs (Decidable (∃ i, b' i ≠ b'' i))

variable {A}

section Facts

variable {mode : GameMode} (hA : A.Valid mode)
include hA

end Facts

end Adv

/-! ### Samples -/

/-! ### The run -/

section Run

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

variable {A} (hA : A.Valid .search)
include hA

end Run

/-! ### Sums over the new wires -/

section Sums

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W]

end Sums

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the estimates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Unitarity and anchor slices -/

section Iso

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

lemma gate_iso {ι κ : Type} [Fintype ι] [DecidableEq ι] {inL outL : κ → ℕ}
    (orc : OracleAssign κ inL outL) (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    Iso (g.mat orc) :=
  iso_of_conjTranspose_mul _
    (Matrix.mem_unitaryGroup_iff'.1 (gate_mat_unitary orc g hg))

lemma wf_inr {ι ι' κ : Type} {inL outL : κ → ℕ} (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    (g.map (Sum.inr : ι → ι' ⊕ ι)).WellFormed := by
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => hg (Sum.inr_injective e)
  | query k inp out =>
    have e : Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) =
        (Sum.inr : ι → ι' ⊕ ι) ∘ Sum.elim inp out := by
      funext x
      cases x <;> rfl
    show Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out))
    rw [e]
    exact Sum.inr_injective.comp hg

lemma circ_normSq (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    normSq (A.gmat orc L *ᵥ ψ) = normSq ψ := by
  unfold MSAdv.gmat
  induction L generalizing ψ with
  | nil => rw [List.map_nil, circMat_nil', one_mulVec]
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)),
      gate_iso _ _ (wf_inr g (hL g List.mem_cons_self))]

/-! ### Moving the final NOT to the end -/

end Iso

/-! ### The winning probability -/

section Prob

variable {ne n m0 m1 : ℕ} {A : MSAdv ne n m0 m1} (b' b'' : Bits (Fin m0))
  (hA : A.Valid .search)
include hA

end Prob

/-! ### The averaged quantities -/

section Avg

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

variable {A} (hA : A.Valid .search)
include hA

/-! #### The reprogrammed adversary -/

variable (b' b'' : Bits (Fin m0))

end Avg

end QubitTracking.Dev.Q713I
end

section
/-! Claim 6.19 from direct-product hardness, I: the linear algebra.
A threshold decomposition of a state with respect to two commuting query-weight operators, and the
resulting bound on the joint success of two commuting effects. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713J

open QubitTracking QubitTracking.Dev.Q713BCore

variable {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
lemma ip_self (ψ : β → ℂ) : star ψ ⬝ᵥ ψ = (normSq ψ : ℂ) := by
  simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]

omit [DecidableEq β] in
lemma re_ip_self (ψ : β → ℂ) : (star ψ ⬝ᵥ ψ).re = normSq ψ := by
  rw [ip_self, Complex.ofReal_re]

omit [DecidableEq β] in
lemma ip_adj (M : Matrix β β ℂ) (u v : β → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

omit [DecidableEq β] in
lemma ip_herm {M : Matrix β β ℂ} (hM : M.IsHermitian) (u v : β → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v := by
  rw [ip_adj, hM.eq]

omit [DecidableEq β] in
lemma ip_norm_le (u v : β → ℂ) : ‖star u ⬝ᵥ v‖ ≤ nv u * nv v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ β) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

omit [DecidableEq β] in
lemma re_ip_le (u v : β → ℂ) : (star u ⬝ᵥ v).re ≤ nv u * nv v :=
  le_trans (Complex.re_le_norm _) (ip_norm_le u v)

/-! ### Positive operators -/

omit [DecidableEq β] in
lemma psd_re {M : Matrix β β ℂ} (hM : M.PosSemidef) (v : β → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re :=
  (Complex.le_def.1 (hM.dotProduct_mulVec_nonneg v)).1

lemma cont_spec (W : Matrix β β ℂ) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ W) :=
  (Matrix.finite_real_spectrum (A := W)).continuousOn g

lemma psd_cfc {W : Matrix β β ℂ} (hW : IsSelfAdjoint W) (g : ℝ → ℝ)
    (hg : ∀ x ∈ spectrum ℝ W, 0 ≤ g x) : (cfc g W).PosSemidef := by
  have e : cfc g W = (cfc (fun x => Real.sqrt (g x)) W)ᴴ * cfc (fun x => Real.sqrt (g x)) W := by
    have h : (cfc (fun x => Real.sqrt (g x)) W)ᴴ = cfc (fun x => Real.sqrt (g x)) W :=
      (cfc_predicate (fun x => Real.sqrt (g x)) W : IsSelfAdjoint _)
    rw [h, ← cfc_mul _ _ W (cont_spec _ _) (cont_spec _ _)]
    exact cfc_congr (fun x hx => (Real.mul_self_sqrt (hg x hx)).symm)
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

lemma spec_nonneg {W : Matrix β β ℂ} (hW : W.PosSemidef) : ∀ x ∈ spectrum ℝ W, (0 : ℝ) ≤ x := by
  intro x hx
  rw [hW.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hW.eigenvalues_nonneg i

lemma psd_mul {A B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) :
    (A * B).PosSemidef := by
  have hsa : IsSelfAdjoint A := hA.1
  set s := cfc Real.sqrt A with hs
  have hss : s * s = A := by
    rw [hs, ← cfc_mul _ _ A (cont_spec _ _) (cont_spec _ _)]
    conv_rhs => rw [← cfc_id ℝ A hsa]
    exact cfc_congr (fun x hx => Real.mul_self_sqrt (spec_nonneg hA x hx))
  have hsB : Commute s B := h.cfc_real _
  have hsH : sᴴ = s := (cfc_predicate Real.sqrt A : IsSelfAdjoint _)
  have e : A * B = sᴴ * B * s := by
    rw [hsH, ← hss, mul_assoc, mul_assoc, hsB.eq]
  rw [e]
  exact hB.conjTranspose_mul_mul_same _

/-! ### The threshold projector -/

noncomputable def chi (τ : ℝ) : ℝ → ℝ := fun x => if τ ≤ x then 1 else 0

noncomputable def thr (τ : ℝ) (W : Matrix β β ℂ) : Matrix β β ℂ := cfc (chi τ) W

lemma thr_herm (τ : ℝ) (W : Matrix β β ℂ) : (thr τ W).IsHermitian :=
  (cfc_predicate (chi τ) W : IsSelfAdjoint _)

lemma thr_idem (τ : ℝ) (W : Matrix β β ℂ) : thr τ W * thr τ W = thr τ W := by
  unfold thr
  rw [← cfc_mul _ _ W (cont_spec _ _) (cont_spec _ _)]
  refine cfc_congr (fun x _ => ?_)
  unfold chi
  split_ifs <;> simp

lemma thr_commute {τ : ℝ} {W X : Matrix β β ℂ} (h : Commute W X) : Commute (thr τ W) X :=
  h.cfc_real _

lemma thr_psd (τ : ℝ) {W : Matrix β β ℂ} (hW : W.PosSemidef) : (thr τ W).PosSemidef :=
  psd_cfc hW.1 _ (fun x _ => by unfold chi; split_ifs <;> norm_num)

lemma one_sub_thr_psd (τ : ℝ) {W : Matrix β β ℂ} (hW : W.PosSemidef) :
    (1 - thr τ W).PosSemidef := by
  have hsa : IsSelfAdjoint W := hW.1
  have e : 1 - thr τ W = cfc (fun x => 1 - chi τ x) W := by
    rw [cfc_sub _ _ W (cont_spec _ _) (cont_spec _ _), cfc_const_one ℝ W]
    rfl
  rw [e]
  exact psd_cfc hsa _ (fun x _ => by unfold chi; split_ifs <;> norm_num)

/-- `τ(1 − Λ) − W(1 − Λ) ≥ 0`. -/
lemma thr_low (τ : ℝ) {W : Matrix β β ℂ} (hW : W.PosSemidef) :
    ((τ : ℂ) • (1 - thr τ W) - W * (1 - thr τ W)).PosSemidef := by
  have hsa : IsSelfAdjoint W := hW.1
  have e1 : 1 - thr τ W = cfc (fun x => 1 - chi τ x) W := by
    rw [cfc_sub _ _ W (cont_spec _ _) (cont_spec _ _), cfc_const_one ℝ W]
    rfl
  have e : (τ : ℂ) • (1 - thr τ W) - W * (1 - thr τ W) =
      cfc (fun x => τ * (1 - chi τ x) - x * (1 - chi τ x)) W := by
    rw [cfc_sub _ _ W (cont_spec _ _) (cont_spec _ _),
      cfc_const_mul τ _ W (cont_spec _ _),
      cfc_mul (fun x => x) _ W (cont_spec _ _) (cont_spec _ _), cfc_id' ℝ W hsa, ← e1,
      Complex.coe_smul]
  rw [e]
  refine psd_cfc hsa _ (fun x _ => ?_)
  unfold chi
  split_ifs with h
  · simp
  · simp only [sub_zero, mul_one]
    linarith [not_le.1 h]

/-- `W − τΛ ≥ 0`. -/
lemma thr_high (τ : ℝ) {W : Matrix β β ℂ} (hW : W.PosSemidef) :
    (W - (τ : ℂ) • thr τ W).PosSemidef := by
  have hsa : IsSelfAdjoint W := hW.1
  have e : W - (τ : ℂ) • thr τ W = cfc (fun x => x - τ * chi τ x) W := by
    rw [cfc_sub _ _ W (cont_spec _ _) (cont_spec _ _),
      cfc_const_mul τ _ W (cont_spec _ _), cfc_id' ℝ W hsa, Complex.coe_smul]
    rfl
  rw [e]
  refine psd_cfc hsa _ (fun x hx => ?_)
  unfold chi
  split_ifs with h
  · linarith
  · simpa using spec_nonneg hW x hx

lemma normSq_proj {P : Matrix β β ℂ} (hP : P.IsHermitian) (hI : P * P = P) (v : β → ℂ) :
    normSq (P *ᵥ v) = (star v ⬝ᵥ (P *ᵥ v)).re := by
  rw [← re_ip_self, ← ip_herm hP, mulVec_mulVec, hI]

lemma normSq_split {P : Matrix β β ℂ} (hP : P.IsHermitian) (hI : P * P = P) (v : β → ℂ) :
    normSq (P *ᵥ v) + normSq ((1 - P) *ᵥ v) = normSq v := by
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQI : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hI, sub_self, sub_zero]
  rw [normSq_proj hP hI, normSq_proj hQ hQI, ← Complex.add_re, ← dotProduct_add,
    ← add_mulVec, add_sub_cancel, one_mulVec, re_ip_self]

lemma normSq_proj_le {P : Matrix β β ℂ} (hP : P.IsHermitian) (hI : P * P = P) (v : β → ℂ) :
    normSq (P *ᵥ v) ≤ normSq v := by
  have h := normSq_split hP hI v
  have : 0 ≤ normSq ((1 - P) *ᵥ v) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  linarith

/-- **Threshold decomposition.** For commuting positive `A`, `B` and a unit-bounded `ψ`. -/
lemma decomp (τ : ℝ) (hτ : 0 < τ) (A B : Matrix β β ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : Commute A B) (ψ : β → ℂ) (hψ : normSq ψ ≤ 1) :
    let ψ1 := (1 - thr τ A) *ᵥ ψ
    let ψ2 := (thr τ A * (1 - thr τ B)) *ᵥ ψ
    let ψ3 := (thr τ A * thr τ B) *ᵥ ψ
    ψ1 + ψ2 + ψ3 = ψ ∧ star ψ1 ⬝ᵥ ψ2 = 0 ∧ normSq ψ1 + normSq ψ2 ≤ normSq ψ ∧
      normSq ψ3 ≤ normSq ψ ∧
      (star ψ1 ⬝ᵥ (A *ᵥ ψ1)).re ≤ τ ∧ (star ψ2 ⬝ᵥ (B *ᵥ ψ2)).re ≤ τ ∧
      τ ^ 2 * normSq ψ3 ≤ (star ψ ⬝ᵥ ((A * B) *ᵥ ψ)).re := by
  intro ψ1 ψ2 ψ3
  set L := thr τ A with hL
  set G := thr τ B with hG
  have hLH : L.IsHermitian := thr_herm _ _
  have hGH : G.IsHermitian := thr_herm _ _
  have hLI : L * L = L := thr_idem _ _
  have hGI : G * G = G := thr_idem _ _
  have hL'H : (1 - L).IsHermitian := isHermitian_one.sub hLH
  have hG'H : (1 - G).IsHermitian := isHermitian_one.sub hGH
  have hL'I : (1 - L) * (1 - L) = 1 - L := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hLI, sub_self, sub_zero]
  have hG'I : (1 - G) * (1 - G) = 1 - G := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hGI, sub_self, sub_zero]
  have cLA : Commute L A := thr_commute (Commute.refl A)
  have cLB : Commute L B := thr_commute hAB
  have cLG : Commute L G := (thr_commute (τ := τ) cLB.symm).symm
  have cGB : Commute G B := thr_commute (Commute.refl B)
  have cGA : Commute G A := thr_commute hAB.symm
  have e2 : ψ2 = L *ᵥ ((1 - G) *ᵥ ψ) := (mulVec_mulVec ψ L (1 - G)).symm
  have e2' : ψ2 = (1 - G) *ᵥ (L *ᵥ ψ) := by
    rw [mulVec_mulVec]
    have : L * (1 - G) = (1 - G) * L := ((Commute.one_right L).sub_right cLG).eq
    show (L * (1 - G)) *ᵥ ψ = _
    rw [this]
  have e3 : ψ3 = L *ᵥ (G *ᵥ ψ) := (mulVec_mulVec ψ L G).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 - L) *ᵥ ψ + (L * (1 - G)) *ᵥ ψ + (L * G) *ᵥ ψ = ψ
    rw [← add_mulVec, ← add_mulVec]
    have : 1 - L + L * (1 - G) + L * G = 1 := by
      rw [mul_sub, mul_one]; abel
    rw [this, one_mulVec]
  · show star ((1 - L) *ᵥ ψ) ⬝ᵥ ψ2 = 0
    rw [← ip_herm hL'H, e2, mulVec_mulVec, sub_mul, one_mul, hLI, sub_self, zero_mulVec,
      dotProduct_zero]
  · have h1 : normSq ψ2 ≤ normSq (L *ᵥ ψ) := by
      rw [e2']; exact normSq_proj_le hG'H hG'I _
    have h2 := normSq_split hLH hLI ψ
    show normSq ((1 - L) *ᵥ ψ) + normSq ψ2 ≤ normSq ψ
    linarith
  · rw [e3]
    exact le_trans (normSq_proj_le hLH hLI _) (normSq_proj_le hGH hGI _)
  · have h := psd_re (thr_low τ hA) ψ1
    rw [← hL] at h
    have e : (1 - L) *ᵥ ψ1 = ψ1 := by
      show (1 - L) *ᵥ ((1 - L) *ᵥ ψ) = _
      rw [mulVec_mulVec, hL'I]
    rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, e, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, re_ip_self] at h
    have h1 : normSq ψ1 ≤ 1 := le_trans (normSq_proj_le hL'H hL'I ψ) hψ
    nlinarith
  · set φ := (1 - G) *ᵥ ψ with hφ
    have hφ1 : normSq φ ≤ 1 := le_trans (normSq_proj_le hG'H hG'I ψ) hψ
    have hlow : (star φ ⬝ᵥ (B *ᵥ φ)).re ≤ τ := by
      have h := psd_re (thr_low τ hB) φ
      rw [← hG] at h
      have e : (1 - G) *ᵥ φ = φ := by rw [hφ, mulVec_mulVec, hG'I]
      rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, e, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, re_ip_self] at h
      nlinarith
    have hpos : (B * (1 - L)).PosSemidef := by
      refine psd_mul hB (one_sub_thr_psd τ hA) ?_
      exact (Commute.one_right B).sub_right cLB.symm
    have h := psd_re hpos φ
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, Complex.sub_re] at h
    have e : star ψ2 ⬝ᵥ (B *ᵥ ψ2) = star φ ⬝ᵥ ((B * L) *ᵥ φ) := by
      rw [e2, ← ip_herm hLH, mulVec_mulVec, mulVec_mulVec]
      have : L * B * L = B * L := by rw [cLB.eq, mul_assoc, hLI]
      rw [this]
    rw [e]
    linarith
  · have hGpsd : G.PosSemidef := thr_psd τ hB
    have hLpsd : L.PosSemidef := thr_psd τ hA
    have p1 : ((A - (τ : ℂ) • L) * B).PosSemidef :=
      psd_mul (thr_high τ hA) hB (hAB.sub_left (cLB.smul_left _))
    have p2 : (L * (B - (τ : ℂ) • G)).PosSemidef :=
      psd_mul hLpsd (thr_high τ hB) (cLB.sub_right (cLG.smul_right _))
    have h1 := psd_re p1 ψ
    have h2 := psd_re p2 ψ
    have id : A * B = (A - (τ : ℂ) • L) * B + (τ : ℂ) • (L * (B - (τ : ℂ) • G)) +
        ((τ : ℂ) * (τ : ℂ)) • (L * G) := by
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      abel
    have e : star ψ ⬝ᵥ ((L * G) *ᵥ ψ) = (normSq ψ3 : ℂ) := by
      rw [← ip_self]
      show _ = star ((L * G) *ᵥ ψ) ⬝ᵥ ((L * G) *ᵥ ψ)
      have hH : (L * G)ᴴ = L * G := by
        rw [conjTranspose_mul, hLH.eq, hGH.eq, cLG.eq]
      have hI : (L * G) * (L * G) = L * G := by
        calc L * G * (L * G) = L * (G * L) * G := by simp only [mul_assoc]
          _ = (L * L) * (G * G) := by rw [← cLG.eq]; simp only [mul_assoc]
          _ = L * G := by rw [hLI, hGI]
      rw [← ip_herm (show (L * G).IsHermitian from hH), mulVec_mulVec, hI]
    rw [id, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, smul_mulVec,
      dotProduct_smul, dotProduct_smul, Complex.add_re, Complex.add_re, e,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have := mul_nonneg hτ.le h2
    nlinarith

/-! ### Effects -/

/-- An effect: positive, below the identity, norm non-increasing. -/
structure Eff (P : Matrix β β ℂ) : Prop where
  psd : P.PosSemidef
  psd' : (1 - P).PosSemidef
  le : ∀ v, nv (P *ᵥ v) ≤ nv v

lemma eff_of_proj {U D : Matrix β β ℂ} (hU : Uᴴ * U = 1) (hD : D.IsHermitian) (hDI : D * D = D) :
    Eff (Uᴴ * D * U) := by
  set P := Uᴴ * D * U with hP
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hPH : P.IsHermitian := by
    show Pᴴ = P
    rw [hP, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq, mul_assoc]
  have hPI : P * P = P := by
    calc P * P = Uᴴ * D * (U * Uᴴ) * D * U := by rw [hP]; simp only [mul_assoc]
      _ = Uᴴ * (D * D) * U := by rw [hU', mul_one]; simp only [mul_assoc]
      _ = P := by rw [hDI]
  have hQH : (1 - P).IsHermitian := isHermitian_one.sub hPH
  have hQI : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPI, sub_self, sub_zero]
  have psdOf : ∀ Q : Matrix β β ℂ, Q.IsHermitian → Q * Q = Q → Q.PosSemidef := by
    intro Q h1 h2
    have := posSemidef_conjTranspose_mul_self Q
    rwa [h1.eq, h2] at this
  refine ⟨psdOf P hPH hPI, psdOf _ hQH hQI, fun v => ?_⟩
  rw [nv_eq_sqrt, nv_eq_sqrt]
  exact Real.sqrt_le_sqrt (normSq_proj_le hPH hPI v)

omit [DecidableEq β] in
lemma nv_le_one {v : β → ℂ} (h : normSq v ≤ 1) : nv v ≤ 1 := by
  rw [nv_eq_sqrt]
  exact Real.sqrt_le_one.2 h

lemma re_prod_le {P Q : Matrix β β ℂ} (hP : Eff P) (hQ : Eff Q) (h : Commute P Q) (v : β → ℂ) :
    (star v ⬝ᵥ ((P * Q) *ᵥ v)).re ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
  have p : (P * (1 - Q)).PosSemidef := psd_mul hP.psd hQ.psd' ((Commute.one_right P).sub_right h)
  have := psd_re p v
  rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, Complex.sub_re] at this
  linarith

omit [DecidableEq β] in
lemma re_replace (a a' b : β → ℂ) (e : ℝ) (h : nv (a - a') ≤ e) (hb : nv b ≤ 1) :
    (star a ⬝ᵥ b).re ≤ (star a' ⬝ᵥ b).re + e := by
  have h1 := re_ip_le (a - a') b
  rw [star_sub, sub_dotProduct, Complex.sub_re] at h1
  have h2 : nv (a - a') * nv b ≤ e * 1 :=
    mul_le_mul h hb (nv_nonneg _) (le_trans (nv_nonneg _) h)
  linarith

omit [DecidableEq β] in
lemma re_replace' (a b b' : β → ℂ) (e : ℝ) (h : nv (b - b') ≤ e) (ha : nv a ≤ 1) :
    (star a ⬝ᵥ b).re ≤ (star a ⬝ᵥ b').re + e := by
  have h1 := re_ip_le a (b - b')
  rw [dotProduct_sub, Complex.sub_re] at h1
  have h2 : nv a * nv (b - b') ≤ 1 * e :=
    mul_le_mul ha h (nv_nonneg _) zero_le_one
  linarith

/-- **The joint bound.** Two commuting families of effects, whose reference versions resolve the
identity, on a state split into a part where the first family is close to its reference, an
orthogonal part where the second one is, and a small rest. -/
lemma joint {C : Type} [Fintype C] [DecidableEq C] (hC : 2 ≤ Fintype.card C)
    (P P' : ZMod 2 → Matrix β β ℂ) (Q Q' : ZMod 2 → C → Matrix β β ℂ)
    (hP : ∀ b, Eff (P b)) (hP' : ∀ b, Eff (P' b)) (hQ : ∀ b c, Eff (Q b c))
    (hQ' : ∀ b c, Eff (Q' b c))
    (c1 : ∀ b b' c, Commute (P b) (Q b' c)) (c2 : ∀ b b' c, Commute (P b) (Q' b' c))
    (c3 : ∀ b b' c, Commute (P' b) (Q b' c)) (c4 : ∀ b b' c, Commute (P' b) (Q' b' c))
    (sP : ∑ b, P' b = 1) (sQ : ∀ b, ∑ c, Q' b c = 1)
    (ψ1 ψ2 ψ3 : β → ℂ) (e1 e2 : ℝ) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (h1 : ∀ b, nv (P b *ᵥ ψ1 - P' b *ᵥ ψ1) ≤ e1)
    (h2 : ∀ b c, nv (Q b c *ᵥ ψ2 - Q' b c *ᵥ ψ2) ≤ e2)
    (horth : star ψ1 ⬝ᵥ ψ2 = 0) (hn : normSq ψ1 + normSq ψ2 ≤ normSq (ψ1 + ψ2 + ψ3))
    (hψ : normSq (ψ1 + ψ2 + ψ3) ≤ 1) (h3 : normSq ψ3 ≤ 1) :
    ∑ b, ∑ c, (star (ψ1 + ψ2 + ψ3) ⬝ᵥ ((P b * Q b c) *ᵥ (ψ1 + ψ2 + ψ3))).re ≤
      2 * (Fintype.card C : ℝ) *
        (normSq (ψ1 + ψ2 + ψ3) / 2 + 3 * e1 + 3 * e2 + 3 * nv ψ3) := by
  set ψ := ψ1 + ψ2 + ψ3 with hψdef
  set K : ℝ := (Fintype.card C : ℝ) with hK
  have hK2 : (2 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hC
  have nn : ∀ v : β → ℂ, 0 ≤ normSq v := fun v =>
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have n1 : normSq ψ1 ≤ 1 := by linarith [nn ψ2]
  have n2 : normSq ψ2 ≤ 1 := by linarith [nn ψ1]
  have v1 : nv ψ1 ≤ 1 := nv_le_one n1
  have v2 : nv ψ2 ≤ 1 := nv_le_one n2
  have v3 : nv ψ3 ≤ 1 := nv_le_one h3
  have vψ : nv ψ ≤ 1 := nv_le_one hψ
  set χ := ψ1 + ψ2 with hχ
  have term : ∀ b c, (star ψ ⬝ᵥ ((P b * Q b c) *ᵥ ψ)).re ≤
      (star ψ1 ⬝ᵥ (P' b *ᵥ ψ1)).re + (star ψ2 ⬝ᵥ (Q' b c *ᵥ ψ2)).re +
        2 * (star (P' b *ᵥ ψ1) ⬝ᵥ (Q' b c *ᵥ ψ2)).re +
        (3 * e1 + 3 * e2 + 3 * nv ψ3) := by
    intro b c
    set M := P b * Q b c with hM
    have hMH : M.IsHermitian := (psd_mul (hP b).psd (hQ b c).psd (c1 b b c)).1
    have hMle : ∀ v, nv (M *ᵥ v) ≤ nv v := by
      intro v
      rw [hM, ← mulVec_mulVec]
      exact le_trans ((hP b).le _) ((hQ b c).le _)
    have split : ∀ u v : β → ℂ, star u ⬝ᵥ (M *ᵥ v) = star (P b *ᵥ u) ⬝ᵥ (Q b c *ᵥ v) := by
      intro u v
      rw [hM, ← mulVec_mulVec, ip_herm (hP b).psd.1]
    -- the rest term
    have r : (star ψ ⬝ᵥ (M *ᵥ ψ)).re ≤ (star χ ⬝ᵥ (M *ᵥ χ)).re + 3 * nv ψ3 := by
      have e : ψ = χ + ψ3 := rfl
      have vχ : nv χ ≤ 2 := le_trans (nv_add_le _ _) (by linarith)
      have vχ1 : nv χ ≤ 1 := by
        refine nv_le_one ?_
        have : normSq χ = normSq ψ1 + normSq ψ2 := by
          have z : star ψ2 ⬝ᵥ ψ1 = 0 := by
            rw [star_dotProduct, horth, star_zero]
          have : (normSq χ : ℂ) = (normSq ψ1 : ℂ) + (normSq ψ2 : ℂ) := by
            rw [← ip_self, ← ip_self, ← ip_self, hχ, star_add, add_dotProduct, dotProduct_add,
              dotProduct_add, horth, z, add_zero, zero_add]
          exact_mod_cast this
        linarith
      have a : (star ψ3 ⬝ᵥ (M *ᵥ χ)).re ≤ nv ψ3 := by
        refine le_trans (re_ip_le _ _) ?_
        have := mul_le_mul_of_nonneg_left (le_trans (hMle χ) vχ1) (nv_nonneg ψ3)
        linarith
      have b' : (star χ ⬝ᵥ (M *ᵥ ψ3)).re ≤ nv ψ3 := by
        rw [ip_herm hMH]
        refine le_trans (re_ip_le _ _) ?_
        have := mul_le_mul_of_nonneg_right (le_trans (hMle χ) vχ1) (nv_nonneg ψ3)
        linarith
      have d : (star ψ3 ⬝ᵥ (M *ᵥ ψ3)).re ≤ nv ψ3 := by
        refine le_trans (re_ip_le _ _) ?_
        have := mul_le_mul_of_nonneg_left (le_trans (hMle ψ3) v3) (nv_nonneg ψ3)
        linarith
      rw [e, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re]
      linarith
    have s : (star χ ⬝ᵥ (M *ᵥ χ)).re = (star ψ1 ⬝ᵥ (M *ᵥ ψ1)).re + (star ψ2 ⬝ᵥ (M *ᵥ ψ2)).re +
        2 * (star ψ1 ⬝ᵥ (M *ᵥ ψ2)).re := by
      have sw : (star ψ2 ⬝ᵥ (M *ᵥ ψ1)).re = (star ψ1 ⬝ᵥ (M *ᵥ ψ2)).re := by
        have : star (star ψ1 ⬝ᵥ (M *ᵥ ψ2)) = star ψ2 ⬝ᵥ (M *ᵥ ψ1) := by
          rw [ip_herm hMH ψ2 ψ1, star_dotProduct, star_star]
        rw [← this]
        exact Complex.conj_re _
      rw [hχ, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re]
      rw [sw]; ring
    have t1 : (star ψ1 ⬝ᵥ (M *ᵥ ψ1)).re ≤ (star ψ1 ⬝ᵥ (P' b *ᵥ ψ1)).re + e1 := by
      rw [split]
      have a := re_replace (P b *ᵥ ψ1) (P' b *ᵥ ψ1) (Q b c *ᵥ ψ1) e1 (h1 b)
        (le_trans ((hQ b c).le _) v1)
      have e : star (P' b *ᵥ ψ1) ⬝ᵥ (Q b c *ᵥ ψ1) = star ψ1 ⬝ᵥ ((P' b * Q b c) *ᵥ ψ1) := by
        rw [← mulVec_mulVec, ip_herm (hP' b).psd.1]
      rw [e] at a
      have := re_prod_le (hP' b) (hQ b c) (c3 b b c) ψ1
      linarith
    have t2 : (star ψ2 ⬝ᵥ (M *ᵥ ψ2)).re ≤ (star ψ2 ⬝ᵥ (Q' b c *ᵥ ψ2)).re + e2 := by
      rw [split]
      have a := re_replace' (P b *ᵥ ψ2) (Q b c *ᵥ ψ2) (Q' b c *ᵥ ψ2) e2 (h2 b c)
        (le_trans ((hP b).le _) v2)
      have e : star (P b *ᵥ ψ2) ⬝ᵥ (Q' b c *ᵥ ψ2) = star ψ2 ⬝ᵥ ((Q' b c * P b) *ᵥ ψ2) := by
        rw [← (c2 b b c).eq, ← mulVec_mulVec, ip_herm (hP b).psd.1]
      rw [e] at a
      have := re_prod_le (hQ' b c) (hP b) (c2 b b c).symm ψ2
      linarith
    have t3 : (star ψ1 ⬝ᵥ (M *ᵥ ψ2)).re ≤
        (star (P' b *ᵥ ψ1) ⬝ᵥ (Q' b c *ᵥ ψ2)).re + e1 + e2 := by
      rw [split]
      have a := re_replace (P b *ᵥ ψ1) (P' b *ᵥ ψ1) (Q b c *ᵥ ψ2) e1 (h1 b)
        (le_trans ((hQ b c).le _) v2)
      have a' := re_replace' (P' b *ᵥ ψ1) (Q b c *ᵥ ψ2) (Q' b c *ᵥ ψ2) e2 (h2 b c)
        (le_trans ((hP' b).le _) v1)
      linarith
    linarith
  have S1 : ∑ b, ∑ _c : C, (star ψ1 ⬝ᵥ (P' b *ᵥ ψ1)).re = K * normSq ψ1 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hK]
    congr 1
    rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, sP, one_mulVec, re_ip_self]
  have S2 : ∑ b, ∑ c, (star ψ2 ⬝ᵥ (Q' b c *ᵥ ψ2)).re = 2 * normSq ψ2 := by
    have : ∀ b, ∑ c, (star ψ2 ⬝ᵥ (Q' b c *ᵥ ψ2)).re = normSq ψ2 := by
      intro b
      rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, sQ, one_mulVec, re_ip_self]
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  have S3 : ∑ b, ∑ c, (star (P' b *ᵥ ψ1) ⬝ᵥ (Q' b c *ᵥ ψ2)).re = 0 := by
    have : ∀ b, ∑ c, (star (P' b *ᵥ ψ1) ⬝ᵥ (Q' b c *ᵥ ψ2)).re =
        (star ψ2 ⬝ᵥ (P' b *ᵥ ψ1)).re := by
      intro b
      rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, sQ, one_mulVec]
      rw [star_dotProduct]
      exact Complex.conj_re _
    rw [Finset.sum_congr rfl (fun b _ => this b), ← Complex.re_sum, ← dotProduct_sum,
      ← sum_mulVec, sP, one_mulVec]
    have z : star ψ2 ⬝ᵥ ψ1 = 0 := by
      rw [star_dotProduct, horth, star_zero]
    rw [z, Complex.zero_re]
  refine le_trans (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => term b c))) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at S1 S2 S3 ⊢
  rw [S1, S2, S3]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← hK]
  have hE : 0 ≤ 3 * e1 + 3 * e2 + 3 * nv ψ3 := by
    have := nv_nonneg ψ3
    linarith
  have key : K * normSq ψ1 + 2 * normSq ψ2 ≤ K * normSq ψ := by
    have h1' : 2 * normSq ψ2 ≤ K * normSq ψ2 := mul_le_mul_of_nonneg_right hK2 (nn _)
    have h2' : K * (normSq ψ1 + normSq ψ2) ≤ K * normSq ψ :=
      mul_le_mul_of_nonneg_left hn (by linarith)
    linarith
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) hE]

end QubitTracking.Dev.Q713J
end

section
/-! Claim 6.19 from direct-product hardness, II: circuits.  Inverse circuits, commutation of
circuits on disjoint wires, the effect "run `U`, read the answer wires, run `U†`" as a circuit
with answer copies, and the query-weight (BBBV) bound for it. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713J

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore
  QubitTracking.Dev.Q713I

variable {γ κ : Type} [Fintype γ] [DecidableEq γ] {inL outL : κ → ℕ}

/-! ### Inverse gates -/

def invG : Gate γ κ inL outL → Gate γ κ inL outL
  | .one c U => .one c (star U)
  | .two c₁ c₂ U => .two c₁ c₂ (star U)
  | .query k inp out => .query k inp out

omit [Fintype γ] [DecidableEq γ] in
lemma invG_wf (g : Gate γ κ inL outL) (h : g.WellFormed) : (invG g).WellFormed := by
  cases g <;> exact h

omit [Fintype γ] [DecidableEq γ] in
lemma invG_touches (g : Gate γ κ inL outL) : (invG g).Touches = g.Touches := by
  cases g <;> rfl

lemma gate_unit (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL) (hg : g.WellFormed) :
    (g.mat O)ᴴ * g.mat O = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (gate_mat_unitary O g hg)

lemma invG_mat (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL) (hg : g.WellFormed) :
    (invG g).mat O = (g.mat O)ᴴ := by
  cases g with
  | one c U =>
    show onWires (fun _ : Fin 1 => c) _ = (onWires (fun _ : Fin 1 => c) _)ᴴ
    rw [onWires_conjTranspose]
    rfl
  | two c₁ c₂ U =>
    show onWires (pairWires c₁ c₂) _ = (onWires (pairWires c₁ c₂) _)ᴴ
    rw [onWires_conjTranspose]
    rfl
  | query k inp out =>
    have h2 : queryMat (O k) inp out * queryMat (O k) inp out = 1 := by
      refine Matrix.ext_of_mulVec_single (fun i => ?_)
      rw [← mulVec_mulVec, one_mulVec, queryMat_mulVec _ _ _ hg, queryMat_mulVec _ _ _ hg]
      funext f
      exact congrArg _ (tau_tau (O k) inp out hg f)
    have h1 := gate_unit O (.query k inp out) hg
    show queryMat (O k) inp out = (queryMat (O k) inp out)ᴴ
    change (queryMat (O k) inp out)ᴴ * queryMat (O k) inp out = 1 at h1
    calc queryMat (O k) inp out
        = ((queryMat (O k) inp out)ᴴ * queryMat (O k) inp out) * queryMat (O k) inp out := by
          rw [h1, one_mul]
      _ = (queryMat (O k) inp out)ᴴ := by rw [mul_assoc, h2, mul_one]

lemma circ_cons (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL)
    (L : List (Gate γ κ inL outL)) : circMat O (g :: L) = circMat O L * g.mat O :=
  QubitTracking.Dev.C.circMat_cons O g L

lemma circ_unit (O : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : ∀ g ∈ L, g.WellFormed) : (circMat O L)ᴴ * circMat O L = 1 := by
  induction L with
  | nil => rw [circMat_nil', conjTranspose_one, one_mul]
  | cons g L ih =>
    rw [circ_cons, conjTranspose_mul, mul_assoc, ← mul_assoc ((circMat O L)ᴴ),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), one_mul,
      gate_unit O g (h g List.mem_cons_self)]

lemma circ_inv (O : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : ∀ g ∈ L, g.WellFormed) : circMat O (L.reverse.map invG) = (circMat O L)ᴴ := by
  induction L with
  | nil => rw [List.reverse_nil, List.map_nil, circMat_nil', conjTranspose_one]
  | cons g L ih =>
    rw [List.reverse_cons, List.map_append, QubitTracking.Dev.Q713D.circMat_append,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), circ_cons, conjTranspose_mul]
    congr 1
    rw [List.map_singleton, circ_cons, circMat_nil', one_mul,
      invG_mat O g (h g List.mem_cons_self)]

lemma circ_normSq' (O : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : ∀ g ∈ L, g.WellFormed) (ψ : Bits γ → ℂ) : normSq (circMat O L *ᵥ ψ) = normSq ψ :=
  iso_of_conjTranspose_mul _ (circ_unit O L h) ψ

/-! ### Diagonal predicates and the algebra generated on a set of wires -/

noncomputable def dg (P : Bits γ → Prop) [DecidablePred P] : Matrix (Bits γ) (Bits γ) ℂ :=
  Matrix.diagonal fun f => if P f then 1 else 0

lemma dg_mulVec (P : Bits γ → Prop) [DecidablePred P] (ψ : Bits γ → ℂ) :
    dg P *ᵥ ψ = res P ψ := by
  funext f
  rw [dg, mulVec_diagonal]
  unfold res
  split_ifs <;> simp

lemma dg_herm (P : Bits γ → Prop) [DecidablePred P] : (dg P).IsHermitian := by
  unfold dg
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  funext f
  show star (if P f then (1 : ℂ) else 0) = if P f then 1 else 0
  split_ifs <;> simp

lemma dg_idem (P : Bits γ → Prop) [DecidablePred P] : dg P * dg P = dg P := by
  unfold dg
  rw [diagonal_mul_diagonal]
  congr 1
  funext f
  split_ifs <;> simp

/-- `P` depends only on the wires in `S`. -/
def Dep (S : γ → Prop) (P : Bits γ → Prop) : Prop :=
  ∀ f g : Bits γ, (∀ i, S i → f i = g i) → (P f ↔ P g)

def gens (inL outL : κ → ℕ) (S : γ → Prop) : Set (Matrix (Bits γ) (Bits γ) ℂ) :=
  {M | (∃ (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL), g.WellFormed ∧
      (∀ w, g.Touches w → S w) ∧ M = g.mat O) ∨
    (∃ (P : Bits γ → Prop) (_ : DecidablePred P), Dep S P ∧ M = dg P)}

def alg (inL outL : κ → ℕ) (S : γ → Prop) : Subalgebra ℂ (Matrix (Bits γ) (Bits γ) ℂ) :=
  Algebra.adjoin ℂ (gens inL outL S)

lemma commute_gens {S T : γ → Prop} (hd : ∀ i, S i → ¬ T i) (a b : Matrix (Bits γ) (Bits γ) ℂ)
    (ha : a ∈ gens inL outL S) (hb : b ∈ gens inL outL T) : Commute a b := by
  have dgate : ∀ (S T : γ → Prop), (∀ i, S i → ¬ T i) → ∀ (P : Bits γ → Prop) [DecidablePred P],
      Dep S P → ∀ (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL),
      (∀ w, g.Touches w → T w) → Commute (dg P) (g.mat O) := by
    intro S T hd P _ hP O g hg
    refine Matrix.ext_of_mulVec_single (fun i => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dg_mulVec, dg_mulVec]
    exact (gate_loc O g).res_comm P
      (fun f f' h => hP f f' (fun w hw => h w (fun ht => hd w hw (hg w ht)))) _
  rcases ha with ⟨O, g, _, hg, rfl⟩ | ⟨P, i1, hP, rfl⟩ <;>
    rcases hb with ⟨O', g', _, hg', rfl⟩ | ⟨Q, i2, hQ, rfl⟩
  · exact (gate_loc O g).commute (gate_loc O' g') (fun i hi hi' => hd i (hg i hi) (hg' i hi'))
  · exact (dgate T S (fun i ht hs => hd i hs ht) Q hQ O g hg).symm
  · exact dgate S T hd P hP O' g' hg'
  · unfold dg Commute SemiconjBy
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext f
    rw [mul_comm]

lemma commute_alg {S T : γ → Prop} (hd : ∀ i, S i → ¬ T i) {a b : Matrix (Bits γ) (Bits γ) ℂ}
    (ha : a ∈ alg inL outL S) (hb : b ∈ alg inL outL T) : Commute a b := by
  have h1 : ∀ x ∈ gens inL outL S, Commute x b := by
    intro x hx
    exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
      (fun y hy => commute_gens hd x y hx hy)
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
    (fun y hy => (h1 y hy).symm)).symm

lemma gate_mem {S : γ → Prop} (O : OracleAssign κ inL outL) (g : Gate γ κ inL outL)
    (h : g.WellFormed) (hS : ∀ w, g.Touches w → S w) : g.mat O ∈ alg inL outL S :=
  Algebra.subset_adjoin (Or.inl ⟨O, g, h, hS, rfl⟩)

lemma dg_mem {S : γ → Prop} (P : Bits γ → Prop) [DecidablePred P] (h : Dep S P) :
    dg P ∈ alg inL outL S :=
  Algebra.subset_adjoin (Or.inr ⟨P, inferInstance, h, rfl⟩)

/-- Every gate of `L` is well formed and touches only wires of `S`. -/
def On (S : γ → Prop) (L : List (Gate γ κ inL outL)) : Prop :=
  ∀ g ∈ L, g.WellFormed ∧ ∀ w, g.Touches w → S w

lemma circ_mem {S : γ → Prop} (O : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : On S L) : circMat O L ∈ alg inL outL S := by
  induction L with
  | nil => rw [circMat_nil']; exact one_mem _
  | cons g L ih =>
    rw [circ_cons]
    exact mul_mem (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (gate_mem O g (h g List.mem_cons_self).1 (h g List.mem_cons_self).2)

lemma circH_mem {S : γ → Prop} (O : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : On S L) : (circMat O L)ᴴ ∈ alg inL outL S := by
  rw [← circ_inv O L (fun g hg => (h g hg).1)]
  refine circ_mem O _ (fun g hg => ?_)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := h g' (List.mem_reverse.1 hg')
  exact ⟨invG_wf _ this.1, by rw [invG_touches]; exact this.2⟩

omit [Fintype γ] [DecidableEq γ] in
lemma On.take {S : γ → Prop} {L : List (Gate γ κ inL outL)} (h : On S L) (i : ℕ) :
    On S (L.take i) := fun g hg => h g (List.mem_of_mem_take hg)

/-! ### The effect of a circuit and its realisation with answer copies -/

section Side

variable {m : ℕ} (U : List (Gate γ κ inL outL)) (w a : Fin m → γ)

/-- `U† D_y U`, with `D_y` the projector on "the wires `w` hold `y`". -/
noncomputable def effy (O : OracleAssign κ inL outL) (y : Bits (Fin m)) :
    Matrix (Bits γ) (Bits γ) ℂ :=
  (circMat O U)ᴴ * dg (fun f : Bits γ => f ∘ w = y) * circMat O U

def copyOps : List (Option γ × γ) := (List.finRange m).map fun j => (some (w j), a j)

def copyC : List (Gate γ κ inL outL) := (copyOps w a).map opG

/-- `U`, copy the answers to `a`, `U†`. -/
def sideC : List (Gate γ κ inL outL) := U ++ copyC w a ++ U.reverse.map invG

/-- The wire content added by the copy. -/
def sh (y : Bits (Fin m)) : Bits γ := fun i => ∑ j, if a j = i then y j else 0

omit [Fintype γ] in
lemma sh_at (ha : Function.Injective a) (y : Bits (Fin m)) (j : Fin m) : sh a y (a j) = y j := by
  simp [sh, ha.eq_iff]

omit [Fintype γ] in
lemma sh_off (y : Bits (Fin m)) (i : γ) (hi : ∀ j, a j ≠ i) : sh a y i = 0 := by
  simp [sh, hi]

variable (hwa : ∀ j k, w j ≠ a k)
include hwa

lemma copy_apply (O : OracleAssign κ inL outL) (φ : Bits γ → ℂ) :
    circMat O (copyC w a) *ᵥ φ = fun f => φ (f + sh a (f ∘ w)) := by
  have h := ops_apply O (copyOps w a) (by
    intro o ho o' ho' c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ho
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ho'
    cases hc
    exact hwa j k) φ
  refine h.trans ?_
  funext f
  congr 1
  funext i
  rw [Pi.add_apply]
  congr 1
  rw [copyOps, List.map_map, sh, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

variable (ha : Function.Injective a) {S : γ → Prop}
  (hU : On S U) (haU : ∀ g ∈ U, ∀ j, ¬ g.Touches (a j))

omit hwa in
include haU hU in
lemma circ_shift (O : OracleAssign κ inL outL) (v : Bits γ) (hv : ∀ i, (∀ j, a j ≠ i) → v i = 0)
    (φ : Bits γ → ℂ) :
    circMat O U *ᵥ (fun f => φ (f + v)) = (fun f => (circMat O U *ᵥ φ) (f + v)) ∧
    (circMat O U)ᴴ *ᵥ (fun f => φ (f + v)) = (fun f => ((circMat O U)ᴴ *ᵥ φ) (f + v)) := by
  have key : ∀ L : List (Gate γ κ inL outL), (∀ g ∈ L, ∀ j, ¬ g.Touches (a j)) →
      ∀ φ : Bits γ → ℂ, circMat O L *ᵥ (fun f => φ (f + v)) =
        fun f => (circMat O L *ᵥ φ) (f + v) := by
    intro L
    induction L with
    | nil => intro _ φ; simp only [circMat_nil', one_mulVec]
    | cons g L ih =>
      intro h φ
      have hg : ∀ i, g.Touches i → v i = 0 := fun i hi =>
        hv i (fun j hj => h g List.mem_cons_self j (hj ▸ hi))
      rw [circ_cons, ← mulVec_mulVec, (gate_loc O g).shift v hg,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      funext f
      rw [mulVec_mulVec]
  refine ⟨key U haU φ, ?_⟩
  rw [← circ_inv O U (fun g hg => (hU g hg).1)]
  refine key _ (fun g hg j => ?_) φ
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  rw [invG_touches]
  exact haU g' (List.mem_reverse.1 hg') j

omit hwa in
include haU hU in
/-- The effects keep the answer copies zero. -/
lemma effy_supp (O : OracleAssign κ inL outL) (y : Bits (Fin m)) (φ : Bits γ → ℂ)
    (hφ : res (fun f : Bits γ => ∀ j, f (a j) = 0) φ = φ) :
    res (fun f : Bits γ => ∀ j, f (a j) = 0) (effy U w O y *ᵥ φ) = effy U w O y *ᵥ φ := by
  set Z := dg (fun f : Bits γ => ∀ j, f (a j) = 0) with hZ
  have hdep : Dep (fun i => ∃ j, a j = i) (fun f : Bits γ => ∀ j, f (a j) = 0) := by
    intro f g h
    exact forall_congr' (fun j => by rw [h _ ⟨j, rfl⟩])
  have hZm : Z ∈ alg inL outL (fun i => ∃ j, a j = i) := dg_mem _ hdep
  have hU' : On (fun i => ∀ j, a j ≠ i) U := fun g hg =>
    ⟨(hU g hg).1, fun x hx j hj => haU g hg j (hj ▸ hx)⟩
  have d : ∀ i : γ, (∃ j, a j = i) → ¬ (∀ j, a j ≠ i) := fun i ⟨j, hj⟩ h => h j hj
  have c1 : Commute Z (circMat O U) := commute_alg d hZm (circ_mem O U hU')
  have c2 : Commute Z (circMat O U)ᴴ := commute_alg d hZm (circH_mem O U hU')
  have c3 : Commute Z (dg (fun f : Bits γ => f ∘ w = y)) := by
    rw [hZ]
    unfold dg Commute SemiconjBy
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext f
    rw [mul_comm]
  have c : Commute Z (effy U w O y) := (c2.mul_right c3).mul_right c1
  have hφ' : Z *ᵥ φ = φ := by rw [hZ, dg_mulVec, hφ]
  rw [← dg_mulVec, ← hZ, mulVec_mulVec, c.eq, ← mulVec_mulVec, hφ']

include ha hU haU in
lemma side_apply (O : OracleAssign κ inL outL) (φ : Bits γ → ℂ)
    (hφ : res (fun f : Bits γ => ∀ j, f (a j) = 0) φ = φ) (f : Bits γ) :
    (circMat O (sideC U w a) *ᵥ φ) f = (effy U w O (f ∘ a) *ᵥ φ) (f + sh a (f ∘ a)) := by
  set y := f ∘ a with hy
  set χ := circMat O U *ᵥ φ with hχ
  have hχ0 : ∀ g : Bits γ, (∃ j, g (a j) ≠ 0) → χ g = 0 := by
    intro g ⟨j, hj⟩
    have hdep : Dep (fun i => ∃ j, a j = i) (fun f : Bits γ => ∀ j, f (a j) = 0) := by
      intro f g h
      exact forall_congr' (fun j => by rw [h _ ⟨j, rfl⟩])
    have hU' : On (fun i => ∀ j, a j ≠ i) U := fun g hg =>
      ⟨(hU g hg).1, fun x hx j hj => haU g hg j (hj ▸ hx)⟩
    have c : Commute (dg (fun f : Bits γ => ∀ j, f (a j) = 0)) (circMat O U) :=
      commute_alg (fun i ⟨j, hj⟩ h => h j hj) (dg_mem (inL := inL) (outL := outL) _ hdep)
        (circ_mem O U hU')
    have e : res (fun f : Bits γ => ∀ j, f (a j) = 0) χ = χ := by
      rw [hχ, ← dg_mulVec, mulVec_mulVec, c.eq, ← mulVec_mulVec, dg_mulVec, hφ]
    rw [← e]
    unfold res
    rw [if_neg (fun h => hj (h j))]
  have hres : res (fun g : Bits γ => g ∘ a = y) (circMat O (copyC w a) *ᵥ χ) =
      fun g => (res (fun g : Bits γ => g ∘ w = y) χ) (g + sh a y) := by
    rw [copy_apply w a hwa]
    funext g
    have hw : (g + sh a y) ∘ w = g ∘ w := by
      funext j
      show g (w j) + sh a y (w j) = g (w j)
      rw [sh_off a y _ (fun k h => hwa j k h.symm), add_zero]
    have z2 : ∀ x z : ZMod 2, x + z = 0 → x = z := by decide
    unfold res
    dsimp only
    simp only [hw]
    by_cases h1 : g ∘ a = y
    · rw [if_pos h1]
      by_cases h2 : g ∘ w = y
      · rw [if_pos h2, h2]
      · rw [if_neg h2]
        refine hχ0 _ ?_
        by_contra hc
        push Not at hc
        apply h2
        funext j
        have := hc j
        rw [Pi.add_apply, sh_at a ha] at this
        rw [← h1]
        exact (z2 _ _ this).symm
    · rw [if_neg h1]
      symm
      split_ifs with h2
      · refine hχ0 _ ?_
        by_contra hc
        push Not at hc
        apply h1
        funext j
        have := hc j
        rw [Pi.add_apply, sh_at a ha] at this
        exact z2 _ _ this
      · rfl
  have hM : circMat O (sideC U w a) *ᵥ φ =
      (circMat O U)ᴴ *ᵥ (circMat O (copyC w a) *ᵥ χ) := by
    rw [sideC, QubitTracking.Dev.Q713D.circMat_append, QubitTracking.Dev.Q713D.circMat_append, circ_inv O U (fun g hg => (hU g hg).1),
      ← mulVec_mulVec, ← mulVec_mulVec]
  have hdepy : Dep (fun i => ∃ j, a j = i) (fun g : Bits γ => g ∘ a = y) := by
    intro f g h
    have : f ∘ a = g ∘ a := funext (fun j => h _ ⟨j, rfl⟩)
    show f ∘ a = y ↔ g ∘ a = y
    rw [this]
  have hU' : On (fun i => ∀ j, a j ≠ i) U := fun g hg =>
    ⟨(hU g hg).1, fun x hx j hj => haU g hg j (hj ▸ hx)⟩
  have c : Commute (dg (fun g : Bits γ => g ∘ a = y)) (circMat O U)ᴴ :=
    commute_alg (fun i ⟨j, hj⟩ h => h j hj) (dg_mem (inL := inL) (outL := outL) _ hdepy)
      (circH_mem O U hU')
  have e1 : (circMat O (sideC U w a) *ᵥ φ) f =
      res (fun g : Bits γ => g ∘ a = y) (circMat O (sideC U w a) *ᵥ φ) f := by
    unfold res
    rw [if_pos hy.symm]
  have hv : ∀ i, (∀ j, a j ≠ i) → sh a y i = 0 := fun i hi => sh_off a y i hi
  rw [e1, hM, ← dg_mulVec, mulVec_mulVec, c.eq, ← mulVec_mulVec, dg_mulVec, hres,
    (circ_shift U a hU haU O (sh a y) hv _).2]
  show _ = (((circMat O U)ᴴ * dg (fun f : Bits γ => f ∘ w = y) * circMat O U) *ᵥ φ) (f + sh a y)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dg_mulVec]

include hwa ha hU haU in
/-- The effects differ no more than the copy circuits. -/
lemma effy_diff (O O' : OracleAssign κ inL outL) (φ : Bits γ → ℂ)
    (hφ : res (fun f : Bits γ => ∀ j, f (a j) = 0) φ = φ) (y : Bits (Fin m)) :
    nv (effy U w O y *ᵥ φ - effy U w O' y *ᵥ φ) ≤
      nv (circMat O (sideC U w a) *ᵥ φ - circMat O' (sideC U w a) *ᵥ φ) := by
  rw [nv_eq_sqrt, nv_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  set D := circMat O (sideC U w a) *ᵥ φ - circMat O' (sideC U w a) *ᵥ φ with hD
  have key : ∀ g : Bits γ, Complex.normSq ((effy U w O y *ᵥ φ - effy U w O' y *ᵥ φ) g) ≤
      Complex.normSq (D (g + sh a y)) := by
    intro g
    by_cases hg : ∀ j, g (a j) = 0
    · have hfa : (g + sh a y) ∘ a = y := by
        funext j
        show g (a j) + sh a y (a j) = y j
        rw [hg j, zero_add, sh_at a ha]
      have hb : g + sh a y + sh a y = g := by
        funext i
        rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have e : (effy U w O y *ᵥ φ - effy U w O' y *ᵥ φ) g = D (g + sh a y) := by
        rw [hD, Pi.sub_apply, Pi.sub_apply, side_apply U w a hwa ha hU haU O φ hφ,
          side_apply U w a hwa ha hU haU O' φ hφ, hfa, hb]
      rw [e]
    · have z : ∀ O : OracleAssign κ inL outL, (effy U w O y *ᵥ φ) g = 0 := by
        intro O
        rw [← effy_supp U w a hU haU O y φ hφ]
        unfold res
        rw [if_neg hg]
      rw [Pi.sub_apply, z, z, sub_zero, map_zero]
      exact Complex.normSq_nonneg _
  have inv : Function.Involutive (fun g : Bits γ => g + sh a y) := fun g => by
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc normSq (effy U w O y *ᵥ φ - effy U w O' y *ᵥ φ)
      ≤ ∑ g : Bits γ, Complex.normSq (D (g + sh a y)) := Finset.sum_le_sum (fun g _ => key g)
    _ = normSq D := Equiv.sum_comp (inv.toPerm _) (fun g => Complex.normSq (D g))

end Side

/-! ### Query weight -/

variable (Z : (k : κ) → Bits (Fin (inL k)) → Prop)

/-- The gate is a query whose input register lies in `Z`. -/
def zg : Gate γ κ inL outL → Bits γ → Prop
  | .query k inp _, f => Z k (f ∘ inp)
  | _, _ => False

noncomputable instance (g : Gate γ κ inL outL) : DecidablePred (zg Z g) := Classical.decPred _

noncomputable def wmat (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL)) :
    Matrix (Bits γ) (Bits γ) ℂ :=
  ∑ i : Fin L.length, (circMat O0 (L.take i))ᴴ * dg (zg Z L[i]) * circMat O0 (L.take i)

noncomputable def wterm (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL)) (i : ℕ)
    (g : Gate γ κ inL outL) : Matrix (Bits γ) (Bits γ) ℂ :=
  dg (zg Z g) * circMat O0 (L.take i)

lemma wmat_eq (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL)) :
    wmat Z O0 L = ∑ i : Fin L.length, (wterm Z O0 L i L[i])ᴴ * wterm Z O0 L i L[i] := by
  unfold wmat wterm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [conjTranspose_mul, (dg_herm _).eq, mul_assoc, mul_assoc, ← mul_assoc (dg _) (dg _),
    dg_idem]

lemma wmat_psd (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL)) :
    (wmat Z O0 L).PosSemidef := by
  rw [wmat_eq]
  exact posSemidef_sum _ (fun i _ => posSemidef_conjTranspose_mul_self _)

lemma wmat_re (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL)) (φ : Bits γ → ℂ) :
    (star φ ⬝ᵥ (wmat Z O0 L *ᵥ φ)).re =
      ∑ i : Fin L.length, normSq (res (zg Z L[i]) (circMat O0 (L.take i) *ᵥ φ)) := by
  rw [wmat_eq, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mulVec_mulVec, ip_adj, conjTranspose_conjTranspose, re_ip_self, wterm, ← mulVec_mulVec,
    dg_mulVec]

lemma wmat_mem {S : γ → Prop} (O0 : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : On S L) : wmat Z O0 L ∈ alg inL outL S := by
  refine sum_mem (fun i _ => mul_mem (mul_mem (circH_mem O0 _ (h.take i)) ?_)
    (circ_mem O0 _ (h.take i)))
  have hg := h L[i] (List.getElem_mem _)
  refine dg_mem _ (fun f f' hf => ?_)
  revert hg
  generalize L[i] = g
  intro hg
  cases g with
  | one c U => exact Iff.rfl
  | two c₁ c₂ U => exact Iff.rfl
  | query k inp out =>
    have : f ∘ inp = f' ∘ inp := funext (fun j => hf _ (hg.2 _ (Or.inl ⟨j, rfl⟩)))
    show Z k (f ∘ inp) ↔ Z k (f' ∘ inp)
    rw [this]

/-- The hybrid bound: two oracles agreeing outside `Z`. -/
lemma bbbv (O O0 : OracleAssign κ inL outL) (hO : ∀ k q, ¬ Z k q → O k q = O0 k q)
    (L : List (Gate γ κ inL outL)) (hL : ∀ g ∈ L, g.WellFormed) (φ : Bits γ → ℂ) :
    nv (circMat O L *ᵥ φ - circMat O0 L *ᵥ φ) ≤
      2 * Real.sqrt (L.length * (star φ ⬝ᵥ (wmat Z O0 L *ᵥ φ)).re) := by
  rw [circMat_mulVec, circMat_mulVec]
  have h := hybrid (fun g : Gate γ κ inL outL => g.mat O) (fun g => g.mat O0) L
    (fun g hg => Dev.Q713BCore.gate_iso O g (hL g hg)) φ
    (fun i => 2 * nv (res (zg Z L[i]) (circMat O0 (L.take i) *ᵥ φ))) (fun i => by
      rw [← circMat_mulVec]
      have hg := hL L[i] (List.getElem_mem _)
      revert hg
      generalize circMat O0 (L.take i) *ᵥ φ = χ
      generalize L[i] = g
      intro hg
      have triv : g.mat O = g.mat O0 → nv (g.mat O *ᵥ χ - g.mat O0 *ᵥ χ) ≤
          2 * nv (res (zg Z g) χ) := by
        intro e
        rw [e, sub_self, nv_zero]
        exact mul_nonneg zero_le_two (nv_nonneg _)
      cases g with
      | one c U => exact triv rfl
      | two c₁ c₂ U => exact triv rfl
      | query k inp out =>
        classical
        refine le_trans (Dev.Q713BCore.query_diff (O k) (O0 k) inp out hg (Z k) (hO k) χ)
          (le_of_eq ?_)
        congr)
  refine le_trans h ?_
  rw [← Finset.mul_sum, wmat_re]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine Real.le_sqrt_of_sq_le ?_
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L.length)))
    (f := fun i => nv (res (zg Z L[i]) (circMat O0 (L.take i) *ᵥ φ)))
  simp only [Finset.card_univ, Fintype.card_fin, nv_sq] at cs
  exact cs

/-! ### Simulating the stage oracles by the membership oracle -/

lemma stage_bits (z : Bits (Fin 1)) (X : Prop) [Decidable X] (j : Fin 2) {p0 p1 : Prop}
    [Decidable p0] [Decidable p1] (h0 : p0 ↔ (0 : Fin 2) = j) (h1 : p1 ↔ (1 : Fin 2) = j) :
    (if z 0 = 1 then (if p0 then (if X then (1 : ZMod 2) else 0) else 0) else 0) +
      ((if p1 then 1 else 0) + (if p1 then (if X then (1 : ZMod 2) else 0) else 0)) =
    encOpt (if X then some z else none) j := by
  simp only [h0, h1]
  have hz01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have two0 : (1 : ZMod 2) + 1 = 0 := by decide
  have e0 : ∀ i : Fin 1, z i = z 0 := fun i => by rw [Subsingleton.elim i 0]
  fin_cases j <;> by_cases h : X <;> rcases hz01 (z 0) with hz | hz <;>
    simp [encOpt, h, hz, two0, e0]

section Compile

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {d m1 : ℕ}
  (σ : V → V') (s : V')

noncomputable def stQ (inp : Fin d → V) : Gate V' GOrc (gInLen d) (gOutLen 0 0) :=
  .query .memT (fun j => σ (inp j)) (fun _ : Fin 1 => s)

def stOps (z : ZMod 2) (y : Fin 2 → V) : List (Option V' × V') :=
  (if z = 1 then [(some s, σ (y 0))] else []) ++ [(none, σ (y 1)), (some s, σ (y 1))]

/-- The replacement of one gate: the stage-0 oracle with value `o0`, the stage-1 oracle blank. -/
noncomputable def comp (o0 : Option (Bits (Fin 1))) :
    Gate V GOrc (gInLen d) (gOutLen 1 m1) → List (Gate V' GOrc (gInLen d) (gOutLen 0 0))
  | .one c U => [.one (σ c) U]
  | .two c₁ c₂ U => [.two (σ c₁) (σ c₂) U]
  | .query .memT inp out => [.query .memT (fun j => σ (inp j)) (fun j : Fin 1 => σ (out j))]
  | .query .memS inp out => [.query .memS (fun j => σ (inp j)) (fun j : Fin 1 => σ (out j))]
  | .query .stage1 inp out => [notG (σ (out (Fin.last m1)))]
  | .query .stage0 inp out =>
      match o0 with
      | none => [notG (σ (out (Fin.last 1)))]
      | some z => stQ σ s inp ::
          ((stOps σ s (z 0) (fun j : Fin 2 => out j)).map opG ++ [stQ σ s inp])

def emb (φ : Bits V → ℂ) : Bits V' → ℂ := fun f => φ (f ∘ σ) * (if f s = 0 then 1 else 0)

variable (hσ : Function.Injective σ) (hs : ∀ v, σ v ≠ s)

omit [Fintype V] [Fintype V'] [DecidableEq V] in
include hσ in
lemma comp_wf (o0 : Option (Bits (Fin 1))) (g : Gate V GOrc (gInLen d) (gOutLen 1 m1))
    (hg : g.WellFormed) (hs : ∀ v, σ v ≠ s) :
    ∀ h ∈ comp σ s o0 g, h.WellFormed ∧
      ∀ o, h.Queries o → o = GOrc.memT ∨ o = GOrc.memS := by
  have inj : ∀ {a c : ℕ} (inp : Fin a → V) (out : Fin c → V),
      Function.Injective (Sum.elim inp out) →
      Function.Injective (Sum.elim (fun j => σ (inp j)) (fun j => σ (out j))) := by
    intro a c inp out h
    have e : Sum.elim (fun j => σ (inp j)) (fun j => σ (out j)) = σ ∘ Sum.elim inp out := by
      funext x; cases x <;> rfl
    rw [e]
    exact hσ.comp h
  have nq : ∀ c : V', (notG c : Gate V' GOrc (gInLen d) (gOutLen 0 0)).WellFormed ∧
      ∀ o, (notG c : Gate V' GOrc (gInLen d) (gOutLen 0 0)).Queries o →
        o = GOrc.memT ∨ o = GOrc.memS := fun c => ⟨trivial, fun _ h => h.elim⟩
  intro h hh
  cases g with
  | one c U =>
    rw [List.mem_singleton.1 hh]
    exact ⟨trivial, fun _ h => h.elim⟩
  | two c₁ c₂ U =>
    rw [List.mem_singleton.1 hh]
    exact ⟨fun e => hg (hσ e), fun _ h => h.elim⟩
  | query k inp out =>
    cases k with
    | memT =>
      rw [List.mem_singleton.1 hh]
      exact ⟨inj _ _ hg, fun _ h => Or.inl (Eq.symm h)⟩
    | memS =>
      rw [List.mem_singleton.1 hh]
      exact ⟨inj _ _ hg, fun _ h => Or.inr (Eq.symm h)⟩
    | stage1 =>
      rw [List.mem_singleton.1 hh]
      exact nq _
    | stage0 =>
      cases o0 with
      | none =>
        rw [List.mem_singleton.1 hh]
        exact nq _
      | some z =>
        have q : (stQ σ s inp : Gate V' GOrc (gInLen d) (gOutLen 0 0)).WellFormed ∧
            ∀ o, (stQ σ s inp : Gate V' GOrc (gInLen d) (gOutLen 0 0)).Queries o →
              o = GOrc.memT ∨ o = GOrc.memS := by
          refine ⟨?_, fun _ h => Or.inl (Eq.symm h)⟩
          refine Function.Injective.sumElim (f := fun j => σ (inp j)) (fun x y e => ?_)
            (fun x y _ => Subsingleton.elim (α := Fin 1) x y) (fun x y => hs _)
          have := @hg (Sum.inl x) (Sum.inl y) (hσ e)
          exact Sum.inl_injective this
        have hh' : h = stQ σ s inp ∨ (∃ o ∈ stOps σ s (z 0) (fun j : Fin 2 => out j),
            opG o = h) ∨ h = stQ σ s inp := by
          rcases List.mem_cons.1 hh with h1 | h1
          · exact Or.inl h1
          rcases List.mem_append.1 h1 with h2 | h2
          · exact Or.inr (Or.inl (List.mem_map.1 h2))
          · exact Or.inr (Or.inr (List.mem_singleton.1 h2))
        rcases hh' with rfl | ⟨o, ho, rfl⟩ | rfl
        · exact q
        · have : (∀ c, o.1 = some c → c = s) ∧ ∃ j : Fin 2, o.2 = σ (out j) := by
            unfold stOps at ho
            rcases List.mem_append.1 ho with ho | ho
            · split_ifs at ho
              · rw [List.mem_singleton.1 ho]
                exact ⟨fun c hc => (Option.some.inj hc).symm, 0, rfl⟩
              · exact absurd ho List.not_mem_nil
            · rcases List.mem_cons.1 ho with rfl | ho
              · exact ⟨fun c hc => (Option.some_ne_none c hc.symm).elim, 1, rfl⟩
              · rw [List.mem_singleton.1 ho]
                exact ⟨fun c hc => (Option.some.inj hc).symm, 1, rfl⟩
          obtain ⟨hc, j, hj⟩ := this
          obtain ⟨c, t⟩ := o
          cases c with
          | none => exact nq _
          | some c =>
            refine ⟨?_, fun _ h => h.elim⟩
            show c ≠ t
            rw [hc c rfl]
            simp only at hj
            rw [hj]
            exact (hs _).symm
        · exact q

include hσ hs in
lemma comp_sem (O : OracleAssign GOrc (gInLen d) (gOutLen 1 m1))
    (O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0))
    (hT : O' .memT = O .memT) (hS : O' .memS = O .memS) (o0 : Option (Bits (Fin 1)))
    (χ : Bits (Fin d) → Prop) [DecidablePred χ]
    (hχ : ∀ q, O .memT q = fun _ => if χ q then 1 else 0)
    (h0 : ∀ q, O .stage0 q = encOpt (if χ q then o0 else none))
    (h1 : ∀ q, O .stage1 q = encOpt none)
    (g : Gate V GOrc (gInLen d) (gOutLen 1 m1)) (hg : g.WellFormed) (φ : Bits V → ℂ) :
    circMat O' (comp σ s o0 g) *ᵥ emb σ s φ = emb σ s (g.mat O *ᵥ φ) := by
  have one : ∀ h : Gate V' GOrc (gInLen d) (gOutLen 0 0), circMat O' [h] = h.mat O' := by
    intro h
    rw [circ_cons, circMat_nil', one_mul]
  have liftcase : ∀ M : Matrix (Bits V) (Bits V) ℂ,
      lift σ M *ᵥ emb σ s φ = emb σ s (M *ᵥ φ) := by
    intro M
    refine lift_tensor hσ M φ (fun f => if f s = 0 then 1 else 0) (fun f f' h => ?_)
    simp only [h s (fun v => hs v)]
  have blank : ∀ {c : ℕ} (inp : Fin d → V) (out : Fin (c + 1) → V)
      (h : Bits (Fin d) → Bits (Fin (c + 1))) (_ : ∀ q, h q = encOpt none)
      (_ : Function.Injective (Sum.elim inp out)),
      (notG (σ (out (Fin.last c))) : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' *ᵥ emb σ s φ =
        emb σ s (queryMat h inp out *ᵥ φ) := by
    intro c inp out h hh hw
    have hout : Function.Injective out := fun x y e => by
      have := @hw (Sum.inr x) (Sum.inr y) e
      exact Sum.inr_injective this
    rw [not_apply, queryMat_mulVec _ _ _ hw]
    funext f
    unfold emb
    have e1 : (if s = σ (out (Fin.last c)) then (1 : ZMod 2) else 0) = 0 :=
      if_neg (fun e => hs _ e.symm)
    have e2 : (fun w => f w + if w = σ (out (Fin.last c)) then 1 else 0) ∘ σ =
        tau h inp out (f ∘ σ) := by
      funext v
      show f (σ v) + (if σ v = σ (out (Fin.last c)) then 1 else 0) = _
      by_cases hv : ∃ j, out j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [tau_out h inp out hout, hh]
        congr 1
        simp only [hσ.eq_iff, hout.eq_iff, encOpt]
        by_cases hj : j = Fin.last c
        · subst hj
          rw [if_pos rfl, if_neg (by simp)]
        · rw [if_neg hj, if_pos (Fin.val_lt_last hj)]
      · rw [tau_off h inp out _ _ (fun j hj => hv ⟨j, hj⟩),
          if_neg (fun e => hv ⟨_, (hσ e).symm⟩), add_zero]
        rfl
    show φ ((fun w => f w + if w = σ (out (Fin.last c)) then 1 else 0) ∘ σ) *
      (if f s + (if s = σ (out (Fin.last c)) then 1 else 0) = 0 then 1 else 0) = _
    rw [e1, add_zero, e2]
  cases g with
  | one c U =>
    show circMat O' [_] *ᵥ _ = _
    rw [one]
    have e : (Gate.one (σ c) U : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' =
        lift σ ((Gate.one c U : Gate V GOrc (gInLen d) (gOutLen 1 m1)).mat O) :=
      gate_map_mat hσ O (Gate.one c U : Gate V GOrc (gInLen d) (gOutLen 1 m1))
    rw [e, liftcase]
  | two c₁ c₂ U =>
    show circMat O' [_] *ᵥ _ = _
    rw [one]
    have e : (Gate.two (σ c₁) (σ c₂) U : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' =
        lift σ ((Gate.two c₁ c₂ U : Gate V GOrc (gInLen d) (gOutLen 1 m1)).mat O) :=
      gate_map_mat hσ O (Gate.two c₁ c₂ U : Gate V GOrc (gInLen d) (gOutLen 1 m1))
    rw [e, liftcase]
  | query k inp out =>
    cases k with
    | memT =>
      show circMat O' [_] *ᵥ _ = _
      rw [one]
      have e : (Gate.query .memT (fun j => σ (inp j)) (fun j : Fin 1 => σ (out j)) :
            Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' =
          lift σ ((Gate.query .memT inp out : Gate V GOrc (gInLen d) (gOutLen 1 m1)).mat O) := by
        show queryMat (O' .memT) (σ ∘ inp) (σ ∘ _) = lift σ (queryMat (O .memT) inp out)
        rw [hT, lift_queryMat hσ]
        rfl
      rw [e, liftcase]
    | memS =>
      show circMat O' [_] *ᵥ _ = _
      rw [one]
      have e : (Gate.query .memS (fun j => σ (inp j)) (fun j : Fin 1 => σ (out j)) :
            Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' =
          lift σ ((Gate.query .memS inp out : Gate V GOrc (gInLen d) (gOutLen 1 m1)).mat O) := by
        show queryMat (O' .memS) (σ ∘ inp) (σ ∘ _) = lift σ (queryMat (O .memS) inp out)
        rw [hS, lift_queryMat hσ]
        rfl
      rw [e, liftcase]
    | stage1 =>
      show circMat O' [_] *ᵥ _ = _
      rw [one]
      exact blank (c := m1) inp out (O .stage1) h1 hg
    | stage0 =>
      cases o0 with
      | none =>
        show circMat O' [_] *ᵥ _ = _
        rw [one]
        exact blank (c := 1) inp out (O .stage0) (fun q => by rw [h0]; congr 1; split_ifs <;> rfl) hg
      | some z =>
        have hw : Function.Injective (Sum.elim inp (fun j : Fin 2 => out j)) := hg
        have hout : Function.Injective (fun j : Fin 2 => out j) := fun x y e => by
          have := @hw (Sum.inr x) (Sum.inr y) e
          exact Sum.inr_injective this
        have hinp : Function.Injective inp := fun x y e => by
          have := @hw (Sum.inl x) (Sum.inl y) e
          exact Sum.inl_injective this
        set y : Fin 2 → V := fun j => out j with hy
        have hqw : Function.Injective (Sum.elim (fun j => σ (inp j)) (fun _ : Fin 1 => s)) :=
          Function.Injective.sumElim (fun a b e => hinp (hσ e))
            (fun a b _ => Subsingleton.elim a b) (fun a b => hs _)
        have hQ : ∀ ψ : Bits V' → ℂ,
            (stQ σ s inp : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' *ᵥ ψ =
              fun f => ψ (fun w => f w + if w = s then
                (if χ (fun j => f (σ (inp j))) then 1 else 0) else 0) := by
          intro ψ
          show queryMat (O' .memT) (fun j => σ (inp j)) (fun _ : Fin 1 => s) *ᵥ ψ = _
          have hf : O' .memT = fun q => fun _ => if χ q then 1 else 0 := by
            rw [hT]; funext q; exact hχ q
          rw [hf]
          refine (queryMat_mulVec (c := 1) (fun q => fun _ => if χ q then (1 : ZMod 2) else 0)
            (fun j => σ (inp j)) (fun _ : Fin 1 => s) hqw ψ).trans ?_
          funext f
          congr 1
          funext w
          unfold tau
          rw [Pi.add_apply, Fin.sum_univ_one]
          by_cases hws : w = s
          · rw [if_pos hws.symm, if_pos hws]
            rfl
          · rw [if_neg (Ne.symm hws), if_neg hws]
        have hv : ∀ o ∈ stOps σ s (z 0) y, ∀ o' ∈ stOps σ s (z 0) y, ∀ c, o.1 = some c →
            c ≠ o'.2 := by
          intro o ho o' ho' c hc
          have t : ∀ o ∈ stOps σ s (z 0) y, (∀ c, o.1 = some c → c = s) ∧ ∃ v, o.2 = σ v := by
            intro o ho
            unfold stOps at ho
            rcases List.mem_append.1 ho with ho | ho
            · split_ifs at ho
              · rw [List.mem_singleton.1 ho]
                exact ⟨fun c hc => (Option.some.inj hc).symm, _, rfl⟩
              · exact absurd ho List.not_mem_nil
            · rcases List.mem_cons.1 ho with rfl | ho
              · exact ⟨fun c hc => (Option.some_ne_none c hc.symm).elim, _, rfl⟩
              · rw [List.mem_singleton.1 ho]
                exact ⟨fun c hc => (Option.some.inj hc).symm, _, rfl⟩
          obtain ⟨v, hv⟩ := (t o' ho').2
          rw [(t o ho).1 c hc, hv]
          exact (hs v).symm
        have step : circMat O' (comp σ s (some z)
              (Gate.query .stage0 inp out : Gate V GOrc (gInLen d) (gOutLen 1 m1))) =
            (stQ σ s inp : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O' *
              (circMat O' ((stOps σ s (z 0) y).map opG) *
                (stQ σ s inp : Gate V' GOrc (gInLen d) (gOutLen 0 0)).mat O') := by
          show circMat O' (stQ σ s inp :: ((stOps σ s (z 0) y).map opG ++ [stQ σ s inp])) = _
          rw [circ_cons, QubitTracking.Dev.Q713D.circMat_append, one, mul_assoc]
        rw [step, ← mulVec_mulVec, ← mulVec_mulVec, hQ, ops_apply O' _ hv, hQ]
        have hm : (Gate.query .stage0 inp out : Gate V GOrc (gInLen d) (gOutLen 1 m1)).mat O *ᵥ φ =
            fun f => φ (tau (O .stage0) inp out f) :=
          queryMat_mulVec (O .stage0) inp out hg φ
        rw [hm]
        funext f
        set c : ZMod 2 := if χ (fun j => f (σ (inp j))) then 1 else 0 with hc
        set f1 : Bits V' := fun w => f w + if w = s then c else 0 with hf1
        set δ : Bits V' := fun w => ((stOps σ s (z 0) y).map fun o =>
          if o.2 = w then opV o f1 else 0).sum with hδ
        set f2 : Bits V' := fun w => f1 w + δ w with hf2
        have hδs : δ s = 0 := by
          refine List.sum_eq_zero (fun x hx => ?_)
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
          rw [if_neg]
          unfold stOps at ho
          rcases List.mem_append.1 ho with ho | ho
          · split_ifs at ho
            · rw [List.mem_singleton.1 ho]; exact hs _
            · exact absurd ho List.not_mem_nil
          · rcases List.mem_cons.1 ho with rfl | ho
            · exact hs _
            · rw [List.mem_singleton.1 ho]; exact hs _
        have hinpf : (fun j => f2 (σ (inp j))) = fun j => f (σ (inp j)) := by
          funext j
          have d0 : δ (σ (inp j)) = 0 := by
            refine List.sum_eq_zero (fun x hx => ?_)
            obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
            rw [if_neg]
            have ne : ∀ k : Fin 2, σ (y k) ≠ σ (inp j) := fun k e => by
              have := @hw (Sum.inr k) (Sum.inl j) (hσ e)
              simp at this
            unfold stOps at ho
            rcases List.mem_append.1 ho with ho | ho
            · split_ifs at ho
              · rw [List.mem_singleton.1 ho]; exact ne _
              · exact absurd ho List.not_mem_nil
            · rcases List.mem_cons.1 ho with rfl | ho
              · exact ne _
              · rw [List.mem_singleton.1 ho]; exact ne _
          show f (σ (inp j)) + (if σ (inp j) = s then c else 0) + δ (σ (inp j)) = _
          rw [d0, if_neg (hs _), add_zero, add_zero]
        show emb σ s φ (fun w => f2 w + if w = s then
          (if χ (fun j => f2 (σ (inp j))) then 1 else 0) else 0) =
          emb σ s (fun f => φ (tau (O .stage0) inp out f)) f
        rw [hinpf, ← hc]
        have f3 : (fun w => f2 w + if w = s then c else 0) = fun w => f w + δ w := by
          funext w
          show f w + (if w = s then c else 0) + δ w + (if w = s then c else 0) = f w + δ w
          have z2 : ∀ a b e : ZMod 2, a + b + e + b = a + e := by decide
          exact z2 _ _ _
        rw [f3]
        unfold emb
        have e3 : (f s + δ s) = f s := by rw [hδs, add_zero]
        show φ ((fun w => f w + δ w) ∘ σ) * (if f s + δ s = 0 then 1 else 0) = _
        rw [e3]
        by_cases hfs : f s = 0
        swap
        · rw [if_neg hfs, mul_zero, mul_zero]
        congr 2
        funext v
        have f1s : f1 s = c := by
          show f s + (if s = s then c else 0) = c
          rw [if_pos rfl, hfs, zero_add]
        have hδv : δ (σ v) = ((if z 0 = 1 then (if σ (y 0) = σ v then c else 0) else 0) +
            ((if σ (y 1) = σ v then 1 else 0) + (if σ (y 1) = σ v then c else 0))) := by
          show ((stOps σ s (z 0) y).map fun o => if o.2 = σ v then opV o f1 else 0).sum = _
          unfold stOps
          rw [List.map_append, List.sum_append]
          congr 1
          · split_ifs with hz h
            · simp [opV, f1s, h]
            · simp [h]
            · simp
          · simp [opV, f1s]
        show f (σ v) + δ (σ v) = tau (O .stage0) inp out (f ∘ σ) v
        have hq : (f ∘ σ) ∘ inp = fun j => f (σ (inp j)) := rfl
        by_cases hv' : ∃ j, out j = v
        swap
        · have n0 : ∀ k : Fin 2, σ (y k) ≠ σ v := fun k e => hv' ⟨k, hσ e⟩
          rw [hδv, tau_off _ _ _ _ _ (fun j hj => hv' ⟨j, hj⟩), if_neg (n0 0), if_neg (n0 1),
            if_neg (n0 1)]
          simp
        obtain ⟨j, rfl⟩ := hv'
        have houtO : Function.Injective out := hout
        rw [tau_out _ inp out houtO, hq, h0]
        show f (σ (out j)) + δ (σ (out j)) = f (σ (out j)) + _
        congr 1
        rw [hδv]
        have key : ∀ k : Fin 2, (σ (y k) = σ (out j)) ↔ (show Fin 2 from k) = (show Fin 2 from j) :=
          fun k => ⟨fun e => hout (hσ e), fun e => by rw [show y k = out j from congrArg y e]⟩
        rw [hc]
        exact stage_bits z (χ fun j => f (σ (inp j))) (show Fin 2 from j) (key 0) (key 1)

end Compile

end QubitTracking.Dev.Q713J
end

section
/-! Claim 6.19 from direct-product hardness, III: one adversary. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713J

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore
  QubitTracking.Dev.Q713I

/-! ### Samples and oracles -/

abbrev K0 (ne n : ℕ) : Type :=
  GL (Fin (n + ne + n)) (ZMod 2) × Bits (Fin n) × Bits (Fin n) × ZMod 2 × ZMod 2

def mkK {ne n m0 m1 : ℕ} (k : K0 ne n) (b : Bits (Fin m0)) (c : Bits (Fin m1)) :
    GSample ne n m0 m1 :=
  (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, b, c)

def vb (z : ZMod 2) : Bits (Fin 1) := fun _ => z

def C0 {ne n : ℕ} (k : K0 ne n) (q : Bits (Fin (n + ne + n))) : Prop :=
  cosetMem k.1 k.2.1 k.2.2.1 0 q

def C1 {ne n : ℕ} (k : K0 ne n) (q : Bits (Fin (n + ne + n))) : Prop :=
  cosetMem k.1 k.2.1 k.2.2.1 1 q

open Classical in
noncomputable def orcX {ne n m1 : ℕ} (k : K0 ne n) (o0 : Option (Bits (Fin 1)))
    (o1 : Option (Bits (Fin m1))) :
    OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1) :=
  fun o => match o with
    | .memT => gOrc .search (mkK k (0 : Bits (Fin 1)) (0 : Bits (Fin m1))) .memT
    | .memS => gOrc .search (mkK k (0 : Bits (Fin 1)) (0 : Bits (Fin m1))) .memS
    | .stage0 => fun z => encOpt (if C0 k z then o0 else none)
    | .stage1 => fun z => encOpt (if C1 k z then o1 else none)

lemma gOrc_eq {ne n m1 : ℕ} (k : K0 ne n) (b : Bits (Fin 1)) (c : Bits (Fin m1)) :
    gOrc .search (mkK k b c) = orcX k (some b) (some c) := by
  funext o
  cases o
  · rfl
  · rfl
  · funext z
    unfold gOrc orcX C0
    congr
  · funext z
    unfold gOrc orcX C1
    congr

lemma circ_congr {γ κ : Type} [Fintype γ] [DecidableEq γ] {inL outL : κ → ℕ}
    (O O' : OracleAssign κ inL outL) (L : List (Gate γ κ inL outL))
    (h : ∀ g ∈ L, ∀ k, g.Queries k → O k = O' k) : circMat O L = circMat O' L := by
  induction L with
  | nil => rw [circMat_nil', circMat_nil']
  | cons g L ih =>
    rw [circ_cons, circ_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    congr 1
    have hg := h g List.mem_cons_self
    cases g with
    | one c U => rfl
    | two c₁ c₂ U => rfl
    | query k inp out =>
      show queryMat (O k) inp out = queryMat (O' k) inp out
      rw [hg k rfl]

lemma map_map' {α β δ κ : Type} {inL outL : κ → ℕ} (f : α → β) (g : β → δ)
    (x : Gate α κ inL outL) : (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

lemma listMap_map' {α β δ κ : Type} {inL outL : κ → ℕ} (f : α → β) (g : β → δ)
    (L : List (Gate α κ inL outL)) :
    (L.map (Gate.map f)).map (Gate.map g) = L.map (Gate.map (g ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => map_map' f g x)

/-! ### `‖YXψ‖²` for commuting families -/

lemma normSq_two {β : Type} [Fintype β] [DecidableEq β] (X Y : Matrix β β ℂ)
    (h : Commute (Yᴴ * Y) X) (ψ : β → ℂ) :
    (star ψ ⬝ᵥ (((Xᴴ * X) * (Yᴴ * Y)) *ᵥ ψ)).re = normSq (Y *ᵥ (X *ᵥ ψ)) := by
  have e : (Xᴴ * X) * (Yᴴ * Y) = (Y * X)ᴴ * (Y * X) := by
    rw [conjTranspose_mul, mul_assoc, ← h.eq]
    simp only [mul_assoc]
  rw [e, ← mulVec_mulVec, ip_adj, conjTranspose_conjTranspose, re_ip_self, mulVec_mulVec]

/-! ### The circuits of one adversary -/

section Adv

variable {ne n m1 : ℕ} (A : MSAdv ne n 1 m1)

abbrev W' : Type := A.W ⊕ (Fin 1 ⊕ Fin m1)

abbrev Γ : Type := Fin ne ⊕ W' A

abbrev ρ : Fin ne ⊕ A.W → Γ A := Sum.map id Sum.inl

def emb0 (φ : Bits (Fin ne ⊕ A.W) → ℂ) : Bits (Γ A) → ℂ :=
  fun f => φ (f ∘ ρ A) * (if ∀ x : Fin 1 ⊕ Fin m1, f (.inr (.inr x)) = 0 then 1 else 0)

def LW : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :=
  A.g0L.map (Gate.map Sum.inl)

def RW : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :=
  (A.g0R ++ A.g2M 1 ++ A.g1R).map (Gate.map Sum.inl)

def UL : List (Gate (Γ A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :=
  (LW A).map (Gate.map Sum.inr)

def UR : List (Gate (Γ A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :=
  (RW A).map (Gate.map Sum.inr)

def wLW : Fin 1 → W' A := fun j => .inl (A.b0L j)
def aLW : Fin 1 → W' A := fun j => .inr (.inl j)
def wRW : Fin m1 → W' A := fun j => .inl (A.b1R j)
def aRW : Fin m1 → W' A := fun j => .inr (.inr j)

def wL : Fin 1 → Γ A := fun j => .inr (wLW A j)
def aL : Fin 1 → Γ A := fun j => .inr (aLW A j)
def wR : Fin m1 → Γ A := fun j => .inr (wRW A j)
def aR : Fin m1 → Γ A := fun j => .inr (aRW A j)

noncomputable def MLW := sideC (LW A) (wLW A) (aLW A)
noncomputable def MRW := sideC (RW A) (wRW A) (aRW A)
noncomputable def ML := sideC (UL A) (wL A) (aL A)
noncomputable def MR := sideC (UR A) (wR A) (aR A)

lemma sideC_map {α β κ : Type} {inL outL : κ → ℕ} {m : ℕ} (f : α → β)
    (U : List (Gate α κ inL outL)) (w a : Fin m → α) :
    (sideC U w a).map (Gate.map f) =
      sideC (U.map (Gate.map f)) (fun j => f (w j)) (fun j => f (a j)) := by
  unfold sideC copyC copyOps
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left (fun j _ => rfl)
  · simp only [← List.map_reverse, List.map_map]
    refine List.map_congr_left (fun g _ => ?_)
    cases g <;> rfl

lemma ML_eq : (MLW A).map (Gate.map Sum.inr) = ML A := sideC_map _ _ _ _
lemma MR_eq : (MRW A).map (Gate.map Sum.inr) = MR A := sideC_map _ _ _ _

lemma ML_len : (ML A).length = 2 * A.g0L.length + 1 := by
  unfold ML sideC copyC copyOps UL LW
  simp
  omega

lemma MR_len : (MR A).length =
    2 * (A.g0R.length + (A.g2M 1).length + A.g1R.length) + m1 := by
  unfold MR sideC copyC copyOps UR RW
  simp
  omega

/-! ### Wire sets -/

def SL : Γ A → Prop := fun i =>
  (∃ w ∈ A.wL ∪ A.wML, i = .inr (.inl w)) ∨ ∃ j : Fin 1, i = .inr (.inr (.inl j))

def SR : Γ A → Prop := fun i =>
  (∃ w ∈ A.wR ∪ A.wMR ∪ A.wM', i = .inr (.inl w)) ∨ ∃ j : Fin m1, i = .inr (.inr (.inr j))

variable {A} (hA : A.Valid .search)
include hA

lemma disj_LR (w : A.W) (h : w ∈ A.wL ∪ A.wML) : w ∉ A.wR ∪ A.wMR ∪ A.wM' := by
  obtain ⟨d1, d2, d3⟩ := hA.split0
  obtain ⟨s1, s2, s3, d4, d5, d6⟩ := hA.split1
  rw [Finset.mem_union] at h
  intro h'
  rw [Finset.mem_union, Finset.mem_union] at h'
  rcases h with h | h
  · rcases h' with (h' | h') | h'
    · exact Finset.disjoint_left.1 d2 h h'
    · exact Finset.disjoint_left.1 d1 h (s3 h')
    · exact Finset.disjoint_left.1 d1 h (s2 h')
  · rcases h' with (h' | h') | h'
    · exact Finset.disjoint_left.1 d3 (s1 h) h'
    · exact Finset.disjoint_left.1 d5 h h'
    · exact Finset.disjoint_left.1 d4 h h'

lemma disj_S (i : Γ A) (h : SL A i) : ¬ SR A i := by
  rintro (⟨w', hw', e'⟩ | ⟨j', e'⟩) <;> rcases h with ⟨w, hw, e⟩ | ⟨j, e⟩
  · rw [e] at e'
    have e'' := Sum.inl_injective (Sum.inr_injective e')
    rw [← e''] at hw'
    exact disj_LR hA w hw hw'
  · rw [e] at e'; cases e'
  · rw [e] at e'; cases e'
  · rw [e] at e'; cases e'

lemma wL1_sub : A.wL1 ⊆ (A.wL ∪ A.wML) ∪ A.wM'L := by
  intro w hw
  unfold MSAdv.wL1 at hw
  rcases Finset.mem_union.1 hw with h | h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
  · exact Finset.mem_union_right _ h

lemma wR1_sub : A.wR1 ⊆ A.wR ∪ A.wMR ∪ A.wM' := by
  intro w hw
  unfold MSAdv.wR1 at hw
  rcases Finset.mem_union.1 hw with h | h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
  · exact Finset.mem_union_right _ (hA.split2.2.1 h)

lemma disj_1 (w : A.W) (h : w ∈ A.wL1) : w ∉ A.wR1 := by
  intro h'
  rcases Finset.mem_union.1 (wL1_sub hA h) with h1 | h1
  · exact disj_LR hA w h1 (wR1_sub hA h')
  · have hM' : w ∈ A.wM' := hA.split2.1 h1
    unfold MSAdv.wR1 at h'
    rcases Finset.mem_union.1 h' with h2 | h2
    · have h2 := (Finset.mem_sdiff.1 h2).1
      rcases Finset.mem_union.1 h2 with h3 | h3
      · exact Finset.disjoint_left.1 hA.split0.2.2 (hA.split1.2.1 hM') h3
      · exact Finset.disjoint_left.1 hA.split1.2.2.2.2.2 hM' h3
    · exact Finset.disjoint_left.1 hA.split2.2.2 h1 h2

lemma b0L_not (j : Fin 1) : A.b0L j ∉ A.wL1 := by
  intro h
  unfold MSAdv.wL1 at h
  rcases Finset.mem_union.1 h with h | h
  · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · have hM' : A.b0L j ∈ A.wM' := hA.split2.1 h
    exact disj_LR hA _ (hA.ans0.2.2.1 j) (Finset.mem_union_right _ hM')

lemma b1R_not (j : Fin m1) : A.b1R j ∉ A.wL1 := fun h => disj_1 hA _ h (hA.ans1.2.2.2 j)

omit hA in
lemma on_map {S : Γ A → Prop} (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
    (T : Finset A.W) (h : MSAdv.CircOn T L) (hS : ∀ w ∈ T, S (.inr (.inl w))) :
    On S ((L.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map Sum.inr)) := by
  intro g hg
  rw [listMap_map'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  obtain ⟨wf, ht⟩ := h g0 hg0
  have inj : Function.Injective (Sum.inr ∘ Sum.inl : A.W → Γ A) :=
    Sum.inr_injective.comp Sum.inl_injective
  refine ⟨?_, fun x hx => ?_⟩
  · cases g0 with
    | one c U => trivial
    | two c₁ c₂ U => exact fun e => wf (inj e)
    | query k inp out =>
      show Function.Injective (Sum.elim ((Sum.inr ∘ Sum.inl) ∘ inp) ((Sum.inr ∘ Sum.inl) ∘ out))
      rw [← Sum.comp_elim]
      exact inj.comp wf
  · have key : ∃ y, g0.Touches y ∧ x = .inr (.inl y) := by
      cases g0 with
      | one c U => exact ⟨c, rfl, hx⟩
      | two c₁ c₂ U =>
        rcases hx with h | h
        · exact ⟨c₁, Or.inl rfl, h⟩
        · exact ⟨c₂, Or.inr rfl, h⟩
      | query k inp out =>
        rcases hx with ⟨j, h⟩ | ⟨j, h⟩
        · exact ⟨inp j, Or.inl ⟨j, rfl⟩, h.symm⟩
        · exact ⟨out j, Or.inr ⟨j, rfl⟩, h.symm⟩
    obtain ⟨y, hy, rfl⟩ := key
    exact hS y (ht y hy)

lemma on_UL : On (SL A) (UL A) :=
  on_map A.g0L _ hA.c0L.1 (fun w hw => Or.inl ⟨w, hw, rfl⟩)

lemma on_RW : MSAdv.CircOn (A.wR ∪ A.wMR ∪ A.wM') (A.g0R ++ A.g2M 1 ++ A.g1R) := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  rcases List.mem_append.1 hg with hg | hg
  · exact ⟨(hA.c0R.1 g hg).1, fun w hw => Finset.mem_union_left _ ((hA.c0R.1 g hg).2 w hw)⟩
  · exact ⟨(hA.c2M 1 g hg).1, fun w hw => Finset.mem_union_right _ ((hA.c2M 1 g hg).2 w hw)⟩
  · exact ⟨(hA.c1R g hg).1, fun w hw => wR1_sub hA ((hA.c1R g hg).2 w hw)⟩

lemma on_UR : On (SR A) (UR A) :=
  on_map _ _ (on_RW hA) (fun w hw => Or.inl ⟨w, hw, rfl⟩)

lemma wL_S (j : Fin 1) : SL A (wL A j) := Or.inl ⟨_, hA.ans0.2.2.1 j, rfl⟩
omit hA in
lemma aL_S (j : Fin 1) : SL A (aL A j) := Or.inr ⟨j, rfl⟩
lemma wR_S (j : Fin m1) : SR A (wR A j) := Or.inl ⟨_, wR1_sub hA (hA.ans1.2.2.2 j), rfl⟩
omit hA in
lemma aR_S (j : Fin m1) : SR A (aR A j) := Or.inr ⟨j, rfl⟩

omit hA in
lemma hwaL : ∀ j k, wL A j ≠ aL A k := fun _ _ h => by
  simp [wL, aL, wLW, aLW] at h
omit hA in
lemma hwaR : ∀ j k, wR A j ≠ aR A k := fun _ _ h => by
  simp [wR, aR, wRW, aRW] at h
omit hA in
lemma haL : Function.Injective (aL A) := fun x y _ => Subsingleton.elim x y
omit hA in
lemma haR : Function.Injective (aR A) := fun x y h => by
  simpa [aR, aRW] using h

omit hA in
lemma not_touch_anc (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
    (x : Fin 1 ⊕ Fin m1) :
    ∀ g ∈ (L.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : _ → Γ A)),
      ¬ g.Touches (.inr (.inr x)) := by
  intro g hg h
  rw [listMap_map'] at hg
  obtain ⟨g0, _, rfl⟩ := List.mem_map.1 hg
  cases g0 with
  | one c U => cases h
  | two c₁ c₂ U => rcases h with h | h <;> cases h
  | query k inp out => rcases h with ⟨j, h⟩ | ⟨j, h⟩ <;> cases h

omit hA in
lemma haUL : ∀ g ∈ UL A, ∀ j, ¬ g.Touches (aL A j) := fun g hg j =>
  not_touch_anc A.g0L (.inl j) g hg
omit hA in
lemma haUR : ∀ g ∈ UR A, ∀ j, ¬ g.Touches (aR A j) := fun g hg j =>
  not_touch_anc _ (.inr j) g hg

lemma on_side {S : Γ A → Prop} {m : ℕ} (U : List (Gate (Γ A) GOrc (gInLen (n + ne + n))
    (gOutLen 1 m1))) (w a : Fin m → Γ A) (hU : On S U) (hw : ∀ j, S (w j)) (ha : ∀ j, S (a j))
    (hwa : ∀ j k, w j ≠ a k) : On S (sideC U w a) := by
  intro g hg
  unfold sideC at hg
  rcases List.mem_append.1 hg with hg | hg
  rcases List.mem_append.1 hg with hg | hg
  · exact hU g hg
  · unfold copyC copyOps at hg
    rw [List.map_map] at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
    refine ⟨hwa j j, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact hw j
    · exact ha j
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    have := hU g' (List.mem_reverse.1 hg')
    exact ⟨invG_wf _ this.1, by rw [invG_touches]; exact this.2⟩

lemma on_ML : On (SL A) (ML A) :=
  on_side hA _ _ _ (on_UL hA) (wL_S hA) aL_S hwaL

lemma on_MR : On (SR A) (MR A) :=
  on_side hA _ _ _ (on_UR hA) (wR_S hA) aR_S hwaR

/-! ### The weights and effects -/

omit hA

variable (A)

def ZLp : Bits (Γ A) → Prop := fun f => ∀ j, f (aL A j) = 0
def ZRp : Bits (Γ A) → Prop := fun f => ∀ j, f (aR A j) = 0

noncomputable instance : DecidablePred (ZLp A) := Classical.decPred _
noncomputable instance : DecidablePred (ZRp A) := Classical.decPred _

def zL (k : K0 ne n) : (o : GOrc) → Bits (Fin (gInLen (n + ne + n) o)) → Prop :=
  fun o q => o = .stage0 ∧ C0 k q

def zR (k : K0 ne n) : (o : GOrc) → Bits (Fin (gInLen (n + ne + n) o)) → Prop :=
  fun o q => o = .stage1 ∧ C1 k q

noncomputable def wl (k : K0 ne n) : Matrix (Bits (Γ A)) (Bits (Γ A)) ℂ :=
  wmat (zL k) (orcX k none none) (ML A)

noncomputable def wr (k : K0 ne n) (b : ZMod 2) : Matrix (Bits (Γ A)) (Bits (Γ A)) ℂ :=
  wmat (zR k) (orcX k (some (vb b)) none) (MR A)

noncomputable def WL (k : K0 ne n) : Matrix (Bits (Γ A)) (Bits (Γ A)) ℂ :=
  dg (ZLp A) * wl A k * dg (ZLp A)

noncomputable def WR (k : K0 ne n) : Matrix (Bits (Γ A)) (Bits (Γ A)) ℂ :=
  dg (ZRp A) * (∑ b, wr A k b) * dg (ZRp A)

noncomputable def PL (k : K0 ne n) (b : ZMod 2) :=
  effy (UL A) (wL A) (orcX (m1 := m1) k (some (vb b)) none) (vb b)
noncomputable def PL' (k : K0 ne n) (b : ZMod 2) :=
  effy (UL A) (wL A) (orcX (m1 := m1) k none none) (vb b)
noncomputable def QR (k : K0 ne n) (b : ZMod 2) (c : Bits (Fin m1)) :=
  effy (UR A) (wR A) (orcX k (some (vb b)) (some c)) c
noncomputable def QR' (k : K0 ne n) (b : ZMod 2) (c : Bits (Fin m1)) :=
  effy (UR A) (wR A) (orcX k (some (vb b)) none) c

noncomputable def phi (k : K0 ne n) (b' : ZMod 2) : Bits (Fin ne ⊕ A.W) → ℂ :=
  A.beforeSplit .search (mkK k (vb b') (0 : Bits (Fin m1)))

noncomputable def psiH (k : K0 ne n) (b' : ZMod 2) : Bits (Γ A) → ℂ := emb0 A (phi A k b')

noncomputable def del (k : K0 ne n) (b' : ZMod 2) : ℝ :=
  (star (psiH A k b') ⬝ᵥ ((WL A k * WR A k) *ᵥ psiH A k b')).re

variable {A}

omit hA in
lemma dg_dep_L : Dep (SL A) (ZLp A) := fun _ _ h =>
  forall_congr' (fun j => by rw [h _ (aL_S j)])
omit hA in
lemma dg_dep_R : Dep (SR A) (ZRp A) := fun _ _ h =>
  forall_congr' (fun j => by rw [h _ (aR_S j)])

include hA

lemma ZL_mem : dg (ZLp A) ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) :=
  dg_mem _ dg_dep_L
lemma ZR_mem : dg (ZRp A) ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) :=
  dg_mem _ dg_dep_R

lemma wl_mem (k : K0 ne n) : wl A k ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) :=
  wmat_mem _ _ _ (on_ML hA)
lemma wr_mem (k : K0 ne n) (b : ZMod 2) :
    wr A k b ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) :=
  wmat_mem _ _ _ (on_MR hA)

lemma WL_mem (k : K0 ne n) : WL A k ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) :=
  mul_mem (mul_mem (ZL_mem hA) (wl_mem hA k)) (ZL_mem hA)
lemma WR_mem (k : K0 ne n) : WR A k ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) :=
  mul_mem (mul_mem (ZR_mem hA) (sum_mem (fun b _ => wr_mem hA k b))) (ZR_mem hA)

lemma eff_mem_L {m : ℕ} {S : Γ A → Prop} (U : List (Gate (Γ A) GOrc (gInLen (n + ne + n))
    (gOutLen 1 m1))) (w : Fin m → Γ A) (hU : On S U) (hw : ∀ j, S (w j))
    (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) (y : Bits (Fin m)) :
    effy U w O y ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) S := by
  refine mul_mem (mul_mem (circH_mem O U hU) (dg_mem _ (fun f g h => ?_))) (circ_mem O U hU)
  have : f ∘ w = g ∘ w := funext (fun j => h _ (hw j))
  show f ∘ w = y ↔ g ∘ w = y
  rw [this]

lemma eff_eff {S : Γ A → Prop} {m : ℕ} (U : List (Gate (Γ A) GOrc (gInLen (n + ne + n))
    (gOutLen 1 m1))) (w : Fin m → Γ A) (hU : On S U)
    (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) (y : Bits (Fin m)) :
    Eff (effy U w O y) :=
  eff_of_proj (circ_unit O U (fun g hg => (hU g hg).1)) (dg_herm _) (dg_idem _)

lemma sum_effy {S : Γ A → Prop} {m : ℕ} (U : List (Gate (Γ A) GOrc (gInLen (n + ne + n))
    (gOutLen 1 m1))) (w : Fin m → Γ A) (hU : On S U)
    (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :
    ∑ y : Bits (Fin m), effy U w O y = 1 := by
  have h1 : ∑ y : Bits (Fin m), dg (fun f : Bits (Γ A) => f ∘ w = y) = 1 := by
    ext f g
    rw [Matrix.sum_apply]
    unfold dg
    by_cases h : f = g
    · subst h
      simp [Matrix.diagonal_apply_eq]
    · simp [h]
  unfold effy
  rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one,
    circ_unit O U (fun g hg => (hU g hg).1)]

omit hA in
lemma Z_stable {β : Type} [Fintype β] [DecidableEq β] (Z M : Matrix β β ℂ) (h : Commute Z M)
    (v : β → ℂ) (hv : Z *ᵥ v = v) : Z *ᵥ (M *ᵥ v) = M *ᵥ v := by
  rw [mulVec_mulVec, h.eq, ← mulVec_mulVec, hv]

omit hA in
lemma ZL_psi (k : K0 ne n) (b' : ZMod 2) : dg (ZLp A) *ᵥ psiH A k b' = psiH A k b' := by
  rw [dg_mulVec]
  funext f
  unfold res psiH emb0
  split_ifs with h h1 h1
  · rfl
  · rfl
  · exact absurd (fun j => h1 (.inl j)) h
  · simp

omit hA in
lemma ZR_psi (k : K0 ne n) (b' : ZMod 2) : dg (ZRp A) *ᵥ psiH A k b' = psiH A k b' := by
  rw [dg_mulVec]
  funext f
  unfold res psiH emb0
  split_ifs with h h1 h1
  · rfl
  · rfl
  · exact absurd (fun j => h1 (.inr j)) h
  · simp

omit hA in
lemma re_ZwZ {β : Type} [Fintype β] [DecidableEq β] (Z w : Matrix β β ℂ) (hZ : Z.IsHermitian)
    (v : β → ℂ) (hv : Z *ᵥ v = v) : star v ⬝ᵥ ((Z * w * Z) *ᵥ v) = star v ⬝ᵥ (w *ᵥ v) := by
  rw [← mulVec_mulVec, hv, ← mulVec_mulVec, ip_herm hZ, hv]

omit hA in
lemma commute_ZwZ {β : Type} [Fintype β] [DecidableEq β] (Z w : Matrix β β ℂ) (hZ : Z * Z = Z) :
    Commute (Z * w * Z) Z := by
  unfold Commute SemiconjBy
  rw [mul_assoc (Z * w), hZ]
  conv_rhs => rw [← mul_assoc, ← mul_assoc, hZ]

/-- The bound on one key. -/
lemma key_bound (hm1 : 1 ≤ m1) (τ : ℝ) (hτ : 0 < τ) (k : K0 ne n) (b' : ZMod 2)
    (hψ : normSq (psiH A k b') ≤ 1) :
    ∑ b : ZMod 2, ∑ c : Bits (Fin m1),
        (star (psiH A k b') ⬝ᵥ ((PL A k b * QR A k b c) *ᵥ psiH A k b')).re ≤
      2 * (Fintype.card (Bits (Fin m1)) : ℝ) *
        (normSq (psiH A k b') / 2 + 3 * (2 * Real.sqrt ((ML A).length * τ)) +
          3 * (2 * Real.sqrt ((MR A).length * τ)) + 3 * (Real.sqrt (del A k b') / τ)) := by
  set ψ := psiH A k b' with hψd
  have hC : 2 ≤ Fintype.card (Bits (Fin m1)) := by
    rw [Fintype.card_pi_const, ZMod.card]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m1 := Nat.pow_le_pow_right two_pos hm1
  have hZLH : (dg (ZLp A)).IsHermitian := dg_herm _
  have hZRH : (dg (ZRp A)).IsHermitian := dg_herm _
  have hwl : (wl A k).PosSemidef := wmat_psd _ _ _
  have hwr : ∀ b, (wr A k b).PosSemidef := fun b => wmat_psd _ _ _
  have hWL : (WL A k).PosSemidef := by
    have := hwl.conjTranspose_mul_mul_same (dg (ZLp A))
    rwa [hZLH.eq] at this
  have hWR : (WR A k).PosSemidef := by
    have := (posSemidef_sum Finset.univ (fun b _ => hwr b)).conjTranspose_mul_mul_same
      (dg (ZRp A))
    rwa [hZRH.eq] at this
  have hAB : Commute (WL A k) (WR A k) :=
    commute_alg (disj_S hA) (WL_mem hA k) (WR_mem hA k)
  obtain ⟨hsum, horth, hn, h3, hE1, hE2, hE3⟩ := decomp τ hτ _ _ hWL hWR hAB ψ hψ
  set ψ1 := (1 - thr τ (WL A k)) *ᵥ ψ with h1d
  set ψ2 := (thr τ (WL A k) * (1 - thr τ (WR A k))) *ᵥ ψ with h2d
  set ψ3 := (thr τ (WL A k) * thr τ (WR A k)) *ᵥ ψ with h3d
  have cZW : Commute (dg (ZLp A)) (WL A k) := (commute_ZwZ _ _ (dg_idem _)).symm
  have cZWR : Commute (dg (ZRp A)) (WR A k) := (commute_ZwZ _ _ (dg_idem _)).symm
  have cZRWL : Commute (dg (ZRp A)) (WL A k) :=
    (commute_alg (disj_S hA) (WL_mem hA k) (ZR_mem hA)).symm
  have z1 : dg (ZLp A) *ᵥ ψ1 = ψ1 := by
    refine Z_stable _ _ ?_ _ (ZL_psi k b')
    exact (Commute.one_right _).sub_right (thr_commute cZW.symm).symm
  have z2 : dg (ZRp A) *ᵥ ψ2 = ψ2 := by
    refine Z_stable _ _ ?_ _ (ZR_psi k b')
    exact (thr_commute cZRWL.symm).symm.mul_right
      ((Commute.one_right _).sub_right (thr_commute cZWR.symm).symm)
  have r1 : res (fun f : Bits (Γ A) => ∀ j, f (aL A j) = 0) ψ1 = ψ1 := by
    conv_rhs => rw [← z1, dg_mulVec]
    funext f
    unfold res ZLp
    congr
  have r2 : res (fun f : Bits (Γ A) => ∀ j, f (aR A j) = 0) ψ2 = ψ2 := by
    conv_rhs => rw [← z2, dg_mulVec]
    funext f
    unfold res ZRp
    congr
  have e1 : ∀ b, nv (PL A k b *ᵥ ψ1 - PL' A k b *ᵥ ψ1) ≤ 2 * Real.sqrt ((ML A).length * τ) := by
    intro b
    refine le_trans (effy_diff (UL A) (wL A) (aL A) hwaL haL (on_UL hA) haUL _ _ ψ1 r1 (vb b)) ?_
    have h := bbbv (zL k) (orcX (m1 := m1) k (some (vb b)) none) (orcX k none none) (by
      intro o q hq
      cases o
      · rfl
      · rfl
      · funext
        have : ¬ C0 k q := fun h => hq ⟨rfl, h⟩
        show encOpt _ _ = encOpt _ _
        rw [if_neg this, if_neg this]
      · rfl) (ML A) (fun g hg => (on_ML hA g hg).1) ψ1
    refine le_trans h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e := re_ZwZ _ (wl A k) hZLH ψ1 z1
    show (star ψ1 ⬝ᵥ (wl A k *ᵥ ψ1)).re ≤ τ
    rw [← e]
    exact hE1
  have e2 : ∀ b c, nv (QR A k b c *ᵥ ψ2 - QR' A k b c *ᵥ ψ2) ≤
      2 * Real.sqrt ((MR A).length * τ) := by
    intro b c
    refine le_trans (effy_diff (UR A) (wR A) (aR A) hwaR haR (on_UR hA) haUR _ _ ψ2 r2 c) ?_
    have h := bbbv (zR k) (orcX k (some (vb b)) (some c)) (orcX k (some (vb b)) none) (by
      intro o q hq
      cases o
      · rfl
      · rfl
      · rfl
      · funext
        have : ¬ C1 k q := fun h => hq ⟨rfl, h⟩
        show encOpt _ _ = encOpt _ _
        rw [if_neg this, if_neg this]) (MR A) (fun g hg => (on_MR hA g hg).1) ψ2
    refine le_trans h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e := re_ZwZ _ (∑ b, wr A k b) hZRH ψ2 z2
    have hle : (star ψ2 ⬝ᵥ (wr A k b *ᵥ ψ2)).re ≤
        (star ψ2 ⬝ᵥ ((∑ b, wr A k b) *ᵥ ψ2)).re := by
      rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.single_le_sum (f := fun b => (star ψ2 ⬝ᵥ (wr A k b *ᵥ ψ2)).re)
        (fun b _ => psd_re (hwr b) _) (Finset.mem_univ b)
    show (star ψ2 ⬝ᵥ (wr A k b *ᵥ ψ2)).re ≤ τ
    refine le_trans hle ?_
    rw [← e]
    exact hE2
  have n3 : nv ψ3 ≤ Real.sqrt (del A k b') / τ := by
    rw [le_div_iff₀ hτ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, nv_sq, mul_comm]
    exact hE3
  have hP : ∀ b, Eff (PL A k b) := fun b => eff_eff hA _ _ (on_UL hA) _ _
  have hP' : ∀ b, Eff (PL' A k b) := fun b => eff_eff hA _ _ (on_UL hA) _ _
  have hQ : ∀ b c, Eff (QR A k b c) := fun b c => eff_eff hA _ _ (on_UR hA) _ _
  have hQ' : ∀ b c, Eff (QR' A k b c) := fun b c => eff_eff hA _ _ (on_UR hA) _ _
  have mP : ∀ (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) (y : Bits (Fin 1)),
      effy (UL A) (wL A) O y ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) :=
    fun O y => eff_mem_L hA _ _ (on_UL hA) (wL_S hA) O y
  have mQ : ∀ (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) (y : Bits (Fin m1)),
      effy (UR A) (wR A) O y ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) :=
    fun O y => eff_mem_L hA _ _ (on_UR hA) (wR_S hA) O y
  have sP : ∑ b, PL' A k b = 1 := by
    have h := sum_effy hA (UL A) (wL A) (on_UL hA) (orcX (m1 := m1) k none none)
    rw [← h]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm _ _ (fun _ => rfl)
  have sQ : ∀ b, ∑ c, QR' A k b c = 1 := fun b =>
    sum_effy hA (UR A) (wR A) (on_UR hA) _
  have h := joint hC (PL A k) (PL' A k) (QR A k) (QR' A k) hP hP' hQ hQ'
    (fun b b' c => commute_alg (disj_S hA) (mP _ _) (mQ _ _))
    (fun b b' c => commute_alg (disj_S hA) (mP _ _) (mQ _ _))
    (fun b b' c => commute_alg (disj_S hA) (mP _ _) (mQ _ _))
    (fun b b' c => commute_alg (disj_S hA) (mP _ _) (mQ _ _))
    sP sQ ψ1 ψ2 ψ3 _ _ (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) e1 e2 horth
    (by rw [hsum]; exact hn) (by rw [hsum]; exact hψ) (le_trans h3 hψ)
  rw [hsum] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  linarith

/-! ### The claim's summand -/

omit hA in
lemma emb0_circ (O : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
    (φ : Bits (Fin ne ⊕ A.W) → ℂ) :
    circMat O ((L.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map Sum.inr)) *ᵥ emb0 A φ =
      emb0 A (A.gmat O L *ᵥ φ) := by
  have hρ : Function.Injective (ρ A) := Function.Injective.sumMap Function.injective_id
    Sum.inl_injective
  have e : (L.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : _ → Γ A)) =
      (L.map (Gate.map (Sum.inr : A.W → Fin ne ⊕ A.W))).map (Gate.map (ρ A)) := by
    rw [listMap_map', listMap_map']
    rfl
  rw [e, circMat_map hρ]
  refine lift_tensor hρ _ φ (fun f => if ∀ x : Fin 1 ⊕ Fin m1, f (.inr (.inr x)) = 0
    then 1 else 0) (fun f g h => ?_)
  refine if_congr (forall_congr' (fun x => ?_)) rfl rfl
  rw [h (.inr (.inr x)) (fun j hj => by
    rcases j with j | j <;> simp [ρ] at hj)]

omit hA in
lemma normSq_emb {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (σ : α → β)
    (hσ : Function.Injective σ) (Z : Bits β → Prop) [DecidablePred Z]
    (hZ : ∀ f g : Bits β, Z f → Z g → f ∘ σ = g ∘ σ → f = g)
    (hex : ∀ y : Bits α, ∃ f : Bits β, Z f ∧ f ∘ σ = y)
    (P : Bits α → Prop) [DecidablePred P] [DecidableEq α] (φ : Bits α → ℂ) :
    (∑ f : Bits β, if P (f ∘ σ) then Complex.normSq (φ (f ∘ σ) * (if Z f then 1 else 0)) else 0) =
      normSq (res P φ) := by
  rw [normSq_res]
  have : ∀ f : Bits β, (if P (f ∘ σ) then
      Complex.normSq (φ (f ∘ σ) * (if Z f then 1 else 0)) else 0) =
      if Z f then (if P (f ∘ σ) then Complex.normSq (φ (f ∘ σ)) else 0) else 0 := by
    intro f
    by_cases h1 : Z f <;> by_cases h2 : P (f ∘ σ) <;> simp [h1, h2]
  simp only [this]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f _ => f ∘ σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro f hf g hg h
    exact hZ f g (Finset.mem_filter.1 hf).2 (Finset.mem_filter.1 hg).2 h
  · intro y _
    obtain ⟨f, hf, e⟩ := hex y
    exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩, e⟩

omit hA in
lemma normSq_emb0 (P : Bits (Fin ne ⊕ A.W) → Prop) [DecidablePred P]
    (Q : Bits (Γ A) → Prop) [DecidablePred Q] (hQ : ∀ f, Q f ↔ P (f ∘ ρ A))
    (φ : Bits (Fin ne ⊕ A.W) → ℂ) : normSq (res Q (emb0 A φ)) = normSq (res P φ) := by
  have hρ : Function.Injective (ρ A) := Function.Injective.sumMap Function.injective_id
    Sum.inl_injective
  rw [normSq_res Q, ← normSq_emb (ρ A) hρ
    (fun f : Bits (Γ A) => ∀ x : Fin 1 ⊕ Fin m1, f (.inr (.inr x)) = 0) ?_ ?_ P φ]
  · exact Finset.sum_congr rfl (fun f _ => if_congr (hQ f) rfl rfl)
  · intro f g hf hg h
    funext i
    rcases i with i | w | x
    · exact congrFun h (.inl i)
    · exact congrFun h (.inr w)
    · rw [hf, hg]
  · intro y
    refine ⟨fun i => match i with
      | .inl i => y (.inl i)
      | .inr (.inl w) => y (.inr w)
      | .inr (.inr _) => 0, fun _ => rfl, ?_⟩
    funext i
    cases i <;> rfl

omit hA in
lemma normSq_emb0' (φ : Bits (Fin ne ⊕ A.W) → ℂ) : normSq (emb0 A φ) = normSq φ := by
  have h := normSq_emb0 (A := A) (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) φ
  have t1 : res (fun _ : Bits (Γ A) => True) (emb0 A φ) = emb0 A φ := by
    funext f; simp [res]
  have t2 : res (fun _ : Bits (Fin ne ⊕ A.W) => True) φ = φ := by
    funext f; simp [res]
  rwa [t1, t2] at h

/-- The summand of the claim is at most the joint effect. -/
lemma summand (k : K0 ne n) (b b' : ZMod 2) (c : Bits (Fin m1))
    [DecidablePred fun f : Bits (Fin ne ⊕ A.W) =>
      (∀ j, f (Sum.inr (A.b0L j)) = vb b j ∧ f (Sum.inr (A.b0R j)) = vb b j) ∧
        (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)] :
    (∑ f : Bits (Fin ne ⊕ A.W),
      if (∀ j, f (Sum.inr (A.b0L j)) = vb b j ∧ f (Sum.inr (A.b0R j)) = vb b j) ∧
          (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)
      then Complex.normSq ((A.gmat (orcX k (some (vb b)) (some c)) A.g1R *ᵥ
        (A.gmat (orcX k (some (vb b)) (some c)) A.g1L *ᵥ
        (A.gmat (orcX k (some (vb b)) (some c)) (A.g2M 1) *ᵥ
        (A.gmat (orcX k (some (vb b)) (some c)) A.g0R *ᵥ
        (A.gmat (orcX k (some (vb b)) (some c)) A.g0L *ᵥ phi A k b'))))) f) else 0) ≤
      (star (psiH A k b') ⬝ᵥ ((PL A k b * QR A k b c) *ᵥ psiH A k b')).re := by
  classical
  set O := orcX k (some (vb b)) (some c) with hO
  set φ := phi A k b' with hφ
  -- the circuits on the adversary's own wires
  set SLa : Fin ne ⊕ A.W → Prop := fun i => ∃ w ∈ A.wL1, i = .inr w with hSLa
  set SRa : Fin ne ⊕ A.W → Prop := fun i => ∃ w ∈ A.wR1, i = .inr w with hSRa
  have onA : ∀ (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
      (T : Finset A.W), MSAdv.CircOn T L →
      On (fun i : Fin ne ⊕ A.W => ∃ w ∈ T, i = .inr w) (L.map (Gate.map Sum.inr)) := by
    intro L T h g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    refine ⟨wf_inr g0 (h g0 hg0).1, fun x hx => ?_⟩
    have key : ∃ y, g0.Touches y ∧ x = .inr y := by
      cases g0 with
      | one c U => exact ⟨_, rfl, hx⟩
      | two c₁ c₂ U =>
        rcases hx with h | h
        · exact ⟨c₁, Or.inl rfl, h⟩
        · exact ⟨c₂, Or.inr rfl, h⟩
      | query q inp out =>
        rcases hx with ⟨j, h⟩ | ⟨j, h⟩
        · exact ⟨inp j, Or.inl ⟨j, rfl⟩, h.symm⟩
        · exact ⟨out j, Or.inr ⟨j, rfl⟩, h.symm⟩
    obtain ⟨y, hy, rfl⟩ := key
    exact ⟨y, (h g0 hg0).2 y hy, rfl⟩
  have o1L := onA A.g1L _ hA.c1L
  have o1R := onA A.g1R _ hA.c1R
  have c11 : Commute (A.gmat O A.g1L) (A.gmat O A.g1R) := by
    refine commute_alg (S := SLa) (T := SRa) ?_ (circ_mem O _ o1L) (circ_mem O _ o1R)
    rintro i ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    cases e
    exact disj_1 hA w hw hw'
  set χ := A.gmat O (A.g0R ++ A.g2M 1 ++ A.g1R) *ᵥ (A.gmat O A.g0L *ᵥ φ) with hχ
  have eχ : A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ (A.gmat O (A.g2M 1) *ᵥ
      (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ φ)))) = A.gmat O A.g1L *ᵥ χ := by
    have e : A.gmat O (A.g0R ++ A.g2M 1 ++ A.g1R) =
        A.gmat O A.g1R * (A.gmat O (A.g2M 1) * A.gmat O A.g0R) := by
      unfold MSAdv.gmat
      rw [List.map_append, List.map_append, QubitTracking.Dev.Q713D.circMat_append,
        QubitTracking.Dev.Q713D.circMat_append]
    rw [hχ, e, mulVec_mulVec (M := A.gmat O A.g1R), ← c11.eq]
    simp only [mulVec_mulVec, mul_assoc]
  set P : Bits (Fin ne ⊕ A.W) → Prop := fun f =>
    (fun j => f (.inr (A.b0L j))) = vb b ∧ (fun j => f (.inr (A.b1R j))) = c with hP
  have step1 : (∑ f : Bits (Fin ne ⊕ A.W),
      if (∀ j, f (Sum.inr (A.b0L j)) = vb b j ∧ f (Sum.inr (A.b0R j)) = vb b j) ∧
          (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)
      then Complex.normSq ((A.gmat O A.g1L *ᵥ χ) f) else 0) ≤
      normSq (res P (A.gmat O A.g1L *ᵥ χ)) := by
    rw [normSq_res]
    refine Finset.sum_le_sum (fun f _ => ?_)
    by_cases h : (∀ j, f (Sum.inr (A.b0L j)) = vb b j ∧ f (Sum.inr (A.b0R j)) = vb b j) ∧
          (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)
    · have hP' : P f := ⟨funext (fun j => (h.1 j).1), funext (fun j => (h.2 j).2)⟩
      rw [if_pos h, if_pos hP']
    · rw [if_neg h]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  have step2 : normSq (res P (A.gmat O A.g1L *ᵥ χ)) = normSq (res P χ) := by
    have hdep : Dep (fun i => ¬ SLa i) P := by
      intro f g h
      have e1 : (fun j => f (.inr (A.b0L j))) = (fun j => g (.inr (A.b0L j))) := by
        funext j
        exact h _ (fun ⟨w, hw, e⟩ => by cases e; exact b0L_not hA j hw)
      have e2 : (fun j => f (.inr (A.b1R j))) = (fun j => g (.inr (A.b1R j))) := by
        funext j
        exact h _ (fun ⟨w, hw, e⟩ => by cases e; exact b1R_not hA j hw)
      simp only [hP, e1, e2]
    have cm : Commute (dg P) (A.gmat O A.g1L) :=
      commute_alg (fun i h => h) (dg_mem (inL := gInLen (n + ne + n)) (outL := gOutLen 1 m1) _ hdep)
        (circ_mem O _ o1L)
    rw [← dg_mulVec, mulVec_mulVec, cm.eq, ← mulVec_mulVec, dg_mulVec]
    exact circ_normSq' O _ (fun g hg => (o1L g hg).1) _
  -- to the extended wires
  set VL := circMat O (UL A) with hVL
  set VR := circMat O (UR A) with hVR
  set DL := dg (fun f : Bits (Γ A) => f ∘ wL A = vb b) with hDL
  set DR := dg (fun f : Bits (Γ A) => f ∘ wR A = c) with hDR
  set ψ := psiH A k b' with hψ
  have eV : VR *ᵥ (VL *ᵥ ψ) = emb0 A χ := by
    have e1 : VL *ᵥ ψ = emb0 A (A.gmat O A.g0L *ᵥ φ) := emb0_circ O A.g0L φ
    rw [e1]
    exact emb0_circ O _ _
  have mDL : DL ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := by
    refine dg_mem _ (fun f g h => ?_)
    have : f ∘ wL A = g ∘ wL A := funext (fun j => h _ (wL_S hA j))
    rw [this]
  have mDR : DR ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) := by
    refine dg_mem _ (fun f g h => ?_)
    have : f ∘ wR A = g ∘ wR A := funext (fun j => h _ (wR_S hA j))
    rw [this]
  have mVL : VL ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := circ_mem O _ (on_UL hA)
  have mVLH : VLᴴ ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := circH_mem O _ (on_UL hA)
  have mVR : VR ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) := circ_mem O _ (on_UR hA)
  have step3 : normSq (res P χ) = normSq ((DR * VR) *ᵥ ((DL * VL) *ᵥ ψ)) := by
    have cm : Commute DL VR := commute_alg (disj_S hA) mDL mVR
    have e : (DR * VR) *ᵥ ((DL * VL) *ᵥ ψ) = DR *ᵥ (DL *ᵥ (VR *ᵥ (VL *ᵥ ψ))) := by
      simp only [mulVec_mulVec, mul_assoc]
      rw [← mul_assoc VR, ← cm.eq, mul_assoc]
    rw [e, eV, hDL, hDR, dg_mulVec, dg_mulVec]
    have e2 : res (fun f : Bits (Γ A) => f ∘ wR A = c)
          (res (fun f : Bits (Γ A) => f ∘ wL A = vb b) (emb0 A χ)) =
        res (fun f : Bits (Γ A) => P (f ∘ ρ A)) (emb0 A χ) := by
      funext f
      have i1 : (f ∘ wL A = vb b) ↔ (fun j => (f ∘ ρ A) (.inr (A.b0L j))) = vb b := Iff.rfl
      have i2 : (f ∘ wR A = c) ↔ (fun j => (f ∘ ρ A) (.inr (A.b1R j))) = c := Iff.rfl
      unfold res
      by_cases h1 : f ∘ wL A = vb b <;> by_cases h2 : f ∘ wR A = c
      · rw [if_pos h2, if_pos h1, if_pos (show P (f ∘ ρ A) from ⟨i1.1 h1, i2.1 h2⟩)]
      · rw [if_neg h2, if_neg (fun h : P (f ∘ ρ A) => h2 (i2.2 h.2))]
      · rw [if_pos h2, if_neg h1, if_neg (fun h : P (f ∘ ρ A) => h1 (i1.2 h.1))]
      · rw [if_neg h2, if_neg (fun h : P (f ∘ ρ A) => h1 (i1.2 h.1))]
    rw [e2]
    exact (normSq_emb0 P _ (fun _ => Iff.rfl) χ).symm
  have step4 : normSq ((DR * VR) *ᵥ ((DL * VL) *ᵥ ψ)) =
      (star ψ ⬝ᵥ ((PL A k b * QR A k b c) *ᵥ ψ)).re := by
    have eL : circMat (orcX (m1 := m1) k (some (vb b)) none) (UL A) = VL := by
      refine circ_congr _ _ _ (fun g hg o ho => ?_)
      have : o ≠ GOrc.stage1 := by
        unfold UL LW at hg
        rw [listMap_map'] at hg
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
        refine hA.c0L.2 g0 hg0 o ?_
        cases g0 <;> exact ho
      cases o
      · rfl
      · rfl
      · rfl
      · exact absurd rfl this
    have hPL : PL A k b = (DL * VL)ᴴ * (DL * VL) := by
      unfold PL effy
      rw [eL, conjTranspose_mul, hDL, (dg_herm _).eq, mul_assoc (VLᴴ), mul_assoc (VLᴴ),
        ← mul_assoc (dg _) (dg _), dg_idem]
    have hQR : QR A k b c = (DR * VR)ᴴ * (DR * VR) := by
      unfold QR effy
      rw [← hO, conjTranspose_mul, hDR, (dg_herm _).eq, mul_assoc (VRᴴ), mul_assoc (VRᴴ),
        ← mul_assoc (dg _) (dg _), dg_idem]
    rw [hPL, hQR]
    refine (normSq_two (DL * VL) (DR * VR) ?_ ψ).symm
    rw [← hQR]
    exact (commute_alg (disj_S hA) (mul_mem mDL mVL)
      (eff_mem_L hA _ _ (on_UR hA) (wR_S hA) _ _)).symm
  rw [eχ]
  exact le_trans step1 (le_of_eq (step2.trans (step3.trans step4)))

end Adv

end QubitTracking.Dev.Q713J
end

section
/-! Claim 6.19 from direct-product hardness, IV: the direct-product adversary. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713J

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore
  QubitTracking.Dev.Q713I

section Adv

variable {ne n m1 : ℕ} (A : MSAdv ne n 1 m1)

abbrev WD : Type := W' A ⊕ Unit

abbrev σ0 : W' A → WD A := Sum.inl
abbrev s0 : WD A := Sum.inr ()

noncomputable def compL (o0 : Option (Bits (Fin 1)))
    (L : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1))) :
    List (Gate (WD A) GOrc (gInLen (n + ne + n)) (gOutLen 0 0)) :=
  L.flatMap (comp (σ0 A) (s0 A) o0)

noncomputable def D0 (i j : ℕ) (b' b : ZMod 2) :
    List (Gate (WD A) GOrc (gInLen (n + ne + n)) (gOutLen 0 0)) :=
  compL A none (A.g0M.map (Gate.map Sum.inl)) ++
    compL A (some (vb b')) ((A.g1M 0).map (Gate.map Sum.inl)) ++
    compL A none ((MLW A).take i) ++ compL A (some (vb b)) ((MRW A).take j)

/-- The direct-product adversary: everything is done by `𝒜⁰_M`. -/
noncomputable def DA (i j : ℕ) (b' b : ZMod 2) : MSAdv ne n 0 0 where
  W := WD A
  vin := fun x => .inl (.inl (A.vin x))
  abortW := .inl (.inl A.abortW)
  wL := ∅
  wM := ∅
  wR := ∅
  wML := ∅
  wM' := ∅
  wMR := ∅
  b0L := Fin.elim0
  b0R := Fin.elim0
  wM'L := ∅
  wM'R := ∅
  b1L := Fin.elim0
  b1R := Fin.elim0
  g0M := D0 A i j b' b
  g1M := fun _ => []
  g0L := []
  g0R := []
  g2M := fun _ => []
  g1L := []
  g1R := []

open Classical in
noncomputable def xW (i : ℕ) : Fin (n + ne + n) → WD A :=
  match (MLW A)[i]? with
  | some (.query .stage0 inp _) => fun x => .inl (inp x)
  | _ => fun _ => .inr ()

open Classical in
noncomputable def zW (j : ℕ) : Fin (n + ne + n) → WD A :=
  match (MRW A)[j]? with
  | some (.query .stage1 inp _) => fun x => .inl (inp x)
  | _ => fun _ => .inr ()

/-- The direct-product success probability (unnormalized) of an adversary. -/
noncomputable def dpP {W0 : Type} [Fintype W0] [DecidableEq W0]
    (B : MSAdv ne n 0 0) (e : W0 ≃ B.W) (x z : Fin (n + ne + n) → W0) : ℝ :=
  open Classical in
  avg fun ω : GSample ne n 0 0 =>
    ∑ f : Bits (Fin ne ⊕ B.W),
      if (fun k => f (Sum.inr (e (x k)))) - anchorV n ne n ω.1 ω.2.2.1 ∈ anchorT n ne ω.1 ∧
          (fun k => f (Sum.inr (e (z k)))) - anchorU n ne n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)
      then Complex.normSq (B.afterM0 .search ω f) else 0

lemma comp_len (o0 : Option (Bits (Fin 1)))
    (g : Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :
    (comp (σ0 A) (s0 A) o0 g).length ≤ 5 := by
  cases g with
  | one c U => simp [comp]
  | two c₁ c₂ U => simp [comp]
  | query k inp out =>
    cases k with
    | memT => simp [comp]
    | memS => simp [comp]
    | stage1 => simp [comp]
    | stage0 =>
      cases o0 with
      | none => simp [comp]
      | some z =>
        simp only [comp, stOps, List.length_cons, List.length_append, List.length_map,
          List.length_nil]
        split_ifs <;> simp

lemma compL_len (o0 : Option (Bits (Fin 1)))
    (L : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1))) :
    (compL A o0 L).length ≤ 5 * L.length := by
  unfold compL
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := comp_len A o0 g
    omega

lemma DA_size (i j : ℕ) (b' b : ZMod 2) :
    (DA A i j b' b).size ≤
      5 * (A.g0M.length + (A.g1M 0).length + (MLW A).length + (MRW A).length) := by
  have h : (DA A i j b' b).size = (D0 A i j b' b).length := by
    simp [MSAdv.size, DA]
  rw [h]
  unfold D0
  rw [List.length_append, List.length_append, List.length_append]
  have h1 := compL_len A none (A.g0M.map (Gate.map Sum.inl))
  have h2 := compL_len A (some (vb b')) ((A.g1M 0).map (Gate.map Sum.inl))
  have h3 := compL_len A none ((MLW A).take i)
  have h4 := compL_len A (some (vb b)) ((MRW A).take j)
  rw [List.length_map] at h1 h2
  rw [List.length_take] at h3 h4
  omega

variable {A} (hA : A.Valid .search)
include hA

lemma wf_inl (g : Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) (h : g.WellFormed) :
    (g.map (Sum.inl : A.W → W' A)).WellFormed := by
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => h (Sum.inl_injective e)
  | query k inp out =>
    show Function.Injective (Sum.elim (Sum.inl ∘ inp) (Sum.inl ∘ out))
    rw [← Sum.comp_elim]
    exact Sum.inl_injective.comp h

lemma wf_MLW : ∀ g ∈ MLW A, g.WellFormed := by
  intro g hg
  have := (on_ML hA (g.map Sum.inr) (by rw [← ML_eq]; exact List.mem_map_of_mem hg)).1
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => this (congrArg Sum.inr e)
  | query k inp out =>
    have h : Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) :
        _ → Γ A) := this
    rw [← Sum.comp_elim] at h
    exact h.of_comp

lemma wf_MRW : ∀ g ∈ MRW A, g.WellFormed := by
  intro g hg
  have := (on_MR hA (g.map Sum.inr) (by rw [← MR_eq]; exact List.mem_map_of_mem hg)).1
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => this (congrArg Sum.inr e)
  | query k inp out =>
    have h : Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) :
        _ → Γ A) := this
    rw [← Sum.comp_elim] at h
    exact h.of_comp

lemma DA_valid (i j : ℕ) (b' b : ZMod 2) : (DA A i j b' b).Valid .search := by
  have hσ : Function.Injective (σ0 A) := Sum.inl_injective
  have hs : ∀ v, σ0 A v ≠ s0 A := fun v => Sum.inl_ne_inr
  have key : ∀ (o0 : Option (Bits (Fin 1)))
      (L : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1))),
      (∀ g ∈ L, g.WellFormed) → ∀ h ∈ compL A o0 L, h.WellFormed ∧
        ∀ o, h.Queries o → o = GOrc.memT ∨ o = GOrc.memS := by
    intro o0 L hL h hh
    obtain ⟨g, hg, hh⟩ := List.mem_flatMap.1 hh
    exact comp_wf (σ0 A) (s0 A) hσ o0 g (hL g hg) hs h hh
  have all : ∀ h ∈ D0 A i j b' b, h.WellFormed ∧
      ∀ o, h.Queries o → o = GOrc.memT ∨ o = GOrc.memS := by
    intro h hh
    unfold D0 at hh
    rcases List.mem_append.1 hh with hh | hh
    rcases List.mem_append.1 hh with hh | hh
    rcases List.mem_append.1 hh with hh | hh
    · refine key _ _ (fun g hg => ?_) h hh
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact wf_inl hA g0 (hA.c0M.1 g0 hg0).1
    · refine key _ _ (fun g hg => ?_) h hh
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact wf_inl hA g0 ((hA.c1M 0).1 g0 hg0).1
    · exact key _ _ (fun g hg => wf_MLW hA g (List.mem_of_mem_take hg)) h hh
    · exact key _ _ (fun g hg => wf_MRW hA g (List.mem_of_mem_take hg)) h hh
  have co : ∀ S : Finset (WD A), MSAdv.CircOn (m0 := 0) (m1 := 0) (d := n + ne + n) S [] :=
    fun S g hg => absurd hg List.not_mem_nil
  have cq : ∀ ok : GOrc → Prop,
      MSAdv.CircQueries (m0 := 0) (m1 := 0) (d := n + ne + n) (W := WD A) ok [] :=
    fun ok g hg => absurd hg List.not_mem_nil
  refine
    { vin_inj := fun x y e => hA.vin_inj (Sum.inl_injective (Sum.inl_injective e))
      abort_out := fun h => by
        rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h <;> exact Finset.notMem_empty _ h
        · exact Finset.notMem_empty _ h
      split0 := ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _⟩
      split1 := ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
        Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _⟩
      split2 := ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      ans0 := ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
      ans1 := ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
      c0M := ⟨fun g hg => ⟨(all g hg).1, fun _ _ => Finset.mem_univ _⟩,
        fun g hg => (all g hg).2⟩
      c1M := fun _ => ⟨co _, cq _⟩
      c0L := ⟨co _, cq _⟩
      c0R := ⟨co _, cq _⟩
      c2M := fun _ => co _
      c1L := co _
      c1R := co _
      noTheta := fun _ => ⟨rfl, rfl⟩ }

/-! ### The semantics of the compiled circuit -/

abbrev σg (A : MSAdv ne n 1 m1) : Γ A → Fin ne ⊕ WD A := Sum.map id Sum.inl
abbrev sg (A : MSAdv ne n 1 m1) : Fin ne ⊕ WD A := Sum.inr (Sum.inr ())

omit hA in
lemma comp_map (o0 : Option (Bits (Fin 1)))
    (g : Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)) :
    (comp (σ0 A) (s0 A) o0 g).map (Gate.map (Sum.inr : WD A → Fin ne ⊕ WD A)) =
      comp (σg A) (sg A) o0 (g.map Sum.inr) := by
  cases g with
  | one c U => rfl
  | two c₁ c₂ U => rfl
  | query k inp out =>
    cases k with
    | memT => rfl
    | memS => rfl
    | stage1 => rfl
    | stage0 =>
      cases o0 with
      | none => rfl
      | some z =>
        simp only [comp, Gate.map, stOps, stQ]
        split_ifs <;> rfl

omit hA in
lemma comp_circ (k : K0 ne n) (o0 : Option (Bits (Fin 1))) (ω : GSample ne n 0 0)
    (hω : ω = mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0)))
    (L : List (Gate (W' A) GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (φ : Bits (Γ A) → ℂ) :
    circMat (gOrc .search ω) ((compL A o0 L).map (Gate.map Sum.inr)) *ᵥ
        emb (σg A) (sg A) φ =
      emb (σg A) (sg A) (circMat (orcX (m1 := m1) k o0 none) (L.map (Gate.map Sum.inr)) *ᵥ φ) := by
  have hσ : Function.Injective (σg A) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  have hs : ∀ v, σg A v ≠ sg A := by
    intro v h
    cases v <;> simp [σg, sg] at h
  induction L generalizing φ with
  | nil =>
    simp [compL, circMat_nil']
  | cons g L ih =>
    have e : (compL A o0 (g :: L)).map (Gate.map (Sum.inr : WD A → Fin ne ⊕ WD A)) =
        comp (σg A) (sg A) o0 (g.map Sum.inr) ++
          (compL A o0 L).map (Gate.map Sum.inr) := by
      unfold compL
      rw [List.flatMap_cons, List.map_append, comp_map]
    rw [e, QubitTracking.Dev.Q713D.circMat_append, ← mulVec_mulVec, List.map_cons, circ_cons,
      ← mulVec_mulVec]
    classical
    rw [comp_sem (σg A) (sg A) hσ hs (orcX (m1 := m1) k o0 none) (gOrc .search ω)
      (by subst hω; rfl) (by subst hω; rfl) o0
      (fun q => q - anchorV n ne n k.1 k.2.2.1 ∈ anchorT n ne k.1)
      (fun q => by
        funext x
        show gOrc .search (mkK k (0 : Bits (Fin 1)) (0 : Bits (Fin m1))) .memT q x = _
        unfold gOrc mkK
        congr)
      (fun q => by
        show encOpt (if C0 k q then o0 else none) = _
        congr 1)
      (fun q => by
        show encOpt (if C1 k q then none else none) = encOpt none
        rw [ite_self])
      (g.map Sum.inr) (wf_inr g (hL g List.mem_cons_self)) φ]
    exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _

omit hA in
lemma init_DA (i j : ℕ) (b' b : ZMod 2) (k : K0 ne n) (ω : GSample ne n 0 0)
    (hω : ω = mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0))) (c0 : Bits (Fin 1))
    (c1 : Bits (Fin m1)) :
    (DA A i j b' b).init ω = emb (σg A) (sg A) (emb0 A (A.init (mkK k c0 c1))) := by
  classical
  subst hω
  funext f
  change anchorVec ne n n k.1 k.2.1 k.2.2.1
      (fun x => f (.inl x), fun x => f (.inr (.inl (.inl (A.vin x))))) *
      (if ∀ w : WD A, (∀ x, (.inl (.inl (A.vin x)) : WD A) ≠ w) → f (.inr w) = 0
        then 1 else 0) =
    ((anchorVec ne n n k.1 k.2.1 k.2.2.1
        (fun x => f (.inl x), fun x => f (.inr (.inl (.inl (A.vin x))))) *
      (if ∀ w : A.W, (∀ x, A.vin x ≠ w) → f (.inr (.inl (.inl w))) = 0 then 1 else 0)) *
      (if ∀ x : Fin 1 ⊕ Fin m1, f (.inr (.inl (.inr x))) = 0 then 1 else 0)) *
      (if f (.inr (.inr ())) = 0 then 1 else 0)
  have h : (∀ w : WD A, (∀ x, (.inl (.inl (A.vin x)) : WD A) ≠ w) → f (.inr w) = 0) ↔
      ((∀ w : A.W, (∀ x, A.vin x ≠ w) → f (.inr (.inl (.inl w))) = 0) ∧
        (∀ x : Fin 1 ⊕ Fin m1, f (.inr (.inl (.inr x))) = 0)) ∧ f (.inr (.inr ())) = 0 := by
    constructor
    · intro h
      refine ⟨⟨fun w hw => h _ (fun x e => hw x ?_), fun x => h _ (fun y e => by cases e)⟩,
        h _ (fun y e => by cases e)⟩
      exact Sum.inl_injective (Sum.inl_injective e)
    · rintro ⟨⟨h1, h2⟩, h3⟩ w hw
      rcases w with (w | x) | u
      · exact h1 w (fun x e => hw x (by rw [e]))
      · exact h2 x
      · exact h3
  simp only [h, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

omit hA in
lemma gmat_ext (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen 1 m1)))
    (φ : Bits (Fin ne ⊕ A.W) → ℂ) :
    circMat orc ((L.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map Sum.inr)) *ᵥ emb0 A φ =
      emb0 A (A.gmat orc L *ᵥ φ) := emb0_circ orc L φ

omit hA in
lemma MLW_take (i : ℕ) :
    ((MLW A).take i).map (Gate.map (Sum.inr : W' A → Γ A)) = (ML A).take i := by
  rw [List.map_take, ML_eq]

omit hA in
lemma MRW_take (j : ℕ) :
    ((MRW A).take j).map (Gate.map (Sum.inr : W' A → Γ A)) = (MR A).take j := by
  rw [List.map_take, MR_eq]

noncomputable abbrev VLp (A : MSAdv ne n 1 m1) (k : K0 ne n) (i : ℕ) :=
  circMat (orcX (m1 := m1) k none none) ((ML A).take i)

noncomputable abbrev VRp (A : MSAdv ne n 1 m1) (k : K0 ne n) (b : ZMod 2) (j : ℕ) :=
  circMat (orcX (m1 := m1) k (some (vb b)) none) ((MR A).take j)

lemma afterM0_DA (i j : ℕ) (b' b : ZMod 2) (k : K0 ne n) (ω : GSample ne n 0 0)
    (hω : ω = mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0))) :
    (DA A i j b' b).afterM0 .search ω =
      emb (σg A) (sg A) (VRp A k b j *ᵥ (VLp A k i *ᵥ psiH A k b')) := by
  classical
  set c0 : Bits (Fin 1) := vb b' with hc0
  set c1 : Bits (Fin m1) := 0 with hc1
  have w0 : ∀ g ∈ A.g0M.map (Gate.map (Sum.inl : A.W → W' A)), g.WellFormed := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact wf_inl hA g0 (hA.c0M.1 g0 hg0).1
  have w1 : ∀ g ∈ (A.g1M 0).map (Gate.map (Sum.inl : A.W → W' A)), g.WellFormed := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact wf_inl hA g0 ((hA.c1M 0).1 g0 hg0).1
  have e0 : circMat (orcX (m1 := m1) k none none)
        ((A.g0M.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : W' A → Γ A))) =
      circMat (gOrc .search (mkK k c0 c1))
        ((A.g0M.map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : W' A → Γ A))) := by
    refine circ_congr _ _ _ (fun g hg o ho => ?_)
    rw [listMap_map'] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have : o = .memT ∨ o = .memS := hA.c0M.2 g0 hg0 o (by cases g0 <;> exact ho)
    rcases this with rfl | rfl <;> rfl
  have e1 : circMat (orcX (m1 := m1) k (some (vb b')) none)
        (((A.g1M 0).map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : W' A → Γ A))) =
      circMat (gOrc .search (mkK k c0 c1))
        (((A.g1M 0).map (Gate.map (Sum.inl : A.W → W' A))).map (Gate.map (Sum.inr : W' A → Γ A))) := by
    rw [gOrc_eq]
    refine circ_congr _ _ _ (fun g hg o ho => ?_)
    rw [listMap_map'] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have : o ≠ .stage1 := (hA.c1M 0).2 g0 hg0 o (by cases g0 <;> exact ho)
    cases o
    · rfl
    · rfl
    · rfl
    · exact absurd rfl this
  have wfML : ∀ g ∈ (MLW A).take i, g.WellFormed := fun g hg =>
    wf_MLW hA g (List.mem_of_mem_take hg)
  have wfMR : ∀ g ∈ (MRW A).take j, g.WellFormed := fun g hg =>
    wf_MRW hA g (List.mem_of_mem_take hg)
  have full : (DA A i j b' b).gmat (gOrc .search ω) (DA A i j b' b).g0M *ᵥ
        (DA A i j b' b).init ω =
      emb (σg A) (sg A) (VRp A k b j *ᵥ (VLp A k i *ᵥ
        emb0 A (A.gmat (gOrc .search (mkK k c0 c1)) (A.g1M 0) *ᵥ
          (A.gmat (gOrc .search (mkK k c0 c1)) A.g0M *ᵥ A.init (mkK k c0 c1))))) := by
    rw [init_DA i j b' b k ω hω c0 c1]
    show circMat (gOrc .search ω)
        ((D0 A i j b' b).map (Gate.map (Sum.inr : WD A → Fin ne ⊕ WD A))) *ᵥ
        emb (σg A) (sg A) (emb0 A (A.init (mkK k c0 c1))) = _
    unfold D0
    rw [List.map_append, List.map_append, List.map_append,
      QubitTracking.Dev.Q713D.circMat_append, QubitTracking.Dev.Q713D.circMat_append,
      QubitTracking.Dev.Q713D.circMat_append, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec]
    rw [comp_circ k none ω hω _ w0, e0, gmat_ext, comp_circ k (some (vb b')) ω hω _ w1, e1,
      gmat_ext, comp_circ k none ω hω _ wfML, MLW_take, comp_circ k (some (vb b)) ω hω _ wfMR,
      MRW_take]
  -- the abort wire is not touched afterwards
  set ab : Γ A → Prop := fun i => i = .inr (.inl A.abortW) with hab
  set P : Bits (Γ A) → Prop := fun f => f (.inr (.inl A.abortW)) = 0 with hP
  have mP : dg P ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) ab := by
    refine dg_mem _ (fun f g h => ?_)
    show f _ = 0 ↔ g _ = 0
    rw [h _ rfl]
  have nL : ∀ i, ab i → ¬ SL A i := by
    rintro i rfl (⟨w, hw, e⟩ | ⟨x, e⟩)
    · have e' := Sum.inl_injective (Sum.inr_injective e)
      rw [← e'] at hw
      rcases Finset.mem_union.1 hw with h | h
      · exact hA.abort_out (by simp [h])
      · exact hA.abort_out (by simp [hA.split1.1 h])
    · cases e
  have nR : ∀ i, ab i → ¬ SR A i := by
    rintro i rfl (⟨w, hw, e⟩ | ⟨x, e⟩)
    · have e' := Sum.inl_injective (Sum.inr_injective e)
      rw [← e'] at hw
      rcases Finset.mem_union.1 hw with h | h
      rcases Finset.mem_union.1 h with h | h
      · exact hA.abort_out (by simp [h])
      · exact hA.abort_out (by simp [hA.split1.2.2.1 h])
      · exact hA.abort_out (by simp [hA.split1.2.1 h])
    · cases e
  have cL : Commute (dg P) (VLp A k i) :=
    commute_alg nL mP (circ_mem _ _ ((on_ML hA).take i))
  have cR : Commute (dg P) (VRp A k b j) :=
    commute_alg nR mP (circ_mem _ _ ((on_MR hA).take j))
  have hres : ∀ φ : Bits (Fin ne ⊕ WD A) → ℂ, ∀ χ : Bits (Γ A) → ℂ,
      φ = emb (σg A) (sg A) χ →
      (fun f => if f (Sum.inr (DA A i j b' b).abortW) = 0 then φ f else 0) =
        emb (σg A) (sg A) (res P χ) := by
    intro φ χ h
    funext f
    subst h
    unfold emb res
    show (if f (.inr (.inl (.inl A.abortW))) = 0 then _ else 0) =
      (if f (.inr (.inl (.inl A.abortW))) = 0 then χ (f ∘ σg A) else 0) * _
    split_ifs <;> simp
  refine (hres _ _ full).trans ?_
  congr 1
  have hbs : res P (emb0 A (A.gmat (gOrc .search (mkK k c0 c1)) (A.g1M 0) *ᵥ
        (A.gmat (gOrc .search (mkK k c0 c1)) A.g0M *ᵥ A.init (mkK k c0 c1)))) =
      psiH A k b' := by
    set O := gOrc .search (mkK k c0 c1) with hO
    set U1 := circMat O (((A.g1M 0).map (Gate.map (Sum.inl : A.W → W' A))).map
      (Gate.map (Sum.inr : W' A → Γ A))) with hU1
    have c1' : Commute (dg P) U1 := by
      refine commute_alg (S := ab) (T := fun x => ∃ w ∈ A.wM, x = .inr (.inl w)) ?_ mP
        (circ_mem _ _ (on_map (A.g1M 0) A.wM (hA.c1M 0).1 (fun w hw => ⟨w, hw, rfl⟩)))
      rintro x rfl ⟨w, hw, e⟩
      have e' := Sum.inl_injective (Sum.inr_injective e)
      rw [← e'] at hw
      exact hA.abort_out (by simp [hw])
    rw [← gmat_ext]
    show res P (U1 *ᵥ emb0 A (A.gmat O A.g0M *ᵥ A.init (mkK k c0 c1))) = _
    rw [← dg_mulVec, mulVec_mulVec, c1'.eq, ← mulVec_mulVec, dg_mulVec]
    have hab0 : res P (emb0 A (A.gmat O A.g0M *ᵥ A.init (mkK k c0 c1))) =
        emb0 A (A.afterM0 .search (mkK k c0 c1)) := by
      funext f
      unfold res emb0 MSAdv.afterM0
      show (if f (.inr (.inl A.abortW)) = 0 then _ else 0) =
        (if f (.inr (.inl A.abortW)) = 0 then _ else 0) * _
      split_ifs <;> simp [hO]
    rw [hab0, hU1, gmat_ext]
    rfl
  rw [← dg_mulVec, mulVec_mulVec, cR.eq, ← mulVec_mulVec, mulVec_mulVec (M := dg P), cL.eq,
    ← mulVec_mulVec, dg_mulVec, hbs]

omit hA in
lemma normSq_embD (P : Bits (Γ A) → Prop) [DecidablePred P]
    (Q : Bits (Fin ne ⊕ WD A) → Prop) [DecidablePred Q] (hQ : ∀ f, Q f ↔ P (f ∘ σg A))
    (φ : Bits (Γ A) → ℂ) :
    (∑ f, if Q f then Complex.normSq (emb (σg A) (sg A) φ f) else 0) = normSq (res P φ) := by
  have hσ : Function.Injective (σg A) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  rw [← normSq_emb (σg A) hσ (fun f : Bits (Fin ne ⊕ WD A) => f (sg A) = 0) ?_ ?_ P φ]
  · exact Finset.sum_congr rfl (fun f _ => if_congr (hQ f) rfl rfl)
  · intro f g hf hg h
    funext x
    rcases x with x | (w | u)
    · exact congrFun h (.inl x)
    · exact congrFun h (.inr w)
    · rw [show (Sum.inr (Sum.inr u) : Fin ne ⊕ WD A) = sg A from rfl, hf, hg]
  · intro y
    refine ⟨fun x => match x with
      | .inl x => y (.inl x)
      | .inr (.inl w) => y (.inr w)
      | .inr (.inr _) => 0, rfl, ?_⟩
    funext x
    cases x <;> rfl

lemma DA_notAbort (i j : ℕ) (b' b : ZMod 2) (N : K0 ne n → ℝ)
    (hN : ∀ k, normSq (psiH A k b') = N k) :
    (DA A i j b' b).notAbortProb .search =
      avg fun ω : GSample ne n 0 0 => N (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1) := by
  unfold MSAdv.notAbortProb
  congr 1
  funext ω
  set k : K0 ne n := (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1) with hk
  have hω : ω = mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0)) := by
    obtain ⟨a, b1, c, d1, e, f, g⟩ := ω
    simp only [mkK, hk]
    rw [Subsingleton.elim f 0, Subsingleton.elim g 0]
  rw [afterM0_DA hA i j b' b k ω hω, ← hN k]
  have h := normSq_embD (A := A) (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    (VRp A k b j *ᵥ (VLp A k i *ᵥ psiH A k b'))
  have t : ∀ φ : Bits (Γ A) → ℂ, res (fun _ => True) φ = φ := fun φ => by
    funext f; simp [res]
  rw [t] at h
  simp only [if_true] at h
  refine h.trans ?_
  rw [circ_normSq' _ _ (fun g hg => ((on_MR hA).take j g hg).1),
    circ_normSq' _ _ (fun g hg => ((on_ML hA).take i g hg).1)]

/-- One term of `⟨ψ|W_L W_R ψ⟩`. -/
noncomputable def hit (A : MSAdv ne n 1 m1) (k : K0 ne n) (b' b : ZMod 2) (i : Fin (ML A).length)
    (j : Fin (MR A).length) : ℝ :=
  normSq ((dg (zg (zR k) (MR A)[j]) * VRp A k b j) *ᵥ
    ((dg (zg (zL k) (ML A)[i]) * VLp A k i) *ᵥ psiH A k b'))

lemma del_eq (k : K0 ne n) (b' : ZMod 2) :
    del A k b' = ∑ b : ZMod 2, ∑ i : Fin (ML A).length, ∑ j : Fin (MR A).length,
      hit A k b' b i j := by
  set ψ := psiH A k b' with hψ
  have h1 : del A k b' = (star ψ ⬝ᵥ ((wl A k * ∑ b, wr A k b) *ᵥ ψ)).re := by
    unfold del WL WR
    rw [← hψ]
    set Z := dg (ZLp A) with hZ
    set Y := dg (ZRp A) with hY
    set w := wl A k with hw
    set v := ∑ b, wr A k b with hv
    have hZψ : Z *ᵥ ψ = ψ := ZL_psi k b'
    have hYψ : Y *ᵥ ψ = ψ := ZR_psi k b'
    have cYZ : Commute Y Z := (commute_alg (disj_S hA) (ZL_mem hA) (ZR_mem hA)).symm
    have cYw : Commute Y w := (commute_alg (disj_S hA) (wl_mem hA k) (ZR_mem hA)).symm
    have cZv : Commute Z v := commute_alg (disj_S hA) (ZL_mem hA)
      (sum_mem (fun b _ => wr_mem hA k b))
    have cY : Commute Y (Z * w * Z) := (cYZ.mul_right cYw).mul_right cYZ
    have a : (Z * w * Z * (Y * v * Y)) *ᵥ ψ = Y *ᵥ (Z *ᵥ ((w * v) *ᵥ ψ)) := by
      have s1 : (Y * v * Y) *ᵥ ψ = Y *ᵥ (v *ᵥ ψ) := by
        rw [← mulVec_mulVec, hYψ, ← mulVec_mulVec]
      have s2 : Z *ᵥ (v *ᵥ ψ) = v *ᵥ ψ := Z_stable Z v cZv ψ hZψ
      rw [← mulVec_mulVec, s1, mulVec_mulVec (M := Z * w * Z), ← cY.eq, ← mulVec_mulVec,
        ← mulVec_mulVec (M := Z * w), s2, ← mulVec_mulVec (M := Z), mulVec_mulVec (M := w)]
    rw [a, ip_herm (show Y.IsHermitian from dg_herm _), hYψ,
      ip_herm (show Z.IsHermitian from dg_herm _), hZψ]
  rw [h1, Finset.mul_sum, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold wl wr
  rw [wmat_eq, wmat_eq, Finset.sum_mul_sum, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold hit
  rw [← hψ]
  refine normSq_two _ _ ?_ ψ
  have mX : wterm (zL k) (orcX (m1 := m1) k none none) (ML A) i (ML A)[i] ∈
      alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := by
    refine mul_mem (dg_mem _ (fun f g h => ?_)) (circ_mem _ _ ((on_ML hA).take _))
    have hg := on_ML hA (ML A)[i] (List.getElem_mem _)
    revert hg
    generalize (ML A)[i] = q
    intro hg
    cases q with
    | one c U => exact Iff.rfl
    | two c₁ c₂ U => exact Iff.rfl
    | query o inp out =>
      have : f ∘ inp = g ∘ inp := funext (fun x => h _ (hg.2 _ (Or.inl ⟨x, rfl⟩)))
      show zL k o (f ∘ inp) ↔ zL k o (g ∘ inp)
      rw [this]
  have mY : wterm (zR k) (orcX k (some (vb b)) none) (MR A) j (MR A)[j] ∈
      alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) := by
    refine mul_mem (dg_mem _ (fun f g h => ?_)) (circ_mem _ _ ((on_MR hA).take _))
    have hg := on_MR hA (MR A)[j] (List.getElem_mem _)
    revert hg
    generalize (MR A)[j] = q
    intro hg
    cases q with
    | one c U => exact Iff.rfl
    | two c₁ c₂ U => exact Iff.rfl
    | query o inp out =>
      have : f ∘ inp = g ∘ inp := funext (fun x => h _ (hg.2 _ (Or.inl ⟨x, rfl⟩)))
      show zR k o (f ∘ inp) ↔ zR k o (g ∘ inp)
      rw [this]
  have mXH : (wterm (zL k) (orcX (m1 := m1) k none none) (ML A) i (ML A)[i])ᴴ ∈
      alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := by
    unfold wterm
    rw [conjTranspose_mul, (dg_herm _).eq]
    refine mul_mem (circH_mem _ _ ((on_ML hA).take _)) (dg_mem _ (fun f g h => ?_))
    have hg := on_ML hA (ML A)[i] (List.getElem_mem _)
    revert hg
    generalize (ML A)[i] = q
    intro hg
    cases q with
    | one c U => exact Iff.rfl
    | two c₁ c₂ U => exact Iff.rfl
    | query o inp out =>
      have : f ∘ inp = g ∘ inp := funext (fun x => h _ (hg.2 _ (Or.inl ⟨x, rfl⟩)))
      show zL k o (f ∘ inp) ↔ zL k o (g ∘ inp)
      rw [this]
  have mYH : (wterm (zR k) (orcX k (some (vb b)) none) (MR A) j (MR A)[j])ᴴ ∈
      alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SR A) := by
    unfold wterm
    rw [conjTranspose_mul, (dg_herm _).eq]
    refine mul_mem (circH_mem _ _ ((on_MR hA).take _)) (dg_mem _ (fun f g h => ?_))
    have hg := on_MR hA (MR A)[j] (List.getElem_mem _)
    revert hg
    generalize (MR A)[j] = q
    intro hg
    cases q with
    | one c U => exact Iff.rfl
    | two c₁ c₂ U => exact Iff.rfl
    | query o inp out =>
      have : f ∘ inp = g ∘ inp := funext (fun x => h _ (hg.2 _ (Or.inl ⟨x, rfl⟩)))
      show zR k o (f ∘ inp) ↔ zR k o (g ∘ inp)
      rw [this]
  exact (commute_alg (disj_S hA) mX (mul_mem mYH mY)).symm

/-- A term of `⟨ψ|W_L W_R ψ⟩` is at most the success of the direct-product adversary. -/
lemma hit_le (k : K0 ne n) (b' b : ZMod 2) (i : Fin (ML A).length) (j : Fin (MR A).length)
    (ω : GSample ne n 0 0) (hω : ω = mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0)))
    [DecidablePred fun f : Bits (Fin ne ⊕ WD A) =>
      (fun x => f (Sum.inr (xW A i x))) - anchorV n ne n ω.1 ω.2.2.1 ∈ anchorT n ne ω.1 ∧
        (fun x => f (Sum.inr (zW A j x))) - anchorU n ne n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)] :
    hit A k b' b i j ≤ ∑ f : Bits (Fin ne ⊕ WD A),
      if (fun x => f (Sum.inr (xW A i x))) - anchorV n ne n ω.1 ω.2.2.1 ∈ anchorT n ne ω.1 ∧
          (fun x => f (Sum.inr (zW A j x))) - anchorU n ne n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)
      then Complex.normSq ((DA A i j b' b).afterM0 .search ω f) else 0 := by
  classical
  set P : Bits (Γ A) → Prop := fun g =>
    (fun x => g (Sum.inr (match (xW A i x) with | .inl w => w | .inr _ => .inl A.abortW))) -
        anchorV n ne n k.1 k.2.2.1 ∈ anchorT n ne k.1 ∧
      (fun x => g (Sum.inr (match (zW A j x) with | .inl w => w | .inr _ => .inl A.abortW))) -
        anchorU n ne n k.1 k.2.1 ∈ perp (anchorS n k.1) with hP
  set χ := VRp A k b j *ᵥ (VLp A k i *ᵥ psiH A k b') with hχ
  obtain ⟨ZL1, hZL⟩ : ∃ Z, Z = zg (zL k) (ML A)[i] := ⟨_, rfl⟩
  obtain ⟨ZR1, hZR⟩ : ∃ Z, Z = zg (zR k) (MR A)[j] := ⟨_, rfl⟩
  have : DecidablePred ZL1 := Classical.decPred _
  have : DecidablePred ZR1 := Classical.decPred _
  have hdL : dg (zg (zL k) (ML A)[i]) = dg ZL1 := by
    subst hZL; congr
  have hdR : dg (zg (zR k) (MR A)[j]) = dg ZR1 := by
    subst hZR; congr
  have mZL : dg ZL1 ∈ alg (gInLen (n + ne + n)) (gOutLen 1 m1) (SL A) := by
    refine dg_mem _ (fun f g h => ?_)
    have hg := on_ML hA (ML A)[i] (List.getElem_mem _)
    rw [hZL]
    revert hg
    generalize (ML A)[i] = q
    intro hg
    cases q with
    | one c U => exact Iff.rfl
    | two c₁ c₂ U => exact Iff.rfl
    | query o inp out =>
      have : f ∘ inp = g ∘ inp := funext (fun x => h _ (hg.2 _ (Or.inl ⟨x, rfl⟩)))
      show zL k o (f ∘ inp) ↔ zL k o (g ∘ inp)
      rw [this]
  have e : hit A k b' b i j = normSq (res ZR1 (res ZL1 χ)) := by
    unfold hit
    rw [hdL, hdR]
    have c : Commute (dg ZL1) (VRp A k b j) :=
      commute_alg (disj_S hA) mZL (circ_mem _ _ ((on_MR hA).take _))
    rw [hχ, ← dg_mulVec, ← dg_mulVec, mulVec_mulVec (M := dg ZL1), c.eq]
    simp only [mulVec_mulVec, mul_assoc]
  rw [e, afterM0_DA hA i j b' b k ω hω]
  have hq : ∀ f : Bits (Fin ne ⊕ WD A),
      (∀ x, ∃ w, xW A i x = .inl w) → (∀ x, ∃ w, zW A j x = .inl w) →
      (((fun x => f (Sum.inr (xW A i x))) - anchorV n ne n ω.1 ω.2.2.1 ∈ anchorT n ne ω.1 ∧
        (fun x => f (Sum.inr (zW A j x))) - anchorU n ne n ω.1 ω.2.1 ∈ perp (anchorS n ω.1)) ↔
        P (f ∘ σg A)) := by
    intro f hx hz
    have hx' : (fun x => f (Sum.inr (xW A i x))) = fun x => (f ∘ σg A) (Sum.inr
        (match (xW A i x) with | .inl w => w | .inr _ => .inl A.abortW)) := by
      funext x
      obtain ⟨w, hw⟩ := hx x
      rw [hw]
      rfl
    have hz' : (fun x => f (Sum.inr (zW A j x))) = fun x => (f ∘ σg A) (Sum.inr
        (match (zW A j x) with | .inl w => w | .inr _ => .inl A.abortW)) := by
      funext x
      obtain ⟨w, hw⟩ := hz x
      rw [hw]
      rfl
    have k1 : ω.1 = k.1 := by rw [hω]; rfl
    have k2 : ω.2.1 = k.2.1 := by rw [hω]; rfl
    have k3 : ω.2.2.1 = k.2.2.1 := by rw [hω]; rfl
    rw [hx', hz', k1, k2, k3]
  -- if one of the two gates is not the relevant query, the term vanishes
  by_cases hne : ∃ g, ZL1 g ∧ ∃ g', ZR1 g'
  swap
  · have z : res ZR1 (res ZL1 χ) = 0 := by
      funext g
      unfold res
      split_ifs with h1 h2
      · exact absurd ⟨g, h2, g, h1⟩ hne
      · rfl
      · rfl
    rw [z]
    have : normSq (0 : Bits (Γ A) → ℂ) = 0 := by simp [normSq]
    rw [this]
    refine Finset.sum_nonneg (fun f _ => ?_)
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  obtain ⟨g1, h1, g2, h2⟩ := hne
  have hML : ((MLW A).map (Gate.map (Sum.inr : W' A → Γ A)))[(i : ℕ)]? = some (ML A)[i] := by
    rw [ML_eq]; exact List.getElem?_eq_getElem i.2
  have hMR : ((MRW A).map (Gate.map (Sum.inr : W' A → Γ A)))[(j : ℕ)]? = some (MR A)[j] := by
    rw [MR_eq]; exact List.getElem?_eq_getElem j.2
  rw [List.getElem?_map] at hML hMR
  obtain ⟨qL, hqL, eqL⟩ := Option.map_eq_some_iff.1 hML
  obtain ⟨qR, hqR, eqR⟩ := Option.map_eq_some_iff.1 hMR
  have xinfo : (∀ x, ∃ w, xW A i x = .inl w) ∧
      ∀ g, ZL1 g → (fun x => g (Sum.inr (match (xW A i x) with
        | .inl w => w | .inr _ => .inl A.abortW))) - anchorV n ne n k.1 k.2.2.1 ∈
          anchorT n ne k.1 := by
    rw [hZL, ← eqL] at h1
    cases qL with
    | one c U => exact h1.elim
    | two c₁ c₂ U => exact h1.elim
    | query o inp out =>
      have ho : o = .stage0 := h1.1
      subst ho
      have hx : xW A i = fun x => .inl (inp x) := by
        unfold xW
        rw [hqL]
      refine ⟨fun x => ⟨inp x, by rw [hx]⟩, fun g hg => ?_⟩
      rw [hZL, ← eqL] at hg
      have := hg.2
      unfold C0 cosetMem at this
      rw [if_pos rfl] at this
      rw [hx]
      exact this
  have zinfo : (∀ x, ∃ w, zW A j x = .inl w) ∧
      ∀ g, ZR1 g → (fun x => g (Sum.inr (match (zW A j x) with
        | .inl w => w | .inr _ => .inl A.abortW))) - anchorU n ne n k.1 k.2.1 ∈
          perp (anchorS n k.1) := by
    rw [hZR, ← eqR] at h2
    cases qR with
    | one c U => exact h2.elim
    | two c₁ c₂ U => exact h2.elim
    | query o inp out =>
      have ho : o = .stage1 := h2.1
      subst ho
      have hz : zW A j = fun x => .inl (inp x) := by
        unfold zW
        rw [hqR]
      refine ⟨fun x => ⟨inp x, by rw [hz]⟩, fun g hg => ?_⟩
      rw [hZR, ← eqR] at hg
      have := hg.2
      unfold C1 cosetMem at this
      rw [if_neg (by decide : (1 : ZMod 2) ≠ 0)] at this
      rw [hz]
      exact this
  rw [normSq_embD P _ (fun f => hq f xinfo.1 zinfo.1) χ, normSq_res, normSq_res]
  refine Finset.sum_le_sum (fun g _ => ?_)
  by_cases a : ZR1 g
  · rw [if_pos a]
    unfold res
    by_cases b1 : ZL1 g
    · rw [if_pos b1, if_pos (show P g from ⟨xinfo.2 g b1, zinfo.2 g a⟩)]
    · rw [if_neg b1, map_zero]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  · rw [if_neg a]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

end Adv

end QubitTracking.Dev.Q713J
end

section
/-! Claim 6.19 from direct-product hardness, V: averages and asymptotics. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713J

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore
  QubitTracking.Dev.Q713I

/-! ### Averages -/

lemma av_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x))
    (inv_nonneg.2 (Nat.cast_nonneg _))

lemma av_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun x _ => h x))

lemma av_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma av_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, mul_add]

lemma av_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma av_sum {Ω J : Type*} [Fintype Ω] [Fintype J] (f : Ω → J → ℝ) :
    avg (fun x => ∑ j, f x j) = ∑ j, avg (fun x => f x j) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma av_comm {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (f : Ω → Ω' → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma av_sqrt {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x) :
    avg (fun x => Real.sqrt (f x)) ≤ Real.sqrt (avg f) := by
  refine Real.le_sqrt_of_sq_le ?_
  have c : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Ω))
    (f := fun x => Real.sqrt (f x))
  simp only [Real.sq_sqrt (h _), Finset.card_univ] at cs
  unfold avg
  rw [mul_pow]
  calc ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ x, Real.sqrt (f x)) ^ 2
      ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((Fintype.card Ω : ℝ) * ∑ x, f x) :=
        mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ x, f x := by
        field_simp

def sE (ne n m0 m1 : ℕ) : (K0 ne n × Bits (Fin m0)) × Bits (Fin m1) ≃ GSample ne n m0 m1 where
  toFun p := mkK p.1.1 p.1.2 p.2
  invFun ω := (((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1), ω.2.2.2.2.2.1), ω.2.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma av_sample {ne n m0 m1 : ℕ} (f : GSample ne n m0 m1 → ℝ) :
    avg f = avg fun k : K0 ne n => avg fun b : Bits (Fin m0) => avg fun c : Bits (Fin m1) =>
      f (mkK k b c) := by
  have h : ∑ ω, f ω = ∑ k : K0 ne n, ∑ b : Bits (Fin m0), ∑ c : Bits (Fin m1), f (mkK k b c) := by
    rw [← Equiv.sum_comp (sE ne n m0 m1) f, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  have c : Fintype.card (GSample ne n m0 m1) = Fintype.card (K0 ne n) *
      Fintype.card (Bits (Fin m0)) * Fintype.card (Bits (Fin m1)) := by
    rw [← Fintype.card_congr (sE ne n m0 m1), Fintype.card_prod, Fintype.card_prod]
  unfold avg
  rw [h, c]
  simp only [← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc]

lemma av_vb (f : Bits (Fin 1) → ℝ) : avg f = (2 : ℝ)⁻¹ * ∑ b : ZMod 2, f (vb b) := by
  unfold avg
  have h : ∑ b : Bits (Fin 1), f b = ∑ z : ZMod 2, f (vb z) :=
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm (fun z => f (vb z)) f
      (fun _ => rfl)).symm
  have c : Fintype.card (Bits (Fin 1)) = 2 := by simp
  rw [h, c, Nat.cast_ofNat]

/-! ### Normalisation of the anchor state -/

open Classical in
lemma card_anchorS {n ne : ℕ} (U : GL (Fin (n + ne + n)) (ZMod 2)) :
    (Finset.univ.filter (fun s : Bits (Fin (n + ne + n)) => s ∈ anchorS n U)).card = 2 ^ n := by
  set M : Matrix (Fin (n + ne + n)) (Fin (n + ne + n)) (ZMod 2) :=
    (U : Matrix (Fin (n + ne + n)) (Fin (n + ne + n)) (ZMod 2)) with hM
  have hle : n ≤ n + ne + n := by omega
  let fam : Fin n → Bits (Fin (n + ne + n)) := fun j i => M i (Fin.castLE hle j)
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

lemma normSq_anchorV (ne n : ℕ) (U : GL (Fin (n + ne + n)) (ZMod 2)) (u' v' : Bits (Fin n)) :
    normSq (anchorVec ne n n U u' v') = 1 := by
  classical
  have key : ∀ x : Bits (Fin ne), ∑ b, Complex.normSq (anchorVec ne n n U u' v' (x, b)) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (ne + n))⁻¹ := by
    intro x
    set c : Bits (Fin (n + ne + n)) :=
      (U : Matrix (Fin (n + ne + n)) (Fin (n + ne + n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) 0 x 0 + anchorV n ne n U v' with hc
    have e : ∀ b, Complex.normSq (anchorVec ne n n U u' v' (x, b)) =
        if b - c ∈ anchorS n U then ((2 : ℝ) ^ (ne + n))⁻¹ else 0 := by
      intro b
      have : b - (U : Matrix (Fin (n + ne + n)) (Fin (n + ne + n)) (ZMod 2)) *ᵥ
          blk (nh := n) (ns := n) 0 x 0 - anchorV n ne n U v' = b - c := by
        rw [hc, sub_sub]
      unfold anchorVec
      simp only [this]
      split_ifs
      · have s1 : ∀ z : ZMod 2, Complex.normSq (sgn z) = 1 := fun z => by
          simp [sgn, map_pow]
        rw [map_mul, s1, mul_one, map_inv₀, map_pow, Complex.normSq_ofReal,
          Real.mul_self_sqrt (by norm_num)]
      · simp
    simp only [e]
    refine (Equiv.sum_comp (Equiv.subRight c)
      (fun s => if s ∈ anchorS n U then ((2 : ℝ) ^ (ne + n))⁻¹ else 0)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_anchorS]
    simp
  unfold normSq
  rw [Fintype.sum_prod_type]
  simp only [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, ZMod.card, nsmul_eq_mul,
    pow_add]
  push_cast
  field_simp

section Adv

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

lemma init_le (ω : GSample ne n m0 m1) : normSq (A.init ω) ≤ 1 := by
  classical
  let C : Bits (Fin ne ⊕ A.W) → Prop := fun f =>
    ∀ w, (∀ j, A.vin j ≠ w) → f (Sum.inr w) = 0
  let g : Bits (Fin ne ⊕ A.W) → Bits (Fin ne) × Bits (Fin (n + ne + n)) := fun f =>
    (fun j => f (Sum.inl j), fun j => f (Sum.inr (A.vin j)))
  let F : Bits (Fin ne) × Bits (Fin (n + ne + n)) → ℝ := fun p =>
    Complex.normSq (anchorVec ne n n ω.1 ω.2.1 ω.2.2.1 p)
  have e : normSq (A.init ω) = ∑ f ∈ Finset.univ.filter C, F (g f) := by
    rw [Finset.sum_filter]
    unfold normSq
    refine Finset.sum_congr rfl (fun f _ => ?_)
    unfold MSAdv.init
    rw [map_mul]
    by_cases h : C f
    · rw [if_pos h, if_pos h, map_one, mul_one]
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  have inj : Set.InjOn g (Finset.univ.filter C : Set (Bits (Fin ne ⊕ A.W))) := by
    intro f hf f' hf' h
    rw [Finset.coe_filter] at hf hf'
    funext w
    rcases w with a | c
    · exact congrFun (congrArg Prod.fst h) a
    · by_cases hi : ∃ j, A.vin j = c
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun (congrArg Prod.snd h) j
      · rw [hf.2 c (fun j hj => hi ⟨j, hj⟩), hf'.2 c (fun j hj => hi ⟨j, hj⟩)]
  rw [e, ← Finset.sum_image inj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)) (le_of_eq ?_)
  exact normSq_anchorV ne n ω.1 ω.2.1 ω.2.2.1

lemma afterM0_le (hw : ∀ g ∈ A.g0M, g.WellFormed) (ω : GSample ne n m0 m1) :
    normSq (A.afterM0 .search ω) ≤ 1 := by
  classical
  have h : normSq (A.afterM0 .search ω) ≤
      normSq (A.gmat (gOrc .search ω) A.g0M *ᵥ A.init ω) := by
    unfold MSAdv.afterM0 normSq
    refine Finset.sum_le_sum (fun f _ => ?_)
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [map_zero]; exact Complex.normSq_nonneg _
  refine le_trans h ?_
  rw [circ_normSq A _ _ hw]
  exact init_le A ω

end Adv

/-! ### The bound for one adversary -/

section One

variable {ne n m1 : ℕ} {A : MSAdv ne n 1 m1} (hA : A.Valid .search)

noncomputable def Nk' (A : MSAdv ne n 1 m1) (k : K0 ne n) : ℝ :=
  normSq (A.afterM0 .search (mkK k (0 : Bits (Fin 1)) (0 : Bits (Fin m1))))

include hA

lemma afterM0_indep (k : K0 ne n) (b b' : Bits (Fin 1)) (c c' : Bits (Fin m1)) :
    A.afterM0 .search (mkK k b c) = A.afterM0 .search (mkK k b' c') := by
  have e : A.gmat (gOrc .search (mkK k b c)) A.g0M = A.gmat (gOrc .search (mkK k b' c')) A.g0M := by
    refine circ_congr _ _ _ (fun g hg o ho => ?_)
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have : o = .memT ∨ o = .memS := hA.c0M.2 g0 hg0 o (by cases g0 <;> exact ho)
    rcases this with rfl | rfl <;> rfl
  unfold MSAdv.afterM0
  rw [e]
  rfl

lemma beforeSplit_indep (k : K0 ne n) (b : Bits (Fin 1)) (c c' : Bits (Fin m1)) :
    A.beforeSplit .search (mkK k b c) = A.beforeSplit .search (mkK k b c') := by
  have e : A.gmat (gOrc .search (mkK k b c)) (A.g1M 0) =
      A.gmat (gOrc .search (mkK k b c')) (A.g1M 0) := by
    refine circ_congr _ _ _ (fun g hg o ho => ?_)
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have : o ≠ .stage1 := (hA.c1M 0).2 g0 hg0 o (by cases g0 <;> exact ho)
    rw [gOrc_eq, gOrc_eq]
    cases o
    · rfl
    · rfl
    · rfl
    · exact absurd rfl this
  show A.gmat (gOrc .search (mkK k b c)) (A.g1M 0) *ᵥ A.afterM0 .search (mkK k b c) =
    A.gmat (gOrc .search (mkK k b c')) (A.g1M 0) *ᵥ A.afterM0 .search (mkK k b c')
  rw [e, afterM0_indep hA k b b c c']

lemma normSq_psiH (k : K0 ne n) (b' : ZMod 2) : normSq (psiH A k b') = Nk' A k := by
  unfold psiH phi Nk'
  rw [normSq_emb0']
  show normSq (A.gmat (gOrc .search (mkK k (vb b') (0 : Bits (Fin m1)))) (A.g1M 0) *ᵥ
    A.afterM0 .search (mkK k (vb b') (0 : Bits (Fin m1)))) = _
  rw [circ_normSq A _ _ (fun g hg => ((hA.c1M 0).1 g hg).1),
    afterM0_indep hA k (vb b') 0 0 0]

lemma Nk_le (k : K0 ne n) : Nk' A k ≤ 1 :=
  afterM0_le A (fun g hg => (hA.c0M.1 g hg).1) _

lemma notAbort_K : A.notAbortProb .search = avg (Nk' A) := by
  unfold MSAdv.notAbortProb
  rw [av_sample]
  congr 1
  funext k
  have : ∀ (b : Bits (Fin 1)) (c : Bits (Fin m1)),
      normSq (A.afterM0 .search (mkK k b c)) = Nk' A k := fun b c => by
    rw [afterM0_indep hA k b 0 c 0]
    rfl
  simp only [this, av_const]

lemma del_nonneg (k : K0 ne n) (b' : ZMod 2) : 0 ≤ del A k b' := by
  rw [del_eq hA]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))))

noncomputable def Dlt (A : MSAdv ne n 1 m1) : ℝ :=
  avg fun k : K0 ne n => avg fun b' : ZMod 2 => del A k b'

open Classical in
/-- The claim's quantity, for one adversary. -/
lemma main_bound (hm1 : 1 ≤ m1) (τ : ℝ) (hτ : 0 < τ) (hΔ : Dlt A ≤ τ ^ 4) :
    (avg fun ω : GSample ne n 1 m1 =>
        avg fun b' : ZMod 2 =>
          let O := gOrc .search ω
          let ψ := A.beforeSplit .search
            (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
          let χ := A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ
            (A.gmat O (A.g2M 1) *ᵥ
              (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ ψ))))
          ∑ f : Bits (Fin ne ⊕ A.W),
            if (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧
                  f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
                (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧
                  f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)
            then Complex.normSq (χ f) else 0) ≤
      A.notAbortProb .search / 2 +
        (6 * Real.sqrt ((ML A).length * τ) + 6 * Real.sqrt ((MR A).length * τ) + 3 * τ) := by
  set E : ℝ := 6 * Real.sqrt ((ML A).length * τ) + 6 * Real.sqrt ((MR A).length * τ) with hE
  rw [av_sample]
  have perk : ∀ k : K0 ne n,
      (avg fun b : Bits (Fin 1) => avg fun c : Bits (Fin m1) => avg fun b' : ZMod 2 =>
        let O := gOrc .search (mkK k b c)
        let ψ := A.beforeSplit .search (mkK k (vb b') c)
        let χ := A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ
          (A.gmat O (A.g2M 1) *ᵥ (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ ψ))))
        ∑ f : Bits (Fin ne ⊕ A.W),
          if (∀ j, f (Sum.inr (A.b0L j)) = b j ∧ f (Sum.inr (A.b0R j)) = b j) ∧
              (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)
          then Complex.normSq (χ f) else 0) ≤
      avg fun b' : ZMod 2 => Nk' A k / 2 + E + 3 * (Real.sqrt (del A k b') / τ) := by
    intro k
    set T : ZMod 2 → ZMod 2 → Bits (Fin m1) → ℝ := fun b' b c =>
      (star (psiH A k b') ⬝ᵥ ((PL A k b * QR A k b c) *ᵥ psiH A k b')).re with hT
    have c2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [ZMod.card]; norm_num
    rw [av_vb]
    have step : ∀ b : ZMod 2,
        (avg fun c : Bits (Fin m1) => avg fun b' : ZMod 2 =>
          let O := gOrc .search (mkK k (vb b) c)
          let ψ := A.beforeSplit .search (mkK k (vb b') c)
          let χ := A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ
            (A.gmat O (A.g2M 1) *ᵥ (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ ψ))))
          ∑ f : Bits (Fin ne ⊕ A.W),
            if (∀ j, f (Sum.inr (A.b0L j)) = vb b j ∧ f (Sum.inr (A.b0R j)) = vb b j) ∧
                (∀ j, f (Sum.inr (A.b1L j)) = c j ∧ f (Sum.inr (A.b1R j)) = c j)
            then Complex.normSq (χ f) else 0) ≤
        avg fun c : Bits (Fin m1) => avg fun b' : ZMod 2 => T b' b c := by
      intro b
      refine av_mono _ _ (fun c => av_mono _ _ (fun b' => ?_))
      dsimp only
      rw [gOrc_eq, beforeSplit_indep hA k (vb b') c 0]
      exact summand hA k b b' c
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => step b))
      (by norm_num)) ?_
    have K0' : (0 : ℝ) < Fintype.card (Bits (Fin m1)) := Nat.cast_pos.2 Fintype.card_pos
    set K : ℝ := (Fintype.card (Bits (Fin m1)) : ℝ) with hK
    have e : (2 : ℝ)⁻¹ * ∑ b : ZMod 2, (avg fun c : Bits (Fin m1) =>
          avg fun b' : ZMod 2 => T b' b c) =
        avg fun b' : ZMod 2 => (2 * K)⁻¹ * ∑ b : ZMod 2, ∑ c : Bits (Fin m1), T b' b c := by
      have h1 : ∀ b : ZMod 2, (avg fun c : Bits (Fin m1) => avg fun b' : ZMod 2 => T b' b c) =
          avg fun b' : ZMod 2 => K⁻¹ * ∑ c : Bits (Fin m1), T b' b c := fun b => by
        rw [av_comm]
        rfl
      simp only [h1]
      rw [← av_sum, ← av_mul]
      congr 1
      funext b'
      rw [← Finset.mul_sum, mul_inv, mul_assoc]
    rw [e]
    refine av_mono _ _ (fun b' => ?_)
    have hψ : normSq (psiH A k b') ≤ 1 := by
      rw [normSq_psiH hA]; exact Nk_le hA k
    have h := key_bound hA hm1 τ hτ k b' hψ
    rw [← hK, normSq_psiH hA] at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 2 * K))
    rw [inv_mul_cancel_left₀ (by linarith : (2 : ℝ) * K ≠ 0)] at h'
    refine le_trans h' (le_of_eq ?_)
    rw [hE]
    ring
  have goal_eq : ∀ k : K0 ne n,
      (avg fun b : Bits (Fin 1) => avg fun c : Bits (Fin m1) => avg fun b' : ZMod 2 =>
        let O := gOrc .search (mkK k b c)
        let ψ := A.beforeSplit .search
          ((mkK k b c).1, (mkK k b c).2.1, (mkK k b c).2.2.1, (mkK k b c).2.2.2.1,
            (mkK k b c).2.2.2.2.1, fun _ => b', (mkK k b c).2.2.2.2.2.2)
        let χ := A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ
          (A.gmat O (A.g2M 1) *ᵥ (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ ψ))))
        ∑ f : Bits (Fin ne ⊕ A.W),
          if (∀ j, f (Sum.inr (A.b0L j)) = (mkK k b c).2.2.2.2.2.1 j ∧
                f (Sum.inr (A.b0R j)) = (mkK k b c).2.2.2.2.2.1 j) ∧
              (∀ j, f (Sum.inr (A.b1L j)) = (mkK k b c).2.2.2.2.2.2 j ∧
                f (Sum.inr (A.b1R j)) = (mkK k b c).2.2.2.2.2.2 j)
          then Complex.normSq (χ f) else 0) ≤
      avg fun b' : ZMod 2 => Nk' A k / 2 + E + 3 * (Real.sqrt (del A k b') / τ) :=
    fun k => perk k
  refine le_trans (av_mono _ _ goal_eq) ?_
  have e : (avg fun k : K0 ne n => avg fun b' : ZMod 2 =>
        Nk' A k / 2 + E + 3 * (Real.sqrt (del A k b') / τ)) =
      A.notAbortProb .search / 2 + E +
        3 / τ * avg (fun k : K0 ne n => avg fun b' : ZMod 2 => Real.sqrt (del A k b')) := by
    have h1 : ∀ k : K0 ne n, (avg fun b' : ZMod 2 =>
          Nk' A k / 2 + E + 3 * (Real.sqrt (del A k b') / τ)) =
        (1 / 2) * Nk' A k + E + 3 / τ * avg (fun b' : ZMod 2 => Real.sqrt (del A k b')) := by
      intro k
      rw [av_add, av_const, ← av_mul (3 / τ)]
      congr 1
      · ring
      · congr 1
        funext b'
        ring
    simp only [h1]
    rw [av_add, av_add, av_const, av_mul, av_mul, notAbort_K hA]
    ring
  rw [e]
  have j : avg (fun k : K0 ne n => avg fun b' : ZMod 2 => Real.sqrt (del A k b')) ≤ τ ^ 2 := by
    refine le_trans (av_mono _ _ (fun k => av_sqrt _ (fun b' => del_nonneg hA k b'))) ?_
    refine le_trans (av_sqrt _ (fun k => av_nonneg _ (fun b' => del_nonneg hA k b'))) ?_
    rw [Real.sqrt_le_left (sq_nonneg _), ← pow_mul]
    exact hΔ
  have j' := mul_le_mul_of_nonneg_left j (show (0 : ℝ) ≤ 3 / τ from by positivity)
  have e3 : 3 / τ * τ ^ 2 = 3 * τ := by
    field_simp
  linarith

/-- `⟨ψ|W_L W_R ψ⟩`, averaged, is at most the number of terms times the best direct product. -/
lemma Dlt_le (M : ℝ)
    (hM : ∀ (i : Fin (ML A).length) (j : Fin (MR A).length) (b' b : ZMod 2),
      dpP (ne := ne) (n := n) (DA A i j b' b) (Equiv.refl (WD A)) (xW A i) (zW A j) ≤ M) :
    Dlt A ≤ 2 * (ML A).length * (MR A).length * M := by
  classical
  have term : ∀ (b' b : ZMod 2) (i : Fin (ML A).length) (j : Fin (MR A).length),
      avg (fun k : K0 ne n => hit A k b' b i j) ≤ M := by
    intro b' b i j
    refine le_trans ?_ (hM i j b' b)
    unfold dpP
    rw [av_sample]
    refine av_mono _ _ (fun k => ?_)
    have : ∀ (x y : Bits (Fin 0)), mkK (m0 := 0) (m1 := 0) k x y =
        mkK k (0 : Bits (Fin 0)) (0 : Bits (Fin 0)) := fun x y => by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp only [this, av_const]
    exact hit_le hA k b' b i j _ rfl
  have e : Dlt A = avg fun b' : ZMod 2 => ∑ b : ZMod 2, ∑ i : Fin (ML A).length,
      ∑ j : Fin (MR A).length, avg (fun k : K0 ne n => hit A k b' b i j) := by
    unfold Dlt
    rw [av_comm]
    congr 1
    funext b'
    simp only [del_eq hA]
    rw [av_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [av_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [av_sum]
  rw [e]
  have h : ∀ b' : ZMod 2, (∑ b : ZMod 2, ∑ i : Fin (ML A).length,
      ∑ j : Fin (MR A).length, avg (fun k : K0 ne n => hit A k b' b i j)) ≤
      2 * (ML A).length * (MR A).length * M := by
    intro b'
    refine le_trans (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => term b' b i j)))) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine le_trans (av_mono _ _ h) (le_of_eq ?_)
  rw [av_const]

end One

/-! ### Closure properties -/

lemma pb_const (c : ℕ) : PPADSIS.SubexpSIS.PolyBounded (fun _ => c) :=
  ⟨c, fun l => le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) c)⟩

lemma pb_add (p q : ℕ → ℕ) (hp : PPADSIS.SubexpSIS.PolyBounded p)
    (hq : PPADSIS.SubexpSIS.PolyBounded q) :
    PPADSIS.SubexpSIS.PolyBounded (fun l => p l + q l) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a + b + 1, fun l => ?_⟩
  have h1 : (l + 2) ^ a ≤ (l + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (l + 2) ^ b ≤ (l + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * (l + 2) ^ (a + b) ≤ (l + 2) ^ (a + b + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  show p l + q l ≤ (l + 2) ^ (a + b + 1)
  linarith [ha l, hb l]

lemma pb_mul (p q : ℕ → ℕ) (hp : PPADSIS.SubexpSIS.PolyBounded p)
    (hq : PPADSIS.SubexpSIS.PolyBounded q) :
    PPADSIS.SubexpSIS.PolyBounded (fun l => p l * q l) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a + b, fun l => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha l) (hb l)

lemma ng_add (f g : ℕ → ℝ) (hf : PPADSIS.SubexpSIS.Negligible f)
    (hg : PPADSIS.SubexpSIS.Negligible g) :
    PPADSIS.SubexpSIS.Negligible (fun l => f l + g l) := by
  refine ⟨fun l => add_nonneg (hf.1 l) (hg.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + 1) (by linarith)
  obtain ⟨b, hb⟩ := hg.2 (c + 1) (by linarith)
  refine ⟨max (max a b) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have l0 : (0 : ℝ) < l := by linarith
  have x := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have y := hb l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl)
  have e : (l : ℝ) ^ (-c) = l * (l : ℝ) ^ (-(c + 1)) := by
    rw [show -c = 1 + -(c + 1) by ring, Real.rpow_add l0, Real.rpow_one]
  rw [e]
  have := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg l0.le (-(c + 1)))
  linarith

lemma ng_poly (p : ℕ → ℕ) (hp : PPADSIS.SubexpSIS.PolyBounded p) (f : ℕ → ℝ)
    (hf : PPADSIS.SubexpSIS.Negligible f) :
    PPADSIS.SubexpSIS.Negligible (fun l => (p l : ℝ) * f l) := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨fun l => mul_nonneg (Nat.cast_nonneg _) (hf.1 l), fun c hc => ?_⟩
  obtain ⟨l0, hl⟩ := hf.2 (c + (2 * a : ℕ)) (by positivity)
  refine ⟨max l0 2, fun l hll => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hll
  have lpos : (0 : ℝ) < l := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hp' : p l ≤ l ^ (2 * a) := by
    refine le_trans (ha l) ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ a
    have := Nat.mul_le_mul_right l h2
    rw [sq]
    omega
  have hpR : (p l : ℝ) ≤ (l : ℝ) ^ (2 * a) := by exact_mod_cast hp'
  have x := hl l (le_trans (le_max_left _ _) hll)
  refine le_trans (mul_le_mul hpR x (hf.1 l) (pow_nonneg lpos.le _)) (le_of_eq ?_)
  rw [← Real.rpow_natCast (l : ℝ) (2 * a), ← Real.rpow_add lpos]
  congr 1
  ring

lemma ng_sqrt (ν : ℕ → ℝ) (h : PPADSIS.SubexpSIS.Negligible ν) :
    PPADSIS.SubexpSIS.Negligible (fun l => Real.sqrt (ν l)) := by
  refine ⟨fun _ => Real.sqrt_nonneg _, fun c hc => ?_⟩
  obtain ⟨l0, hl⟩ := h.2 (c * 2) (mul_pos hc two_pos)
  refine ⟨l0, fun l hll => ?_⟩
  have h0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have e : (l : ℝ) ^ (-(c * 2)) = ((l : ℝ) ^ (-c)) ^ 2 := by
    rw [← neg_mul, Real.rpow_mul h0, Real.rpow_two]
  rw [Real.sqrt_le_left (Real.rpow_nonneg h0 _), ← e]
  exact hl l hll

lemma ng_half : PPADSIS.SubexpSIS.Negligible (fun l => (1 / 2 : ℝ) ^ l) := by
  refine ⟨fun l => by positivity, fun c _ => ?_⟩
  set k := ⌈c⌉₊ with hk
  have t := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (1 / 2 : ℝ))
    (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨l0, hl⟩ := Filter.eventually_atTop.1 (t.eventually_le_const (zero_lt_one' ℝ))
  refine ⟨max l0 1, fun l hll => ?_⟩
  have h1 : 1 ≤ l := le_trans (le_max_right _ _) hll
  have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have lpos : (0 : ℝ) < l := by linarith
  have x := hl l (le_trans (le_max_left _ _) hll)
  have y : (1 / 2 : ℝ) ^ l ≤ ((l : ℝ) ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (pow_pos lpos _), mul_comm]
    exact x
  refine le_trans y ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg lpos.le]
  exact Real.rpow_le_rpow_of_exponent_le h1' (neg_le_neg (Nat.le_ceil c))

open Classical in
/-- **Direct-product hardness for the anchor state**: the statement that Claim 6.19 is reduced to. -/
def DPHard : Prop :=
  ∀ (n ne : ℕ → ℕ), PPADSIS.SubexpSIS.PolyBounded n → PPADSIS.SubexpSIS.PolyBounded ne →
    (∀ l, l ≤ n l) → ∀ (A : (l : ℕ) → MSAdv (ne l) (n l) 0 0),
    MSEfficient (m0 := fun _ => 0) (m1 := fun _ => 0) A .search →
    (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) →
    ∀ (x z : (l : ℕ) → Fin (n l + ne l + n l) → (A l).W),
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 0 0 =>
            ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
              if (fun k => f (Sum.inr (x l k))) - anchorV (n l) (ne l) (n l) ω.1 ω.2.2.1 ∈
                    anchorT (n l) (ne l) ω.1 ∧
                  (fun k => f (Sum.inr (z l k))) - anchorU (n l) (ne l) (n l) ω.1 ω.2.1 ∈
                    perp (anchorS (n l) ω.1)
              then Complex.normSq ((A l).afterM0 .search ω f) else 0) /
          (A l).notAbortProb .search ≤ ν l

end QubitTracking.Dev.Q713J

namespace QubitTracking

open QubitTracking.Dev.Q713J

open Classical in
/-- Claim 6.19 from direct-product hardness. -/
theorem chk_claim_6_19_of (H : DPHard) (n ne m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm1 : PPADSIS.SubexpSIS.PolyBounded m1)
    (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l)) (hA : MSEfficient (m0 := fun _ => 1) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
            avg fun b' : ZMod 2 =>
              let O := gOrc .search ω
              let ψ := (A l).beforeSplit .search
                (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
              let χ := (A l).gmat O (A l).g1R *ᵥ ((A l).gmat O (A l).g1L *ᵥ
                ((A l).gmat O ((A l).g2M 1) *ᵥ
                  ((A l).gmat O (A l).g0R *ᵥ ((A l).gmat O (A l).g0L *ᵥ ψ))))
              ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
                if (∀ j, f (Sum.inr ((A l).b0L j)) = ω.2.2.2.2.2.1 j ∧
                      f (Sum.inr ((A l).b0R j)) = ω.2.2.2.2.2.1 j) ∧
                    (∀ j, f (Sum.inr ((A l).b1L j)) = ω.2.2.2.2.2.2 j ∧
                      f (Sum.inr ((A l).b1R j)) = ω.2.2.2.2.2.2 j)
                then Complex.normSq (χ f) else 0) /
          (A l).notAbortProb .search ≤
        1 / 2 + ν l := by
  obtain ⟨q, hq, hsize⟩ := hA
  obtain ⟨p, hp, hpN⟩ := hε'
  have hV : ∀ l, (A l).Valid .search := fun l => (hsize l).1
  have hN : ∀ l, 0 < (A l).notAbortProb .search := by
    intro l
    have h := hpN l
    have h0 : 0 ≤ (A l).notAbortProb .search := by
      rw [notAbort_K (hV l)]
      exact av_nonneg _ (fun k => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    refine lt_of_le_of_ne h0 (fun e => ?_)
    rw [← e, mul_zero] at h
    linarith
  have hN1 : ∀ l, (A l).notAbortProb .search ≤ 1 := by
    intro l
    rw [notAbort_K (hV l)]
    refine le_trans (av_mono _ _ (fun k => Nk_le (hV l) k)) (le_of_eq (av_const 1))
  set KL : ℕ → ℕ := fun l => 2 * q l + 1 with hKL
  set KR : ℕ → ℕ := fun l => 2 * q l + m1 l with hKR
  have hlenL : ∀ l, (ML (A l)).length ≤ KL l := by
    intro l
    have h := (hsize l).2
    unfold MSAdv.size at h
    rw [ML_len]
    simp only [hKL]
    omega
  have hlenR : ∀ l, (MR (A l)).length ≤ KR l := by
    intro l
    have h := (hsize l).2
    unfold MSAdv.size at h
    have : ((A l).g2M 1).length ≤ max ((A l).g2M 0).length ((A l).g2M 1).length :=
      le_max_right _ _
    rw [MR_len]
    simp only [hKR]
    omega
  -- the best direct-product adversary for each `l`
  have pick : ∀ l, ∃ t : Fin (KL l) × Fin (KR l + 1) × ZMod 2 × ZMod 2,
      ∀ t' : Fin (KL l) × Fin (KR l + 1) × ZMod 2 × ZMod 2,
        dpP (DA (A l) t'.1 t'.2.1 t'.2.2.1 t'.2.2.2) (Equiv.refl (WD (A l)))
            (xW (A l) t'.1) (zW (A l) t'.2.1) ≤
          dpP (DA (A l) t.1 t.2.1 t.2.2.1 t.2.2.2) (Equiv.refl (WD (A l)))
            (xW (A l) t.1) (zW (A l) t.2.1) := by
    intro l
    have : Nonempty (Fin (KL l) × Fin (KR l + 1) × ZMod 2 × ZMod 2) :=
      ⟨(⟨0, by simp only [hKL]; omega⟩, ⟨0, by omega⟩, 0, 0)⟩
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ
      (fun t : Fin (KL l) × Fin (KR l + 1) × ZMod 2 × ZMod 2 =>
        dpP (DA (A l) t.1 t.2.1 t.2.2.1 t.2.2.2) (Equiv.refl (WD (A l)))
          (xW (A l) t.1) (zW (A l) t.2.1)) Finset.univ_nonempty
    exact ⟨t, fun t' => ht t' (Finset.mem_univ _)⟩
  choose t ht using pick
  set B : (l : ℕ) → MSAdv (ne l) (n l) 0 0 := fun l =>
    DA (A l) (t l).1 (t l).2.1 (t l).2.2.1 (t l).2.2.2 with hB
  have hBN : ∀ l, (B l).notAbortProb .search = (A l).notAbortProb .search := by
    intro l
    show (DA (A l) (t l).1 (t l).2.1 (t l).2.2.1 (t l).2.2.2).notAbortProb .search = _
    rw [DA_notAbort (hV l) _ _ _ _ (Nk' (A l)) (fun k => normSq_psiH (hV l) k _), av_sample,
      notAbort_K (hV l)]
    congr 1
    funext k
    have e : ∀ (x y : Bits (Fin 0)),
        Nk' (A l) ((mkK (m0 := 0) (m1 := 0) k x y).1, (mkK (m0 := 0) (m1 := 0) k x y).2.1,
          (mkK (m0 := 0) (m1 := 0) k x y).2.2.1, (mkK (m0 := 0) (m1 := 0) k x y).2.2.2.1,
          (mkK (m0 := 0) (m1 := 0) k x y).2.2.2.2.1) = Nk' (A l) k := fun _ _ => rfl
    simp only [e, av_const]
  have hBeff : MSEfficient (m0 := fun _ => 0) (m1 := fun _ => 0) B .search := by
    refine ⟨fun l => 25 * q l + 5 * m1 l + 5,
      pb_add _ _ (pb_add _ _ (pb_mul _ _ (pb_const 25) hq) (pb_mul _ _ (pb_const 5) hm1))
        (pb_const 5), fun l => ⟨DA_valid (hV l) _ _ _ _, ?_⟩⟩
    refine le_trans (DA_size (A l) _ _ _ _) ?_
    have h := (hsize l).2
    unfold MSAdv.size at h
    have e1 : (MLW (A l)).length = (ML (A l)).length := by
      rw [← ML_eq, List.length_map]
    have e2 : (MRW (A l)).length = (MR (A l)).length := by
      rw [← MR_eq, List.length_map]
    have h1 := hlenL l
    have h2 := hlenR l
    simp only [hKL, hKR] at h1 h2
    have : ((A l).g1M 0).length ≤ max ((A l).g1M 0).length ((A l).g1M 1).length :=
      le_max_left _ _
    rw [e1, e2]
    show _ ≤ 25 * q l + 5 * m1 l + 5
    omega
  obtain ⟨μ, hμ, hμb⟩ := H n ne hn hne hnl B hBeff
    ⟨p, hp, fun l => by rw [hBN]; exact hpN l⟩
    (fun l => xW (A l) (t l).1) (fun l => zW (A l) (t l).2.1)
  have best : ∀ l, dpP (DA (A l) (t l).1 (t l).2.1 (t l).2.2.1 (t l).2.2.2)
      (Equiv.refl (WD (A l))) (xW (A l) (t l).1) (zW (A l) (t l).2.1) ≤ μ l := by
    intro l
    have h := hμb l
    rw [hBN l, div_le_iff₀ (hN l)] at h
    refine le_trans ?_ (le_trans h (mul_le_of_le_one_right (hμ.1 l) (hN1 l)))
    exact le_of_eq rfl
  set Δb : ℕ → ℝ := fun l => ((2 * KL l * KR l : ℕ) : ℝ) * μ l + (1 / 2 : ℝ) ^ l with hΔb
  set τ : ℕ → ℝ := fun l => Real.sqrt (Real.sqrt (Δb l)) with hτ
  have hΔpos : ∀ l, 0 < Δb l := fun l =>
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (hμ.1 l)) (by positivity)
  have hτpos : ∀ l, 0 < τ l := fun l => Real.sqrt_pos.2 (Real.sqrt_pos.2 (hΔpos l))
  have hτ4 : ∀ l, τ l ^ 4 = Δb l := by
    intro l
    rw [show τ l ^ 4 = (τ l ^ 2) ^ 2 by ring]
    simp only [hτ]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hΔpos l).le]
  have pbKL : PPADSIS.SubexpSIS.PolyBounded KL :=
    pb_add _ _ (pb_mul _ _ (pb_const 2) hq) (pb_const 1)
  have pbKR : PPADSIS.SubexpSIS.PolyBounded KR :=
    pb_add _ _ (pb_mul _ _ (pb_const 2) hq) hm1
  have ngΔ : PPADSIS.SubexpSIS.Negligible Δb :=
    ng_add _ _ (ng_poly _ (pb_mul _ _ (pb_mul _ _ (pb_const 2) pbKL) pbKR) μ hμ) ng_half
  have ngτ : PPADSIS.SubexpSIS.Negligible τ := ng_sqrt _ (ng_sqrt _ ngΔ)
  set E : ℕ → ℝ := fun l => (p l : ℝ) *
    (((6 : ℕ) : ℝ) * Real.sqrt ((KL l : ℝ) * τ l) +
      ((6 : ℕ) : ℝ) * Real.sqrt ((KR l : ℝ) * τ l) + ((3 : ℕ) : ℝ) * τ l) with hE
  have ngE : PPADSIS.SubexpSIS.Negligible E :=
    ng_poly p hp _ (ng_add _ _ (ng_add _ _
      (ng_poly _ (pb_const 6) _ (ng_sqrt _ (ng_poly _ pbKL τ ngτ)))
      (ng_poly _ (pb_const 6) _ (ng_sqrt _ (ng_poly _ pbKR τ ngτ))))
      (ng_poly _ (pb_const 3) τ ngτ))
  set S : ℕ → ℝ := fun l =>
    (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
        avg fun b' : ZMod 2 =>
          let O := gOrc .search ω
          let ψ := (A l).beforeSplit .search
            (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
          let χ := (A l).gmat O (A l).g1R *ᵥ ((A l).gmat O (A l).g1L *ᵥ
            ((A l).gmat O ((A l).g2M 1) *ᵥ
              ((A l).gmat O (A l).g0R *ᵥ ((A l).gmat O (A l).g0L *ᵥ ψ))))
          ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
            if (∀ j, f (Sum.inr ((A l).b0L j)) = ω.2.2.2.2.2.1 j ∧
                  f (Sum.inr ((A l).b0R j)) = ω.2.2.2.2.2.1 j) ∧
                (∀ j, f (Sum.inr ((A l).b1L j)) = ω.2.2.2.2.2.2 j ∧
                  f (Sum.inr ((A l).b1R j)) = ω.2.2.2.2.2.2 j)
            then Complex.normSq (χ f) else 0) /
      (A l).notAbortProb .search with hS
  have main : ∀ l, 1 ≤ l → S l ≤ 1 / 2 + E l := by
    intro l hl
    have hΔ : Dlt (A l) ≤ τ l ^ 4 := by
      rw [hτ4]
      have h := Dlt_le (hV l) (μ l) (fun i j b' b => by
        have hi : (i : ℕ) < KL l := lt_of_lt_of_le i.2 (hlenL l)
        have hj : (j : ℕ) < KR l + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le j.2 (hlenR l))
        exact le_trans (ht l (⟨i, hi⟩, ⟨j, hj⟩, b', b)) (best l))
      refine le_trans h ?_
      have : ((2 * (ML (A l)).length * (MR (A l)).length : ℕ) : ℝ) ≤
          ((2 * KL l * KR l : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hlenL l)) (hlenR l)
      have h2 := mul_le_mul_of_nonneg_right this (hμ.1 l)
      have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
      push_cast at h2
      simp only [hΔb]
      push_cast
      linarith
    have h := main_bound (hV l) (hm1pos l hl) (τ l) (hτpos l) hΔ
    set X : ℝ := 6 * Real.sqrt ((ML (A l)).length * τ l) +
      6 * Real.sqrt ((MR (A l)).length * τ l) + 3 * τ l with hX
    set Y : ℝ := 6 * Real.sqrt ((KL l : ℝ) * τ l) + 6 * Real.sqrt ((KR l : ℝ) * τ l) +
      3 * τ l with hY
    have hXY : X ≤ Y := by
      have a : Real.sqrt ((ML (A l)).length * τ l) ≤ Real.sqrt ((KL l : ℝ) * τ l) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hlenL l)
          (hτpos l).le)
      have b : Real.sqrt ((MR (A l)).length * τ l) ≤ Real.sqrt ((KR l : ℝ) * τ l) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hlenR l)
          (hτpos l).le)
      rw [hX, hY]
      linarith
    have hY0 : 0 ≤ Y := by
      have := (hτpos l).le
      positivity
    have hEY : E l = (p l : ℝ) * Y := by
      simp only [hE, hY, Nat.cast_ofNat]
    have hpY : Y ≤ E l * (A l).notAbortProb .search := by
      rw [hEY]
      have := mul_le_mul_of_nonneg_left (hpN l) hY0
      calc Y = Y * 1 := (mul_one _).symm
        _ ≤ Y * ((p l : ℝ) * (A l).notAbortProb .search) := this
        _ = (p l : ℝ) * Y * (A l).notAbortProb .search := by ring
    simp only [hS]
    rw [div_le_iff₀ (hN l)]
    refine le_trans h ?_
    have e : (1 / 2 + E l) * (A l).notAbortProb .search =
        (A l).notAbortProb .search / 2 + E l * (A l).notAbortProb .search := by ring
    rw [e]
    linarith
  refine ⟨fun l => if l = 0 then |S 0| else E l, ⟨fun l => ?_, fun c hc => ?_⟩, fun l => ?_⟩
  · dsimp only
    split_ifs
    · exact abs_nonneg _
    · exact ngE.1 l
  · obtain ⟨l0, hl⟩ := ngE.2 c hc
    refine ⟨max l0 1, fun l hll => ?_⟩
    have h1 : l ≠ 0 := by
      have := le_trans (le_max_right l0 1) hll
      omega
    dsimp only
    rw [if_neg h1]
    exact hl l (le_trans (le_max_left _ _) hll)
  · show S l ≤ 1 / 2 + (if l = 0 then |S 0| else E l)
    split_ifs with h0
    · subst h0
      have := le_abs_self (S 0)
      linarith
    · exact main l (Nat.one_le_iff_ne_zero.2 h0)

end QubitTracking
end

section
/-! Claim 6.19, from direct-product hardness of the anchor state. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking

open Classical in
theorem chk_claim_6_19 (n ne m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm1 : PPADSIS.SubexpSIS.PolyBounded m1)
    (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l)) (hA : MSEfficient (m0 := fun _ => 1) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
            avg fun b' : ZMod 2 =>
              let O := gOrc .search ω
              let ψ := (A l).beforeSplit .search
                (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
              let χ := (A l).gmat O (A l).g1R *ᵥ ((A l).gmat O (A l).g1L *ᵥ
                ((A l).gmat O ((A l).g2M 1) *ᵥ
                  ((A l).gmat O (A l).g0R *ᵥ ((A l).gmat O (A l).g0L *ᵥ ψ))))
              ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
                if (∀ j, f (Sum.inr ((A l).b0L j)) = ω.2.2.2.2.2.1 j ∧
                      f (Sum.inr ((A l).b0R j)) = ω.2.2.2.2.2.1 j) ∧
                    (∀ j, f (Sum.inr ((A l).b1L j)) = ω.2.2.2.2.2.2 j ∧
                      f (Sum.inr ((A l).b1R j)) = ω.2.2.2.2.2.2 j)
                then Complex.normSq (χ f) else 0) /
          (A l).notAbortProb .search ≤
        1 / 2 + ν l :=

  chk_claim_6_19_of
    (fun n ne hn hne hnl A hA hε x z => anchor_direct_product n ne hn hne hnl A hA hε x z)
    n ne m1 hn hne hm1 hnl hm1pos A hA hε'

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_claim_6_19 := @QubitTracking.chk_claim_6_19
