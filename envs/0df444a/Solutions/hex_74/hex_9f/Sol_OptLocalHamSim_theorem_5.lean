-- Prove2me | solution 1 for OptLocalHamSim.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:22:19.355174+00:00
-- url     : https://prove2.me/submissions/b3460a00-0a9b-4591-80ea-09766f6a3f70

import Mathlib
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Theorems.hex_cc.hex_07.Thm_OptLocalHamSim_lcu_block_encoding
import Theorems.hex_f4.hex_f7.Thm_OptLocalHamSim_lemma_7
import Theorems.hex_2a.hex_30.Thm_OptLocalHamSim_lemma_10
import Theorems.hex_5f.hex_69.Thm_OptLocalHamSim_lemma_15
import Definitions.hex_6f.hex_0b.Def_OptLocalHamSim_oaaCircuit

section
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T16

open OptLocalHamSim ConstDepthUnitary

/-! ### Extending an operator on a subset of the qubits by the identity -/

section Lift

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

open Classical in
/-- `A ⊗ I`, where `A` acts on the qubits `α`, placed inside `β` by `f`. -/
noncomputable def lift (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    Matrix (β → Bool) (β → Bool) ℂ :=
  Matrix.of fun u v => if ∀ i, i ∉ Set.range f → u i = v i then A (u ∘ f) (v ∘ f) else 0

open Classical in
lemma lift_apply (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) (u v : β → Bool) :
    lift f A u v = if ∀ i, i ∉ Set.range f → u i = v i then A (u ∘ f) (v ∘ f) else 0 := rfl

lemma extend_comp_self {f : α → β} (hf : Function.Injective f) (a : α → Bool) (u : β → Bool) :
    Function.extend f a u ∘ f = a := by
  funext x
  exact hf.extend_apply a u x

lemma extend_off {f : α → β} (a : α → Bool) (u : β → Bool) {i : β} (hi : i ∉ Set.range f) :
    Function.extend f a u i = u i :=
  Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi)

lemma extend_eq_of {f : α → β} (hf : Function.Injective f) {z u : β → Bool}
    (h : ∀ i, i ∉ Set.range f → u i = z i) : Function.extend f (z ∘ f) u = z := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hi
    rw [hf.extend_apply]
    rfl
  · rw [extend_off _ _ hi, h i hi]

lemma lift_mul {f : α → β} (hf : Function.Injective f) (A B : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (A * B) = lift f A * lift f B := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  have hinj : Function.Injective fun a : α → Bool => Function.extend f a u := by
    intro a b hab
    have := congrArg (fun w => w ∘ f) hab
    simpa only [extend_comp_self hf] using this
  have key : ∑ a : α → Bool, lift f A u (Function.extend f a u) *
      lift f B (Function.extend f a u) v = ∑ z, lift f A u z * lift f B z v := by
    refine Fintype.sum_of_injective _ hinj _ _ ?_ (fun _ => rfl)
    intro z hz
    have : ¬ ∀ i, i ∉ Set.range f → u i = z i := fun h => hz ⟨z ∘ f, extend_eq_of hf h⟩
    rw [lift_apply, if_neg this, zero_mul]
  rw [← key]
  have h1 : ∀ a : α → Bool, ∀ i, i ∉ Set.range f → u i = Function.extend f a u i :=
    fun a i hi => (extend_off a u hi).symm
  have h2 : ∀ a : α → Bool, (∀ i, i ∉ Set.range f → Function.extend f a u i = v i) ↔
      (∀ i, i ∉ Set.range f → u i = v i) := by
    intro a
    constructor <;> intro h i hi
    · rw [← extend_off a u hi]; exact h i hi
    · rw [extend_off a u hi]; exact h i hi
  simp only [lift_apply, h2, extend_comp_self hf]
  by_cases h : ∀ i, i ∉ Set.range f → u i = v i
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_pos (h1 a), if_pos h]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg h, mul_zero]

lemma lift_one (f : α → β) : lift f 1 = 1 := by
  classical
  ext u v
  rw [lift_apply]
  by_cases h : u = v
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with h1
    · refine Matrix.one_apply_ne fun h2 => h ?_
      funext i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hi
        exact congrFun h2 x
      · exact h1 i hi
    · rfl

lemma lift_add (f : α → β) (A B : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (A + B) = lift f A + lift f B := by
  ext u v
  simp only [Matrix.add_apply, lift_apply]
  split_ifs <;> simp

lemma lift_smul (f : α → β) (c : ℂ) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (c • A) = c • lift f A := by
  ext u v
  simp only [Matrix.smul_apply, lift_apply]
  split_ifs <;> simp

lemma lift_conjTranspose (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f Aᴴ = (lift f A)ᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, lift_apply]
  by_cases h : ∀ i, i ∉ Set.range f → u i = v i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

noncomputable def liftHom (f : α → β) (hf : Function.Injective f) :
    Matrix (α → Bool) (α → Bool) ℂ →⋆ₐ[ℂ] Matrix (β → Bool) (β → Bool) ℂ where
  toFun := lift f
  map_one' := lift_one f
  map_mul' := lift_mul hf
  map_zero' := by
    have := lift_smul f 0 (0 : Matrix (α → Bool) (α → Bool) ℂ)
    rwa [zero_smul, zero_smul] at this
  map_add' := lift_add f
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, lift_smul, lift_one]
  map_star' A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact lift_conjTranspose f A

@[simp] lemma liftHom_apply (f : α → β) (hf : Function.Injective f)
    (A : Matrix (α → Bool) (α → Bool) ℂ) : liftHom f hf A = lift f A := rfl

noncomputable local instance instCStarM (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

lemma lift_unitary {f : α → β} (hf : Function.Injective f) {A : Matrix (α → Bool) (α → Bool) ℂ}
    (hA : A ∈ unitary (Matrix (α → Bool) (α → Bool) ℂ)) :
    lift f A ∈ unitary (Matrix (β → Bool) (β → Bool) ℂ) :=
  Unitary.map_mem (liftHom f hf) hA

open Classical in
lemma lift_mul_disjoint {α' : Type} [Fintype α'] [DecidableEq α'] {f : α → β} {g : α' → β}
    (hf : Function.Injective f) (hd : ∀ x y, f x ≠ g y)
    (A : Matrix (α → Bool) (α → Bool) ℂ) (B : Matrix (α' → Bool) (α' → Bool) ℂ) (x y : β → Bool) :
    (lift f A * lift g B) x y =
      if ∀ i, i ∉ Set.range f → i ∉ Set.range g → x i = y i then
        A (x ∘ f) (y ∘ f) * B (x ∘ g) (y ∘ g) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.extend f (y ∘ f) x)]
  · have h1 : ∀ i, i ∉ Set.range f → x i = Function.extend f (y ∘ f) x i :=
      fun i hi => (extend_off _ _ hi).symm
    have h2 : (∀ i, i ∉ Set.range g → Function.extend f (y ∘ f) x i = y i) ↔
        (∀ i, i ∉ Set.range f → i ∉ Set.range g → x i = y i) := by
      constructor
      · intro h i hif hig
        rw [h1 i hif]; exact h i hig
      · intro h i hig
        by_cases hif : i ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hif
          rw [hf.extend_apply]
          rfl
        · rw [extend_off _ _ hif]; exact h i hif hig
    have h3 : Function.extend f (y ∘ f) x ∘ g = x ∘ g := by
      funext a
      exact extend_off _ _ fun ⟨b, hb⟩ => hd b a hb
    rw [lift_apply, lift_apply, if_pos h1, extend_comp_self hf, h3]
    simp only [h2]
    split_ifs <;> simp
  · intro z _ hz
    rw [lift_apply, lift_apply]
    split_ifs with h1 h2
    · refine absurd ?_ hz
      funext i
      by_cases hif : i ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hif
        rw [hf.extend_apply]
        exact h2 (f a) fun ⟨b, hb⟩ => hd a b hb.symm
      · rw [extend_off _ _ hif]; exact (h1 i hif).symm
    all_goals simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma lift_commute {α' : Type} [Fintype α'] [DecidableEq α'] {f : α → β} {g : α' → β}
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ x y, f x ≠ g y)
    (A : Matrix (α → Bool) (α → Bool) ℂ) (B : Matrix (α' → Bool) (α' → Bool) ℂ) :
    Commute (lift f A) (lift g B) := by
  classical
  ext x y
  rw [lift_mul_disjoint hf hd, lift_mul_disjoint hg (fun a b h => hd b a h.symm)]
  refine if_congr ?_ (mul_comm _ _) rfl
  exact ⟨fun h i h1 h2 => h i h2 h1, fun h i h1 h2 => h i h2 h1⟩

end Lift

/-! ### Circuits -/

section Gates

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

lemma submatrix_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix n n ℂ} (hA : A ∈ unitary (Matrix n n ℂ)) :
    A.submatrix e e ∈ unitary (Matrix m m ℂ) := by
  rw [Unitary.mem_iff] at hA ⊢
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv] at hA ⊢
  rw [hA.1, hA.2]
  exact ⟨Matrix.submatrix_one_equiv e, Matrix.submatrix_one_equiv e⟩

/-- Every one- or two-qubit gate is a small unitary placed on its support. -/
lemma gate_form (g : Gate W) (hg : g.IsStandard) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (f : α → W)
      (A : Matrix (α → Bool) (α → Bool) ℂ), Function.Injective f ∧
      Set.range f = (g.support : Set W) ∧ A ∈ unitary (Matrix (α → Bool) (α → Bool) ℂ) ∧
      g.matrix = lift f A := by
  classical
  cases g with
  | one q u =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => q,
      (u : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool),
      fun _ _ _ => rfl, ?_, submatrix_unitary _ u.2, ?_⟩
    · simp [Gate.support]
    · ext x y
      rw [lift_apply]
      simp only [Gate.matrix, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      simp [eq_comm]
  | two p q h u =>
    let e : (Bool → Bool) ≃ Bool × Bool :=
      { toFun := fun a => (a false, a true)
        invFun := fun x b => cond b x.2 x.1
        left_inv := fun a => by funext b; cases b <;> rfl
        right_inv := fun x => rfl }
    refine ⟨Bool, inferInstance, inferInstance, fun b => cond b q p,
      (u : Matrix (Bool × Bool) (Bool × Bool) ℂ).submatrix e e, ?_, ?_,
      submatrix_unitary _ u.2, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all [eq_comm]
    · ext w
      simp [Gate.support, eq_comm, or_comm]
    · ext x y
      rw [lift_apply]
      simp only [Gate.matrix, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro H i hi
        refine H i (fun hc => hi ⟨false, hc.symm⟩) (fun hc => hi ⟨true, hc.symm⟩)
      · intro H i h1 h2
        refine H i ?_
        rintro ⟨b, hb⟩
        cases b
        · exact h1 hb.symm
        · exact h2 hb.symm
  | fanout c T hc hT => exact hg.elim

lemma gate_unitary (g : Gate W) (hg : g.IsStandard) :
    g.matrix ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  obtain ⟨α, _, _, f, A, hf, _, hA, h⟩ := gate_form g hg
  rw [h]
  exact lift_unitary hf hA

lemma gate_commute (g g' : Gate W) (hg : g.IsStandard) (hg' : g'.IsStandard)
    (hd : Disjoint g.support g'.support) : Commute g.matrix g'.matrix := by
  obtain ⟨α, _, _, f, A, hf, hr, _, h⟩ := gate_form g hg
  obtain ⟨α', _, _, f', A', hf', hr', _, h'⟩ := gate_form g' hg'
  rw [h, h']
  refine lift_commute hf hf' (fun x y e => ?_) A A'
  have h1 : f x ∈ (g.support : Set W) := hr ▸ Set.mem_range_self x
  have h2 : f' y ∈ (g'.support : Set W) := hr' ▸ Set.mem_range_self y
  rw [← e] at h2
  exact Finset.disjoint_left.1 hd h1 h2

def mapGate (φ : W → W') (hφ : Function.Injective φ) : Gate W → Gate W'
  | .one q u => .one (φ q) u
  | .two p q h u => .two (φ p) (φ q) (hφ.ne h) u
  | .fanout c T hc hT => .fanout (φ c) (T.image φ)
      (by rw [hφ.mem_finset_image]; exact hc) (hT.image φ)

lemma mapGate_support (φ : W → W') (hφ : Function.Injective φ) (g : Gate W) :
    (mapGate φ hφ g).support = g.support.image φ := by
  cases g <;> simp [mapGate, Gate.support, Finset.image_insert]

lemma mapGate_matrix (φ : W → W') (hφ : Function.Injective φ) (g : Gate W) (hg : g.IsStandard) :
    (mapGate φ hφ g).matrix = lift φ g.matrix := by
  classical
  cases g with
  | one q u =>
    ext x y
    rw [lift_apply]
    simp only [mapGate, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · intro H
      refine ⟨fun i hi => H i fun e => hi ⟨q, e.symm⟩, fun v hv => H _ (hφ.ne hv)⟩
    · rintro ⟨H1, H2⟩ v hv
      by_cases h : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := h
        exact H2 w fun e => hv (congrArg φ e)
      · exact H1 v h
  | two p q h u =>
    ext x y
    rw [lift_apply]
    simp only [mapGate, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · intro H
      refine ⟨fun i hi => H i (fun e => hi ⟨p, e.symm⟩) (fun e => hi ⟨q, e.symm⟩),
        fun v hv hv' => H _ (hφ.ne hv) (hφ.ne hv')⟩
    · rintro ⟨H1, H2⟩ v hv hv'
      by_cases h : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := h
        exact H2 w (fun e => hv (congrArg φ e)) (fun e => hv' (congrArg φ e))
      · exact H1 v h
  | fanout c T hc hT => exact hg.elim

def mapLayer (φ : W → W') (hφ : Function.Injective φ) (l : Layer W) : Layer W' where
  gates := l.gates.map (mapGate φ hφ)
  disjoint := by
    rw [List.pairwise_map]
    refine l.disjoint.imp fun {a b} h => ?_
    rw [mapGate_support, mapGate_support]
    exact (Finset.disjoint_image hφ).2 h

def mapCirc (φ : W → W') (hφ : Function.Injective φ) (c : Circuit W) : Circuit W' :=
  c.map (mapLayer φ hφ)

def Std (c : Circuit W) : Prop := ∀ l ∈ c, ∀ g ∈ l.gates, g.IsStandard

lemma mapLayer_matrix (φ : W → W') (hφ : Function.Injective φ) (l : Layer W)
    (hl : ∀ g ∈ l.gates, g.IsStandard) : (mapLayer φ hφ l).matrix = lift φ l.matrix := by
  unfold Layer.matrix mapLayer
  rw [← liftHom_apply φ hφ, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  simp only [Function.comp_apply, liftHom_apply]
  exact mapGate_matrix φ hφ g (hl g hg)

lemma mapCirc_matrix (φ : W → W') (hφ : Function.Injective φ) (c : Circuit W) (hc : Std c) :
    Circuit.matrix (mapCirc φ hφ c) = lift φ (Circuit.matrix c) := by
  induction c with
  | nil => simp [mapCirc, Circuit.matrix, lift_one]
  | cons l c ih =>
    have e : mapCirc φ hφ (l :: c) = mapLayer φ hφ l :: mapCirc φ hφ c := rfl
    rw [e]
    simp only [Circuit.matrix]
    rw [ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')),
      mapLayer_matrix φ hφ l (hc l List.mem_cons_self), lift_mul hφ]

lemma layer_unitary (l : Layer W) (hl : ∀ g ∈ l.gates, g.IsStandard) :
    l.matrix ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
  exact gate_unitary g (hl g hg)

lemma circ_unitary (c : Circuit W) (hc : Std c) :
    Circuit.matrix c ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  induction c with
  | nil => exact one_mem _
  | cons l c ih =>
    exact mul_mem (ih fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))
      (layer_unitary l (hc l List.mem_cons_self))

lemma circ_append (a b : Circuit W) :
    Circuit.matrix (a ++ b) = Circuit.matrix b * Circuit.matrix a := by
  induction a with
  | nil => simp [Circuit.matrix]
  | cons l a ih =>
    rw [List.cons_append]
    simp only [Circuit.matrix]
    rw [ih, mul_assoc]

lemma size_append (a b : Circuit W) : Circuit.size (a ++ b) = Circuit.size a + Circuit.size b := by
  simp [Circuit.size]

lemma depth_append (a b : Circuit W) :
    Circuit.depth (a ++ b) = Circuit.depth a + Circuit.depth b := by
  simp [Circuit.depth]

end Gates

/-! ### Circuits on the lattice wires -/

section Lattice

variable {D q K : ℕ} {L : Fin D → ℕ}

/-- A nearest-neighbor circuit all of whose gates act on wires at sites of `S`. -/
def Good (S : Set (Site L)) (c : Circuit (Wire L q K)) : Prop :=
  IsNN c ∧ ∀ l ∈ c, ∀ g ∈ l.gates, ∀ w ∈ g.support, wireSite w ∈ S

lemma nn_standard {g : Gate (Wire L q K)} (h : IsNNGate g) : g.IsStandard := by
  cases g with
  | one q u => trivial
  | two p q h u => trivial
  | fanout c T hc hT => exact h.elim

lemma good_mono {S T : Set (Site L)} {c : Circuit (Wire L q K)} (h : Good S c) (hST : S ⊆ T) :
    Good T c :=
  ⟨h.1, fun l hl g hg w hw => hST (h.2 l hl g hg w hw)⟩

lemma good_nil (S : Set (Site L)) : Good S ([] : Circuit (Wire L q K)) :=
  ⟨fun l hl => by simp at hl, fun l hl => by simp at hl⟩

lemma good_tail {S : Set (Site L)} {l : Layer (Wire L q K)} {c : Circuit (Wire L q K)}
    (h : Good S (l :: c)) : Good S c :=
  ⟨fun l' hl' => h.1 l' (List.mem_cons_of_mem _ hl'),
    fun l' hl' => h.2 l' (List.mem_cons_of_mem _ hl')⟩

/-- Two circuits on disjoint sets of sites run in parallel. -/
lemma merge {S T : Set (Site L)} (hST : Disjoint S T) (a b : Circuit (Wire L q K))
    (ha : Good S a) (hb : Good T b) :
    ∃ c : Circuit (Wire L q K), Good (S ∪ T) c ∧
      Circuit.depth c = max (Circuit.depth a) (Circuit.depth b) ∧
      Circuit.size c = Circuit.size a + Circuit.size b ∧
      Circuit.matrix c = Circuit.matrix a * Circuit.matrix b := by
  induction a generalizing b with
  | nil =>
    refine ⟨b, good_mono hb Set.subset_union_right, ?_, ?_, ?_⟩
    · simp [Circuit.depth]
    · simp [Circuit.size]
    · simp [Circuit.matrix]
  | cons l a ih =>
    cases b with
    | nil =>
      refine ⟨l :: a, good_mono ha Set.subset_union_left, ?_, ?_, ?_⟩
      · simp [Circuit.depth]
      · simp [Circuit.size]
      · simp [Circuit.matrix]
    | cons l' b =>
      obtain ⟨c, hc, hd, hs, hm⟩ := ih b (good_tail ha) (good_tail hb)
      have dis : ∀ g ∈ l.gates, ∀ g' ∈ l'.gates, Disjoint g.support g'.support := by
        intro g hg g' hg'
        refine Finset.disjoint_left.2 fun w hw hw' => ?_
        exact Set.disjoint_left.1 hST (ha.2 l List.mem_cons_self g hg w hw)
          (hb.2 l' List.mem_cons_self g' hg' w hw')
      let m : Layer (Wire L q K) :=
        ⟨l.gates ++ l'.gates, List.pairwise_append.2 ⟨l.disjoint, l'.disjoint, dis⟩⟩
      have hmm : m.matrix = l.matrix * l'.matrix := by
        simp [m, Layer.matrix]
      have hcomm : Commute (Circuit.matrix b) l.matrix := by
        have hb' : Good T b := good_tail hb
        have key : ∀ g' : Gate (Wire L q K), g'.IsStandard →
            (∀ w ∈ g'.support, wireSite w ∈ T) → Commute g'.matrix l.matrix := by
          intro g' hg's hg'T
          refine Commute.list_prod_right _ _ fun M hM => ?_
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
          refine gate_commute g' g hg's (nn_standard (ha.1 l List.mem_cons_self g hg)) ?_
          refine Finset.disjoint_left.2 fun w hw hw' => ?_
          exact Set.disjoint_left.1 hST (ha.2 l List.mem_cons_self g hg w hw') (hg'T w hw)
        clear hm hs hd
        induction b with
        | nil => exact Commute.one_left _
        | cons l'' b ih' =>
          have hl'' : Commute l''.matrix l.matrix := by
            refine Commute.list_prod_left _ _ fun M hM => ?_
            obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hM
            have hmem : l'' ∈ l' :: l'' :: b :=
              List.mem_cons_of_mem _ List.mem_cons_self
            exact key g' (nn_standard (hb.1 l'' hmem g' hg')) (hb.2 l'' hmem g' hg')
          have hb2 : Good T (l' :: b) := by
            refine ⟨fun x hx => hb.1 x ?_, fun x hx => hb.2 x ?_⟩ <;>
            · rcases List.mem_cons.1 hx with h | h
              · exact h ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          simp only [Circuit.matrix]
          exact (ih' hb2 (good_tail hb')).mul_left hl''
      refine ⟨m :: c, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · exact ha.1 l List.mem_cons_self g h
          · exact hb.1 l' List.mem_cons_self g h
        · exact hc.1 x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg w hw
          rcases List.mem_append.1 hg with h | h
          · exact Or.inl (ha.2 l List.mem_cons_self g h w hw)
          · exact Or.inr (hb.2 l' List.mem_cons_self g h w hw)
        · exact hc.2 x hx
      · simp only [Circuit.depth, List.length_cons] at hd ⊢
        omega
      · simp only [Circuit.size, List.map_cons, List.sum_cons] at hs ⊢
        have : m.gates.length = l.gates.length + l'.gates.length := List.length_append
        omega
      · simp only [Circuit.matrix]
        rw [hm, hmm]
        simp only [mul_assoc]
        rw [← mul_assoc (Circuit.matrix b) l.matrix, hcomm.eq, mul_assoc]

end Lattice

/-! ### Norm estimates -/

section Norms

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · have : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact zero_le_one
  · exact le_of_eq norm_one

lemma norm_isometry_le (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  have h1 := norm_one_le (n := n)
  rw [h] at h1
  nlinarith [norm_nonneg A]

lemma norm_mul_le_of_le_one_left {k : Type} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (B : Matrix n k ℂ) (hA : ‖A‖ ≤ 1) : ‖(A * B : Matrix m k ℂ)‖ ≤ ‖B‖ := by
  refine (Matrix.l2_opNorm_mul A B).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg B) hA

lemma evol_unitary (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    evol G s ∈ unitary (Matrix n n ℂ) := by
  have h1 : (evol G s)ᴴ = NormedSpace.exp (-((-(Complex.I * (s : ℂ))) • G)) := by
    unfold evol
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hG.eq, ← neg_smul]
    congr 2
    rw [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, h1]
  unfold evol
  set X := (-(Complex.I * (s : ℂ))) • G
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]

end Norms

/-! ### The ancilla embedding -/

section Iota

variable {D q K : ℕ} {L : Fin D → ℕ}

def zext (d : Dat L q → Bool) : Wire L q K → Bool := Sum.elim d fun _ => false

lemma iota_apply (w : Wire L q K → Bool) (d : Dat L q → Bool) :
    iota0 (L := L) (q := q) (K := K) w d = if w = zext d then 1 else 0 := by
  unfold iota0
  rw [Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext x
    cases x with
    | inl x => exact h1 x
    | inr a => exact h2 a
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma mul_iota (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (w : Wire L q K → Bool)
    (d : Dat L q → Bool) :
    (M * iota0 (L := L) (q := q) (K := K) :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d = M w (zext d) := by
  rw [Matrix.mul_apply]
  simp [iota_apply]

end Iota

end OptLocalHamSim.Dev.T16
end

section
open scoped Matrix

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T5

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T16

/-! ### Monomial matrices on basis states -/

section Mono

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `M |y⟩ = φ y |f y⟩`. -/
def Mono (M : Matrix n n ℂ) (f : n → n) (φ : n → ℂ) : Prop :=
  ∀ x y, M x y = if x = f y then φ y else 0

lemma Mono.one : Mono (1 : Matrix n n ℂ) id (fun _ => 1) := fun x y => by
  rw [Matrix.one_apply]; rfl

lemma Mono.mul_apply {M N : Matrix n n ℂ} {f : n → n} {φ : n → ℂ} (h : Mono M f φ) (x y : n) :
    (N * M) x y = N x (f y) * φ y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y)]
  · rw [h, if_pos rfl]
  · intro z _ hz
    rw [h, if_neg hz, mul_zero]
  · simp

lemma Mono.mul {M N : Matrix n n ℂ} {f g : n → n} {φ ψ : n → ℂ} (hM : Mono M f φ)
    (hN : Mono N g ψ) : Mono (N * M) (g ∘ f) (fun y => ψ (f y) * φ y) := fun x y => by
  rw [hM.mul_apply, hN]
  simp [Function.comp]

lemma Mono.congr {M : Matrix n n ℂ} {f g : n → n} {φ ψ : n → ℂ} (h : Mono M f φ)
    (hf : ∀ y, f y = g y) (hφ : ∀ y, φ y = ψ y) : Mono M g ψ := fun x y => by
  rw [h, hf, hφ]

end Mono

/-! ### Gates -/

section Gates

variable {W : Type} [Fintype W] [DecidableEq W]

lemma one_apply' (t : W) (u : Matrix.unitaryGroup Bool ℂ) (x y : W → Bool) :
    (Gate.one t u).matrix x y =
      if ∀ v, v ≠ t → x v = y v then (u : Matrix Bool Bool ℂ) (x t) (y t) else 0 := rfl

lemma two_apply' (p t : W) (h : p ≠ t) (u : Matrix.unitaryGroup (Bool × Bool) ℂ) (x y : W → Bool) :
    (Gate.two p t h u).matrix x y =
      if ∀ v, v ≠ p → v ≠ t → x v = y v then
        (u : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x p, x t) (y p, y t) else 0 := rfl

def diagU (d : Bool → ℂ) (hd : ∀ b, star (d b) * d b = 1) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext b
    exact hd b⟩

lemma mono_diag (t : W) (d : Bool → ℂ) (hd : ∀ b, star (d b) * d b = 1) :
    Mono (Gate.one t (diagU d hd)).matrix id (fun y => d (y t)) := by
  intro x y
  rw [one_apply']
  show (if _ then Matrix.diagonal d (x t) (y t) else 0) = if x = y then d (y t) else 0
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1
    · refine Matrix.diagonal_apply_ne _ fun h2 => h ?_
      funext v
      by_cases hv : v = t
      · rw [hv]; exact h2
      · exact h1 v hv
    · rfl

def cx (c t : W) (y : W → Bool) : W → Bool := Function.update y t (xor (y t) (y c))

lemma mono_cnot (c t : W) (h : c ≠ t) :
    Mono (Gate.two c t h cnot).matrix (cx c t) (fun _ => 1) := by
  intro x y
  rw [two_apply']
  show (if _ then cnotMat (x c, x t) (y c, y t) else 0) = _
  unfold cnotMat
  rw [Matrix.of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext v
    unfold cx
    by_cases hv : v = t
    · rw [hv, Function.update_self]; exact h3
    · rw [Function.update_of_ne hv]
      by_cases hv' : v = c
      · rw [hv']; exact h2
      · exact h1 v hv' hv
  · rintro rfl
    refine ⟨fun v _ hv => ?_, ?_, ?_⟩
    · exact Function.update_of_ne hv _ _
    · exact Function.update_of_ne h _ _
    · exact Function.update_self _ _ _

/-- The circuit applying the listed gates one after another. -/
def seq (gs : List (Gate W)) : Circuit W :=
  gs.map fun g => ⟨[g], List.pairwise_singleton _ _⟩

noncomputable def gmat (gs : List (Gate W)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Circuit.matrix (seq gs)

lemma gmat_nil : gmat ([] : List (Gate W)) = 1 := rfl

lemma gmat_cons (g : Gate W) (gs : List (Gate W)) : gmat (g :: gs) = gmat gs * g.matrix := by
  show Circuit.matrix (seq gs) * Layer.matrix ⟨[g], _⟩ = _
  simp [gmat, Layer.matrix]

lemma gmat_append (a b : List (Gate W)) : gmat (a ++ b) = gmat b * gmat a := by
  induction a with
  | nil => simp [gmat_nil]
  | cons g a ih => rw [List.cons_append, gmat_cons, gmat_cons, ih, mul_assoc]

lemma seq_depth (gs : List (Gate W)) : Circuit.depth (seq gs) = gs.length := by
  simp [seq, Circuit.depth]

lemma seq_size (gs : List (Gate W)) : Circuit.size (seq gs) = gs.length := by
  simp [seq, Circuit.size, Function.comp_def]

/-! #### The phase gadget `CCZ` -/

noncomputable def om : ℂ := Complex.exp (Complex.I * (Real.pi / 4 : ℝ))

lemma om_star_mul : star om * om = 1 := by
  rw [om, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma om_pow4 : om ^ 4 = -1 := by
  rw [om, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

noncomputable def tph (b : Bool) : ℂ := if b then om else 1
noncomputable def tphi (b : Bool) : ℂ := if b then star om else 1

noncomputable def gT (t : W) : Gate W :=
  .one t (diagU tph fun b => by cases b <;> simp [tph] <;> exact om_star_mul)

noncomputable def gTi (t : W) : Gate W :=
  .one t (diagU tphi fun b => by
    cases b
    · simp [tphi]
    · simp only [tphi, if_true, star_star]; rw [mul_comm]; exact om_star_mul)

lemma mono_T (t : W) : Mono (gT t).matrix id (fun y => tph (y t)) := mono_diag _ _ _
lemma mono_Ti (t : W) : Mono (gTi t).matrix id (fun y => tphi (y t)) := mono_diag _ _ _

noncomputable def cczGates (a b c : W) (hab : a ≠ b) (hbc : b ≠ c) : List (Gate W) :=
  [gT a, gT b, gT c, .two a b hab cnot, gTi b, .two b c hbc cnot, gT c, .two a b hab cnot,
    .two b c hbc cnot, gTi c, .two a b hab cnot, .two b c hbc cnot, gTi c, .two a b hab cnot,
    .two b c hbc cnot]

lemma mono_ccz (a b c : W) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Mono (gmat (cczGates a b c hab hbc)) id
      (fun y => if y a && y b && y c then -1 else 1) := by
  have hT := fun t : W => mono_T t
  have hTi := fun t : W => mono_Ti t
  have h1 := mono_cnot a b hab
  have h2 := mono_cnot b c hbc
  have key := (((((((((((((( hT a).mul (hT b)).mul (hT c)).mul h1).mul (hTi b)).mul h2).mul
    (hT c)).mul h1).mul h2).mul (hTi c)).mul h1).mul h2).mul (hTi c)).mul h1).mul h2
  simp only [cczGates, gmat_cons, gmat_nil, one_mul]
  simp only [mul_assoc] at key ⊢
  have hba := hab.symm
  have hcb := hbc.symm
  have hca := hac.symm
  refine key.congr (fun y => ?_) (fun y => ?_)
  · funext v
    simp only [Function.comp_apply, id, cx]
    by_cases hv : v = c
    · subst hv
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hba,
        Function.update_of_ne hbc, Function.update_of_ne hcb, Function.update_of_ne hac,
        Function.update_of_ne hca]
      cases y a <;> cases y b <;> cases y v <;> rfl
    · by_cases hv' : v = b
      · subst hv'
        simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hba,
          Function.update_of_ne hbc, Function.update_of_ne hcb, Function.update_of_ne hac,
          Function.update_of_ne hca]
        cases y a <;> cases y v <;> rfl
      · simp only [Function.update_of_ne hv, Function.update_of_ne hv']
  · simp only [Function.comp_apply, id, cx, Function.update_self, Function.update_of_ne hab,
      Function.update_of_ne hba, Function.update_of_ne hbc, Function.update_of_ne hcb,
      Function.update_of_ne hac, Function.update_of_ne hca, mul_one, one_mul]
    have h2 : om * (starRingEnd ℂ) om = 1 := by rw [mul_comm]; exact om_star_mul
    have h4 := om_pow4
    cases y a <;> cases y b <;> cases y c <;> simp [tph, tphi] <;> first
      | linear_combination (om * (starRingEnd ℂ) om + 1) * h2
      | linear_combination h4

/-! #### Hadamard and Toffoli -/

noncomputable def hs : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma hs_sq : hs * hs = 1 / 2 := by
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  unfold hs
  rw [← Complex.ofReal_mul, this]
  norm_num

noncomputable def hmat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a && b then -hs else hs

noncomputable def hU : Matrix.unitaryGroup Bool ℂ :=
  ⟨hmat, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := hs_sq
    have hr : star hs = hs := by rw [hs, Complex.star_def, Complex.conj_ofReal]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, hmat, Matrix.of_apply]
    cases a <;> cases b <;> simp [hr] <;> first
      | linear_combination 2 * h
      | ring⟩

noncomputable def gH (t : W) : Gate W := .one t hU

lemma sandwich (t : W) (u : Matrix.unitaryGroup Bool ℂ) (D : Matrix (W → Bool) (W → Bool) ℂ)
    (φ : (W → Bool) → ℂ) (hD : Mono D id φ) (x y : W → Bool) :
    ((Gate.one t u).matrix * D * (Gate.one t u).matrix) x y =
      if ∀ v, v ≠ t → x v = y v then
        ∑ b : Bool, (u : Matrix Bool Bool ℂ) (x t) b * φ (Function.update x t b) *
          (u : Matrix Bool Bool ℂ) b (y t)
      else 0 := by
  have h1 : ∀ z, ((Gate.one t u).matrix * D) x z = (Gate.one t u).matrix x z * φ z := fun z => by
    rw [hD.mul_apply]; rfl
  rw [Matrix.mul_apply]
  simp only [h1]
  have inj : Function.Injective fun b : Bool => Function.update x t b := by
    intro a b hab
    have := congrFun hab t
    simpa using this
  have hz : ∀ z, z ∉ Set.range (fun b : Bool => Function.update x t b) →
      (Gate.one t u).matrix x z = 0 := by
    intro z hz
    rw [one_apply', if_neg]
    intro h
    refine hz ⟨z t, funext fun v => ?_⟩
    by_cases hv : v = t
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; exact h v hv
  have key : ∑ z, (Gate.one t u).matrix x z * φ z * (Gate.one t u).matrix z y =
      ∑ b : Bool, (Gate.one t u).matrix x (Function.update x t b) * φ (Function.update x t b) *
        (Gate.one t u).matrix (Function.update x t b) y := by
    symm
    refine Fintype.sum_of_injective _ inj _ _ ?_ (fun _ => rfl)
    intro z h
    rw [hz z h, zero_mul, zero_mul]
  rw [key]
  have e1 : ∀ b : Bool, (Gate.one t u).matrix x (Function.update x t b) =
      (u : Matrix Bool Bool ℂ) (x t) b := by
    intro b
    rw [one_apply', if_pos (fun v hv => (Function.update_of_ne hv _ _).symm), Function.update_self]
  have e2 : ∀ b : Bool, (∀ v, v ≠ t → Function.update x t b v = y v) ↔
      (∀ v, v ≠ t → x v = y v) := by
    intro b
    refine forall_congr' fun v => imp_congr_right fun hv => ?_
    rw [Function.update_of_ne hv]
  have e3 : ∀ b : Bool, (Gate.one t u).matrix (Function.update x t b) y =
      if ∀ v, v ≠ t → x v = y v then (u : Matrix Bool Bool ℂ) b (y t) else 0 := by
    intro b
    rw [one_apply', Function.update_self]
    exact if_congr (e2 b) rfl rfl
  simp only [e1, e3]
  split_ifs <;> simp

noncomputable def toffGates (a b t : W) (hab : a ≠ b) (hbt : b ≠ t) : List (Gate W) :=
  gH t :: (cczGates a b t hab hbt ++ [gH t])

lemma mono_toff (a b t : W) (hab : a ≠ b) (hbt : b ≠ t) (hat : a ≠ t) :
    Mono (gmat (toffGates a b t hab hbt))
      (fun y => Function.update y t (xor (y t) (y a && y b))) (fun _ => 1) := by
  intro x y
  have e : gmat (toffGates a b t hab hbt) =
      (gH t).matrix * gmat (cczGates a b t hab hbt) * (gH t).matrix := by
    rw [toffGates, gmat_cons, gmat_append, gmat_cons, gmat_nil, one_mul]
  rw [e, gH, sandwich t hU _ _ (mono_ccz a b t hab hbt hat)]
  have hv : (hU : Matrix Bool Bool ℂ) = hmat := rfl
  rw [hv]
  have hupd : ∀ c : Bool, (Function.update x t c a && Function.update x t c b &&
      Function.update x t c t) = (x a && x b && c) := by
    intro c
    rw [Function.update_of_ne hat, Function.update_of_ne hbt.symm.symm, Function.update_self]
  simp only [hupd]
  have hiff : (x = Function.update y t (xor (y t) (y a && y b))) ↔
      ((∀ v, v ≠ t → x v = y v) ∧ x t = xor (y t) (x a && x b)) := by
    constructor
    · intro h
      have hx : ∀ v, v ≠ t → x v = y v := fun v hv => by rw [h, Function.update_of_ne hv]
      refine ⟨hx, ?_⟩
      rw [hx a hat, hx b hbt]
      rw [h, Function.update_self]
    · rintro ⟨h1, h2⟩
      funext v
      by_cases hv : v = t
      · subst hv
        rw [Function.update_self, h2, h1 a hat, h1 b hbt]
      · rw [Function.update_of_ne hv, h1 v hv]
  by_cases h : ∀ v, v ≠ t → x v = y v
  · rw [if_pos h]
    have hs2 := hs_sq
    have : ∑ c : Bool, hmat (x t) c * (if x a && x b && c then (-1 : ℂ) else 1) * hmat c (y t) =
        if x t = xor (y t) (x a && x b) then 1 else 0 := by
      rw [Fintype.sum_bool]
      simp only [hmat, Matrix.of_apply]
      cases x t <;> cases y t <;> cases x a <;> cases x b <;> simp <;> first
        | linear_combination 2 * hs2
        | ring
    rw [this]
    refine if_congr ?_ rfl rfl
    rw [hiff]
    exact ⟨fun h2 => ⟨h, h2⟩, fun h2 => h2.2⟩
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h').1)]

/-- `t ^= u ∨ v`. -/
noncomputable def orGates (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) : List (Gate W) :=
  .two u t hut cnot :: .two v t hvt cnot :: toffGates u v t huv hvt

lemma mono_or (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) :
    Mono (gmat (orGates u v t huv hvt hut))
      (fun y => Function.update y t (xor (y t) (y u || y v))) (fun _ => 1) := by
  have key := ((mono_cnot u t hut).mul (mono_cnot v t hvt)).mul (mono_toff u v t huv hvt hut)
  have e : gmat (orGates u v t huv hvt hut) = gmat (toffGates u v t huv hvt) *
      ((Gate.two v t hvt cnot).matrix * (Gate.two u t hut cnot).matrix) := by
    rw [orGates, gmat_cons, gmat_cons, mul_assoc]
  rw [e]
  refine key.congr (fun y => ?_) (fun _ => by simp)
  funext w
  simp only [Function.comp_apply, cx]
  by_cases hw : w = t
  · subst hw
    simp only [Function.update_self, Function.update_of_ne hut, Function.update_of_ne hvt]
    cases y u <;> cases y v <;> cases y w <;> rfl
  · simp only [Function.update_of_ne hw]

lemma orGates_length (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) :
    (orGates u v t huv hvt hut).length = 19 := by
  simp [orGates, toffGates, cczGates]

/-! ### Adjoint circuits -/

lemma cnot_inv : cnot⁻¹ = cnot := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  show cnotMat * cnotMat = 1
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cnotMat, Matrix.mul_apply, Fintype.sum_prod_type]

def adjG : Gate W → Gate W
  | .one q u => .one q u⁻¹
  | .two p q h u => .two p q h u⁻¹
  | g => g

lemma adjG_support (g : Gate W) : (adjG g).support = g.support := by
  cases g <;> rfl

lemma adjG_matrix (g : Gate W) (hg : g.IsStandard) : (adjG g).matrix = g.matrixᴴ := by
  cases g with
  | one q u =>
    ext x y
    rw [Matrix.conjTranspose_apply, adjG, one_apply', one_apply']
    have hu : ((u⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
        (u : Matrix Bool Bool ℂ)ᴴ := rfl
    rw [hu]
    by_cases h : ∀ v, v ≠ q → x v = y v
    · rw [if_pos h, if_pos (fun v hv => (h v hv).symm), Matrix.conjTranspose_apply]
    · rw [if_neg h, if_neg (fun h' => h fun v hv => (h' v hv).symm), star_zero]
  | two p q hpq u =>
    ext x y
    rw [Matrix.conjTranspose_apply, adjG, two_apply', two_apply']
    have hu : ((u⁻¹ : Matrix.unitaryGroup (Bool × Bool) ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
        (u : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ := rfl
    rw [hu]
    by_cases h : ∀ v, v ≠ p → v ≠ q → x v = y v
    · rw [if_pos h, if_pos (fun v h1 h2 => (h v h1 h2).symm), Matrix.conjTranspose_apply]
    · rw [if_neg h, if_neg (fun h' => h fun v h1 h2 => (h' v h1 h2).symm), star_zero]
  | fanout c T hc hT => exact hg.elim

def adjL (l : Layer W) : Layer W where
  gates := (l.gates.map adjG).reverse
  disjoint := by
    rw [List.pairwise_reverse, List.pairwise_map]
    refine l.disjoint.imp fun {a b} h => ?_
    rw [adjG_support, adjG_support]
    exact h.symm

def adjC (c : Circuit W) : Circuit W := (c.map adjL).reverse

lemma adjL_matrix (l : Layer W) (hl : ∀ g ∈ l.gates, g.IsStandard) :
    (adjL l).matrix = l.matrixᴴ := by
  unfold Layer.matrix adjL
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun g hg => adjG_matrix g (hl g hg)

lemma adjC_matrix (c : Circuit W) (hc : Std c) :
    Circuit.matrix (adjC c) = (Circuit.matrix c)ᴴ := by
  induction c with
  | nil => simp [adjC, Circuit.matrix]
  | cons l c ih =>
    have e : adjC (l :: c) = adjC c ++ [adjL l] := by simp [adjC]
    rw [e, circ_append, ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]
    simp only [Circuit.matrix, one_mul]
    rw [Matrix.conjTranspose_mul, adjL_matrix l (hc l List.mem_cons_self)]

lemma adjC_depth (c : Circuit W) : Circuit.depth (adjC c) = Circuit.depth c := by
  simp [adjC, Circuit.depth]

lemma adjC_size (c : Circuit W) : Circuit.size (adjC c) = Circuit.size c := by
  simp [adjC, Circuit.size, List.map_reverse, Function.comp_def, adjL]

end Gates

/-! ### The reflection on the lattice -/

section Lattice

variable {D q K : ℕ} {L : Fin D → ℕ}

lemma adj_nnGate (g : Gate (Wire L q K)) (hg : IsNNGate g) : IsNNGate (adjG g) := by
  cases g with
  | one _ _ => trivial
  | two p p' h u =>
    obtain ⟨hu, hd⟩ := hg
    exact ⟨by rw [hu, cnot_inv], hd⟩
  | fanout _ _ _ _ => exact hg.elim

lemma adj_nn (c : Circuit (Wire L q K)) (hc : IsNN c) : IsNN (adjC c) := by
  intro l hl g hg
  rw [adjC, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  simp only [adjL, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact adj_nnGate g0 (hc l0 hl0 g0 hg0)

lemma nn_std (c : Circuit (Wire L q K)) (hc : IsNN c) : Std c :=
  fun l hl g hg => nn_standard (hc l hl g hg)

lemma nn_append {a b : Circuit (Wire L q K)} (ha : IsNN a) (hb : IsNN b) : IsNN (a ++ b) := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

lemma l1dist_self' (x : Site L) : l1dist x x = 0 := by simp [l1dist]

lemma l1dist_comm' (x y : Site L) : l1dist x y = l1dist y x := by
  unfold l1dist
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- All gates are nearest-neighbour and act on wires of the two (adjacent) sites. -/
def GLoc (x x' : Site L) (g : Gate (Wire L q K)) : Prop :=
  IsNNGate g ∧ ∀ w ∈ g.support, wireSite w = x ∨ wireSite w = x'

lemma gl_one (x x' : Site L) (w : Wire L q K) (u) (hw : wireSite w = x ∨ wireSite w = x') :
    GLoc x x' (.one w u) := by
  refine ⟨trivial, fun v hv => ?_⟩
  simp only [Gate.support, Finset.mem_singleton] at hv
  rw [hv]; exact hw

lemma gl_two (x x' : Site L) (hxx : l1dist x x' ≤ 1) (a b : Wire L q K) (h : a ≠ b)
    (ha : wireSite a = x ∨ wireSite a = x') (hb : wireSite b = x ∨ wireSite b = x') :
    GLoc x x' (.two a b h cnot) := by
  refine ⟨⟨rfl, ?_⟩, fun v hv => ?_⟩
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [l1dist_self']; omega
    · exact hxx
    · rw [l1dist_comm']; exact hxx
    · rw [l1dist_self']; omega
  · simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb

lemma gl_or (x x' : Site L) (hxx : l1dist x x' ≤ 1) (u v t : Wire L q K) (huv hvt hut)
    (hu : wireSite u = x ∨ wireSite u = x') (hv : wireSite v = x ∨ wireSite v = x')
    (ht : wireSite t = x ∨ wireSite t = x') :
    ∀ g ∈ orGates u v t huv hvt hut, GLoc x x' g := by
  intro g hg
  simp only [orGates, toffGates, cczGates, gH, gT, gTi, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact gl_one _ _ _ _ (by assumption)
    | exact gl_two _ _ hxx _ _ _ (by assumption) (by assumption)

lemma good_seq (x x' : Site L) (gs : List (Gate (Wire L q K))) (h : ∀ g ∈ gs, GLoc x x' g) :
    Good {x, x'} (seq gs) := by
  constructor
  · intro l hl g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg]
    exact (h g0 hg0).1
  · intro l hl g hg w hw
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg] at hw
    exact (h g0 hg0).2 w hw

/-- Run a family of circuits on pairwise disjoint site sets in parallel; each flips one target. -/
lemma par (P : List (Site L)) (hP : P.Nodup) (S : Site L → Set (Site L))
    (hS : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → Disjoint (S x) (S x'))
    (c : Site L → Circuit (Wire L q K)) (hc : ∀ x ∈ P, Good (S x) (c x))
    (d s : ℕ) (hd : ∀ x ∈ P, Circuit.depth (c x) ≤ d) (hs : ∀ x ∈ P, Circuit.size (c x) ≤ s)
    (tg : Site L → Wire L q K) (htg : ∀ x x', tg x = tg x' → x = x')
    (val : Site L → (Wire L q K → Bool) → Bool)
    (hval : ∀ x ∈ P, ∀ x' ∈ P, ∀ y b, val x (Function.update y (tg x') b) = val x y)
    (hm : ∀ x ∈ P, Mono (Circuit.matrix (c x))
      (fun y => Function.update y (tg x) (xor (y (tg x)) (val x y))) (fun _ => 1)) :
    ∃ (C : Circuit (Wire L q K)) (f : (Wire L q K → Bool) → (Wire L q K → Bool)),
      Good (⋃ x ∈ P, S x) C ∧ Circuit.depth C ≤ d ∧ Circuit.size C ≤ P.length * s ∧
      Mono (Circuit.matrix C) f (fun _ => 1) ∧
      (∀ y, ∀ x ∈ P, f y (tg x) = xor (y (tg x)) (val x y)) ∧
      (∀ y w, (∀ x ∈ P, w ≠ tg x) → f y w = y w) := by
  induction P with
  | nil =>
    refine ⟨[], id, good_nil _, by simp [Circuit.depth], by simp [Circuit.size], ?_,
      fun _ x hx => by simp at hx, fun _ _ _ => rfl⟩
    exact Mono.one
  | cons a P ih =>
    have haP : a ∉ P := (List.nodup_cons.1 hP).1
    have memP : ∀ x ∈ P, x ∈ a :: P := fun x hx => List.mem_cons_of_mem _ hx
    obtain ⟨C, f, hG, hdC, hsC, hmC, hf1, hf2⟩ := ih (List.nodup_cons.1 hP).2
      (fun x hx x' hx' => hS x (memP x hx) x' (memP x' hx'))
      (fun x hx => hc x (memP x hx)) (fun x hx => hd x (memP x hx))
      (fun x hx => hs x (memP x hx))
      (fun x hx x' hx' => hval x (memP x hx) x' (memP x' hx'))
      (fun x hx => hm x (memP x hx))
    have hdis : Disjoint (S a) (⋃ x ∈ P, S x) := by
      rw [Set.disjoint_iUnion₂_right]
      intro x hx
      exact hS a List.mem_cons_self x (memP x hx) fun h => haP (h ▸ hx)
    obtain ⟨E, hGE, hdE, hsE, hmE⟩ := merge hdis (c a) C (hc a List.mem_cons_self) hG
    -- `f` does not change what `a` reads
    have hfval : ∀ y, val a (f y) = val a y := by
      have key : ∀ (T : List (Site L)), (∀ x ∈ T, x ∈ P) → ∀ y z : Wire L q K → Bool,
          (∀ w, (∀ x ∈ T, w ≠ tg x) → z w = y w) → val a z = val a y := by
        intro T
        induction T with
        | nil =>
          intro _ y z h
          rw [show z = y from funext fun w => h w (by simp)]
        | cons b T ihT =>
          intro hT y z h
          have hb : b ∈ P := hT b List.mem_cons_self
          have h1 : val a (Function.update z (tg b) (y (tg b))) = val a y := by
            refine ihT (fun x hx => hT x (List.mem_cons_of_mem _ hx)) y _ fun w hw => ?_
            by_cases hwb : w = tg b
            · rw [hwb, Function.update_self]
            · rw [Function.update_of_ne hwb]
              refine h w fun x hx => ?_
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hwb
              · exact hw x hx
          rwa [hval a List.mem_cons_self b (memP b hb)] at h1
      intro y
      exact key P (fun _ h => h) y (f y) (hf2 y)
    refine ⟨E, (fun y => Function.update (f y) (tg a) (xor (f y (tg a)) (val a (f y)))), ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · refine good_mono hGE (Set.union_subset ?_ ?_)
      · exact Set.subset_biUnion_of_mem (u := S) (s := {x | x ∈ a :: P}) List.mem_cons_self
      · exact Set.iUnion₂_subset fun x hx =>
          Set.subset_biUnion_of_mem (u := S) (s := {x | x ∈ a :: P}) (memP x hx)
    · rw [hdE]
      exact max_le (hd a List.mem_cons_self) hdC
    · rw [hsE, List.length_cons, add_mul, one_mul, add_comm]
      exact add_le_add hsC (hs a List.mem_cons_self)
    · rw [hmE]
      exact (hmC.mul (hm a List.mem_cons_self)).congr (fun _ => rfl) (fun _ => by simp)
    · intro y x hx
      show Function.update (f y) (tg a) _ (tg x) = _
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [Function.update_self, hfval, hf2 y (tg x)]
        intro x' hx' h
        exact haP (htg _ _ h ▸ hx')
      · have hne : tg x ≠ tg a := fun h => haP (htg _ _ h ▸ hx)
        rw [Function.update_of_ne hne]
        exact hf1 y x hx
    · intro y w hw
      show Function.update (f y) (tg a) _ w = _
      rw [Function.update_of_ne (hw a List.mem_cons_self)]
      exact hf2 y w fun x hx => hw x (memP x hx)

/-- A nearest-neighbour circuit of bounded depth and size permuting basis states by `f`. -/
def Step (d s : ℕ) (f : (Wire L q K → Bool) → (Wire L q K → Bool)) : Prop :=
  ∃ C : Circuit (Wire L q K), IsNN C ∧ Circuit.depth C ≤ d ∧ Circuit.size C ≤ s ∧
    Mono (Circuit.matrix C) f (fun _ => 1)

lemma Step.id : Step 0 0 (id : (Wire L q K → Bool) → _) :=
  ⟨[], fun l hl => by simp at hl, le_refl _, le_refl _, Mono.one⟩

lemma Step.comp {d s d' s' : ℕ} {f g : (Wire L q K → Bool) → (Wire L q K → Bool)}
    (hf : Step d s f) (hg : Step d' s' g) : Step (d + d') (s + s') (g ∘ f) := by
  obtain ⟨a, a1, a2, a3, a4⟩ := hf
  obtain ⟨b, b1, b2, b3, b4⟩ := hg
  refine ⟨a ++ b, nn_append a1 b1, ?_, ?_, ?_⟩
  · rw [depth_append]; omega
  · rw [size_append]; omega
  · rw [circ_append]
    exact (a4.mul b4).congr (fun _ => rfl) (fun _ => by simp)

section Refl

variable {Ks : ℕ} (sig : Fin Ks → Fin K) (scr : Fin (Ks + D + 1) → Fin K)

/-- The accumulator wire number `n` at site `x`. -/
def cw (n : ℕ) (x : Site L) : Wire L q K := Sum.inr (x, scr (Fin.ofNat (Ks + D + 1) n))

def sw (k : Fin Ks) (x : Site L) : Wire L q K := Sum.inr (x, sig k)

variable (hsc : Function.Injective scr) (hdj : ∀ k m, sig k ≠ scr m)

include hsc in
lemma cw_inj {n m : ℕ} (hn : n < Ks + D + 1) (hm : m < Ks + D + 1) {x x' : Site L}
    (h : (cw scr n x : Wire L q K) = cw scr m x') : n = m ∧ x = x' := by
  unfold cw at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
  have := congrArg Fin.val (hsc h2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this
  exact ⟨this, h1⟩

include hdj in
lemma sw_ne_cw (k : Fin Ks) (n : ℕ) (x x' : Site L) :
    (sw sig k x : Wire L q K) ≠ cw scr n x' := by
  intro h
  exact hdj _ _ (Prod.mk.inj (Sum.inr.inj h)).2

/-- The value the accumulator `n` must receive. -/
def acc (y0 : Wire L q K → Bool) : ℕ → Site L → Bool
  | 0, _ => false
  | n + 1, x =>
    if h : n < Ks then acc y0 n x || y0 (sw sig ⟨n, h⟩ x)
    else if h' : n - Ks < D then
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨n - Ks, h'⟩ → x' i = x i) ∧
        x ⟨n - Ks, h'⟩ ≤ x' ⟨n - Ks, h'⟩ ∧ acc y0 n x' = true)
    else false

lemma acc_local (y0 : Wire L q K → Bool) (n : ℕ) (hn : n ≤ Ks) (x : Site L) :
    acc sig y0 n x = true ↔ ∃ k : Fin Ks, (k : ℕ) < n ∧ y0 (sw sig k x) = true := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have h : n < Ks := by omega
    rw [acc, dif_pos h, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨k, hk, h1⟩ | h1)
      · exact ⟨k, by omega, h1⟩
      · exact ⟨⟨n, h⟩, Nat.lt_succ_self _, h1⟩
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact Or.inl ⟨k, hk, h1⟩
      · refine Or.inr ?_
        have : k = ⟨n, h⟩ := Fin.ext hk
        rwa [this] at h1

lemma acc_line (y0 : Wire L q K → Bool) (j : ℕ) (hj : j < D) (x : Site L) :
    acc sig y0 (Ks + j + 1) x = decide (∃ x' : Site L, (∀ i, i ≠ ⟨j, hj⟩ → x' i = x i) ∧
      x ⟨j, hj⟩ ≤ x' ⟨j, hj⟩ ∧ acc sig y0 (Ks + j) x' = true) := by
  have e : Ks + j - Ks = j := by omega
  rw [acc, dif_neg (by omega), dif_pos (by omega)]
  have key : ∀ (m : ℕ) (hm : m < D), m = j →
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨m, hm⟩ → x' i = x i) ∧
        x ⟨m, hm⟩ ≤ x' ⟨m, hm⟩ ∧ acc sig y0 (Ks + j) x' = true) =
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨j, hj⟩ → x' i = x i) ∧
        x ⟨j, hj⟩ ≤ x' ⟨j, hj⟩ ∧ acc sig y0 (Ks + j) x' = true) := fun m hm h => by
    subst h; rfl
  exact key _ _ e

lemma acc_all (y0 : Wire L q K → Bool) (j : ℕ) (hj : j ≤ D) (x : Site L) :
    acc sig y0 (Ks + j) x = true ↔ ∃ x' : Site L, (∀ i : Fin D, j ≤ (i : ℕ) → x' i = x i) ∧
      (∀ i : Fin D, (i : ℕ) < j → x i ≤ x' i) ∧ acc sig y0 Ks x' = true := by
  induction j generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨x, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
    · rintro ⟨x', h1, _, h2⟩
      rwa [show x = x' from funext fun i => (h1 i (Nat.zero_le _)).symm]
  | succ j ih =>
    have hj' : j < D := by omega
    rw [← add_assoc, acc_line sig y0 j hj', decide_eq_true_iff]
    constructor
    · rintro ⟨x1, h1, h2, h3⟩
      rw [ih (by omega)] at h3
      obtain ⟨x2, a1, a2, a3⟩ := h3
      refine ⟨x2, fun i hi => ?_, fun i hi => ?_, a3⟩
      · rw [a1 i (by omega), h1 i fun h => by rw [h] at hi; simp at hi]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [← h1 i fun h => by rw [h] at hi; simp at hi]
          exact a2 i hi
        · have : i = ⟨j, hj'⟩ := Fin.ext hi
          rw [a1 i (by omega), this]
          exact h2
    · rintro ⟨x2, a1, a2, a3⟩
      refine ⟨Function.update x ⟨j, hj'⟩ (x2 ⟨j, hj'⟩), fun i hi => Function.update_of_ne hi _ _,
        ?_, ?_⟩
      · rw [Function.update_self]
        exact a2 _ (Nat.lt_succ_self _)
      · rw [ih (by omega)]
        refine ⟨x2, fun i hi => ?_, fun i hi => ?_, a3⟩
        · by_cases h : i = ⟨j, hj'⟩
          · rw [h, Function.update_self]
          · rw [Function.update_of_ne h]
            refine a1 i ?_
            have : (i : ℕ) ≠ j := fun hc => h (Fin.ext hc)
            omega
        · have h : i ≠ ⟨j, hj'⟩ := fun h => by rw [h] at hi; simp at hi
          rw [Function.update_of_ne h]
          exact a2 i (by omega)

/-- The state after the accumulators `≤ n` have been filled. -/
def Done (y0 : Wire L q K → Bool) (n : ℕ) (y : Wire L q K → Bool) : Prop :=
  (∀ m, m < Ks + D + 1 → ∀ x, y (cw scr m x) = if m ≤ n then acc sig y0 m x else false) ∧
  (∀ w, (∀ m x, w ≠ cw scr m x) → y w = y0 w)

include hsc hdj in
lemma local_stage (k : ℕ) (hk : k < Ks) :
    ∃ f : (Wire L q K → Bool) → _, Step 19 (19 * Fintype.card (Site L)) f ∧
      ∀ y0 y, Done sig scr y0 k y → Done sig scr y0 (k + 1) (f y) := by
  classical
  have hk1 : k + 1 < Ks + D + 1 := by omega
  have hk0 : k < Ks + D + 1 := by omega
  have ne1 : ∀ x : Site L, (cw scr k x : Wire L q K) ≠ sw sig ⟨k, hk⟩ x :=
    fun x => (sw_ne_cw sig scr hdj _ _ _ _).symm
  have ne2 : ∀ x : Site L, (sw sig ⟨k, hk⟩ x : Wire L q K) ≠ cw scr (k + 1) x :=
    fun x => sw_ne_cw sig scr hdj _ _ _ _
  have ne3 : ∀ x : Site L, (cw scr k x : Wire L q K) ≠ cw scr (k + 1) x := fun x h => by
    have := (cw_inj scr hsc hk0 hk1 h).1
    omega
  let c : Site L → Circuit (Wire L q K) := fun x =>
    seq (orGates (cw scr k x) (sw sig ⟨k, hk⟩ x) (cw scr (k + 1) x) (ne1 x) (ne2 x) (ne3 x))
  obtain ⟨C, f, hG, hdC, hsC, hmC, hf1, hf2⟩ :=
    par (Finset.univ : Finset (Site L)).toList (Finset.nodup_toList _) (fun x => {x})
      (fun x _ x' _ h => Set.disjoint_singleton.2 h) c
      (fun x _ => by
        have := good_seq (L := L) x x _ (gl_or x x (by rw [l1dist_self']; omega)
          (cw scr k x) (sw sig ⟨k, hk⟩ x) (cw scr (k + 1) x) (ne1 x) (ne2 x) (ne3 x)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
        simpa using this)
      19 19 (fun x _ => by simp only [c, seq_depth, orGates_length, le_refl])
      (fun x _ => by simp only [c, seq_size, orGates_length, le_refl])
      (fun x => cw scr (k + 1) x) (fun x x' h => (cw_inj scr hsc hk1 hk1 h).2)
      (fun x y => y (cw scr k x) || y (sw sig ⟨k, hk⟩ x))
      (fun x _ x' _ y b => by
        have a1 : (cw scr k x : Wire L q K) ≠ cw scr (k + 1) x' := fun h => by
          have := (cw_inj scr hsc hk0 hk1 h).1
          omega
        rw [Function.update_of_ne a1, Function.update_of_ne (sw_ne_cw sig scr hdj _ _ _ _)])
      (fun x _ => mono_or _ _ _ (ne1 x) (ne2 x) (ne3 x))
  refine ⟨f, ⟨C, hG.1, hdC, ?_, hmC⟩, fun y0 y hy => ?_⟩
  · rw [Finset.length_toList, Finset.card_univ, mul_comm] at hsC
    exact hsC
  have hmem : ∀ x : Site L, x ∈ (Finset.univ : Finset (Site L)).toList :=
    fun x => Finset.mem_toList.2 (Finset.mem_univ _)
  have other : ∀ w : Wire L q K, (∀ x, w ≠ cw scr (k + 1) x) → f y w = y w :=
    fun w hw => hf2 y w fun x _ => hw x
  constructor
  · intro m hm x
    by_cases h : m = k + 1
    · subst h
      rw [if_pos le_rfl, hf1 y x (hmem x), hy.1 _ hm, if_neg (by omega), hy.1 _ hk0, if_pos le_rfl,
        Bool.false_xor, acc, dif_pos hk]
      congr 1
      refine hy.2 _ fun m' x' h => sw_ne_cw sig scr hdj _ _ _ _ h
    · rw [other _ fun x' hc => h (cw_inj scr hsc hm hk1 hc).1, hy.1 m hm]
      exact if_congr (by omega) rfl rfl
  · intro w hw
    rw [other w fun x => hw _ x, hy.2 w hw]

variable (hL : ∀ j, 0 < L j)

include hsc in
lemma line_stage (j : ℕ) (hj : j < D) :
    ∀ m, m ≤ L ⟨j, hj⟩ →
    ∃ f : (Wire L q K → Bool) → _, Step (19 * m) (19 * Fintype.card (Site L) * m) f ∧
      ∀ y0 y, Done sig scr y0 (Ks + j) y →
        (∀ n, n < Ks + D + 1 → ∀ x, f y (cw scr n x) =
          if n = Ks + j + 1 then
            (if L ⟨j, hj⟩ - m ≤ (x ⟨j, hj⟩ : ℕ) then acc sig y0 n x else false)
          else y (cw scr n x)) ∧
        (∀ w, (∀ n x, w ≠ cw scr n x) → f y w = y w) := by
  classical
  have hn0 : Ks + j < Ks + D + 1 := by omega
  have hn1 : Ks + j + 1 < Ks + D + 1 := by omega
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨id, Step.id, fun y0 y hy => ⟨fun n hn x => ?_, fun _ _ => rfl⟩⟩
    have : ¬ L ⟨j, hj⟩ - 0 ≤ (x ⟨j, hj⟩ : ℕ) := by
      have := (x ⟨j, hj⟩).isLt
      omega
    rw [if_neg this]
    split_ifs with h
    · rw [id, hy.1 n hn, if_neg (by omega)]
    · rfl
  | succ m ih =>
    intro hm
    obtain ⟨f, hf, hspec⟩ := ih (by omega)
    set t := L ⟨j, hj⟩ - (m + 1) with ht
    have htm : L ⟨j, hj⟩ - m = t + 1 := by omega
    have htL : t < L ⟨j, hj⟩ := by omega
    set P := (Finset.univ.filter fun x : Site L => (x ⟨j, hj⟩ : ℕ) = t).toList with hP
    have memP : ∀ x : Site L, x ∈ P ↔ (x ⟨j, hj⟩ : ℕ) = t := fun x => by
      rw [hP, Finset.mem_toList, Finset.mem_filter]
      simp
    have ne3 : ∀ x x' : Site L, (cw scr (Ks + j) x : Wire L q K) ≠ cw scr (Ks + j + 1) x' :=
      fun x x' h => by
        have := (cw_inj scr hsc hn0 hn1 h).1
        omega
    have key : ∃ (g : (Wire L q K → Bool) → _)
        (val : Site L → (Wire L q K → Bool) → Bool),
        Step 19 (19 * Fintype.card (Site L)) g ∧
        (∀ y, ∀ x ∈ P, g y (cw scr (Ks + j + 1) x) =
          xor (y (cw scr (Ks + j + 1) x)) (val x y)) ∧
        (∀ y w, (∀ x ∈ P, w ≠ cw scr (Ks + j + 1) x) → g y w = y w) ∧
        (∀ x ∈ P, ∀ y : Wire L q K → Bool,
          (h : t + 1 < L ⟨j, hj⟩) → val x y = (y (cw scr (Ks + j) x) ||
            y (cw scr (Ks + j + 1) (Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩)))) ∧
        (∀ x ∈ P, ∀ y : Wire L q K → Bool,
          ¬ t + 1 < L ⟨j, hj⟩ → val x y = y (cw scr (Ks + j) x)) := by
      have hlen : P.length ≤ Fintype.card (Site L) := by
        rw [hP, Finset.length_toList]
        exact Finset.card_le_univ _
      by_cases h : t + 1 < L ⟨j, hj⟩
      · let nx : Site L → Site L := fun x => Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩
        have nxj : ∀ x, (nx x ⟨j, hj⟩ : ℕ) = t + 1 := fun x => by simp [nx]
        have dist : ∀ x ∈ P, l1dist x (nx x) ≤ 1 := by
          intro x hx
          rw [memP] at hx
          unfold l1dist
          rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin D)]
          · rw [nxj, hx]
            omega
          · intro i _ hi
            simp [nx, Function.update_of_ne hi]
          · simp
        have ne1 : ∀ x ∈ P, (cw scr (Ks + j) x : Wire L q K) ≠ cw scr (Ks + j + 1) (nx x) :=
          fun x _ => ne3 _ _
        have ne2 : ∀ x ∈ P,
            (cw scr (Ks + j + 1) (nx x) : Wire L q K) ≠ cw scr (Ks + j + 1) x := by
          intro x hx hc
          have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) (cw_inj scr hsc hn1 hn1 hc).2
          simp only [nxj, (memP x).1 hx] at this
          omega
        let c : Site L → Circuit (Wire L q K) := fun x =>
          if hx : x ∈ P then
            seq (orGates (cw scr (Ks + j) x) (cw scr (Ks + j + 1) (nx x)) (cw scr (Ks + j + 1) x)
              (ne1 x hx) (ne2 x hx) (ne3 x x))
          else []
        obtain ⟨C, g, hG, hdC, hsC, hmC, g1, g2⟩ :=
          par P (Finset.nodup_toList _) (fun x => {x, nx x})
            (fun x hx x' hx' hne => by
              have a : (x ⟨j, hj⟩ : ℕ) = t := (memP x).1 hx
              have a' : (x' ⟨j, hj⟩ : ℕ) = t := (memP x').1 hx'
              have n1 : x ≠ nx x' := fun e => by
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) e
                simp only [nxj, a] at this
                omega
              have n2 : nx x ≠ x' := fun e => by
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) e
                simp only [nxj, a'] at this
                omega
              have n3 : nx x ≠ nx x' := fun e => by
                refine hne (funext fun i => ?_)
                by_cases hi : i = ⟨j, hj⟩
                · rw [hi]
                  exact Fin.ext (a.trans a'.symm)
                · have := congrFun e i
                  simpa [nx, Function.update_of_ne hi] using this
              rw [Set.disjoint_left]
              intro z hz hz'
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
              rcases hz with rfl | rfl <;> rcases hz' with h1 | h1
              · exact hne h1
              · exact n1 h1
              · exact n2 h1
              · exact n3 h1) c
            (fun x hx => by
              simp only [c, dif_pos hx]
              exact good_seq x (nx x) _ (gl_or x (nx x) (dist x hx) _ _ _ _ _ _
                (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)))
            19 19 (fun x hx => by simp only [c, dif_pos hx, seq_depth, orGates_length, le_refl])
            (fun x hx => by simp only [c, dif_pos hx, seq_size, orGates_length, le_refl])
            (fun x => cw scr (Ks + j + 1) x) (fun x x' e => (cw_inj scr hsc hn1 hn1 e).2)
            (fun x y => y (cw scr (Ks + j) x) || y (cw scr (Ks + j + 1) (nx x)))
            (fun x hx x' hx' y b => by
              have a2 : (cw scr (Ks + j + 1) (nx x) : Wire L q K) ≠ cw scr (Ks + j + 1) x' := by
                intro e
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) (cw_inj scr hsc hn1 hn1 e).2
                simp only [nxj, (memP x').1 hx'] at this
                omega
              rw [Function.update_of_ne (ne3 _ _), Function.update_of_ne a2])
            (fun x hx => by
              simp only [c, dif_pos hx]
              exact mono_or _ _ _ (ne1 x hx) (ne2 x hx) (ne3 x x))
        refine ⟨g, fun x y => y (cw scr (Ks + j) x) || y (cw scr (Ks + j + 1) (nx x)),
          ⟨C, hG.1, hdC, ?_, hmC⟩, g1, g2, fun x _ y _ => rfl, fun x _ y h' => absurd h h'⟩
        refine hsC.trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hlen
      · let c : Site L → Circuit (Wire L q K) := fun x =>
          seq [.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot]
        obtain ⟨C, g, hG, hdC, hsC, hmC, g1, g2⟩ :=
          par P (Finset.nodup_toList _) (fun x => {x})
            (fun x _ x' _ h => Set.disjoint_singleton.2 h) c
            (fun x _ => by
              have := good_seq (L := L) x x
                [.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot]
                (fun g hg => by
                  rw [List.mem_singleton.1 hg]
                  exact gl_two x x (by rw [l1dist_self']; omega) _ _ _ (Or.inl rfl) (Or.inl rfl))
              simpa [c] using this)
            19 19 (fun x _ => by simp [c, seq_depth]) (fun x _ => by simp [c, seq_size])
            (fun x => cw scr (Ks + j + 1) x) (fun x x' e => (cw_inj scr hsc hn1 hn1 e).2)
            (fun x y => y (cw scr (Ks + j) x))
            (fun x _ x' _ y b => Function.update_of_ne (ne3 _ _) _ _)
            (fun x _ => by
              have e : Circuit.matrix (c x) =
                  (Gate.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot).matrix := by
                show gmat [_] = _
                rw [gmat_cons, gmat_nil, one_mul]
              rw [e]
              exact mono_cnot _ _ _)
        refine ⟨g, fun x y => y (cw scr (Ks + j) x), ⟨C, hG.1, hdC, ?_, hmC⟩, g1, g2,
          fun x _ y h' => absurd h' h, fun x _ y _ => rfl⟩
        refine hsC.trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hlen
    obtain ⟨g, val, hg, g1, g2, v1, v2⟩ := key
    refine ⟨g ∘ f, ?_, fun y0 y hy => ?_⟩
    · have := Step.comp hf hg
      rwa [← Nat.mul_succ, ← Nat.mul_succ] at this
    obtain ⟨s1, s2⟩ := hspec y0 y hy
    have hout : ∀ w : Wire L q K, (∀ x ∈ P, w ≠ cw scr (Ks + j + 1) x) → g (f y) w = f y w :=
      fun w hw => g2 (f y) w hw
    refine ⟨fun n hn x => ?_, fun w hw => ?_⟩
    swap
    · show g (f y) w = y w
      rw [hout w fun x _ => hw _ x, s2 w hw]
    show g (f y) (cw scr n x) = _
    by_cases hnn : n = Ks + j + 1
    swap
    · rw [if_neg hnn, hout _ fun x' _ e => hnn (cw_inj scr hsc hn hn1 e).1, s1 n hn, if_neg hnn]
    subst hnn
    rw [if_pos rfl]
    by_cases hx : x ∈ P
    swap
    · have hxt : (x ⟨j, hj⟩ : ℕ) ≠ t := fun e => hx ((memP x).2 e)
      rw [hout _ fun x' hx' e => hx (by rw [(cw_inj scr hsc hn1 hn1 e).2]; exact hx'), s1 _ hn1,
        if_pos rfl]
      exact if_congr (by omega) rfl rfl
    have hxt : (x ⟨j, hj⟩ : ℕ) = t := (memP x).1 hx
    have h0 : f y (cw scr (Ks + j + 1) x) = false := by
      rw [s1 _ hn1, if_pos rfl, if_neg (by omega)]
    have hlow : ∀ x' : Site L, f y (cw scr (Ks + j) x') = acc sig y0 (Ks + j) x' := by
      intro x'
      rw [s1 _ hn0, if_neg (by omega), hy.1 _ hn0, if_pos le_rfl]
    rw [g1 (f y) x hx, h0, Bool.false_xor, if_pos (by omega)]
    rw [acc_line sig y0 j hj]
    by_cases h : t + 1 < L ⟨j, hj⟩
    · set x1 := Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩ with hx1
      have x1j : (x1 ⟨j, hj⟩ : ℕ) = t + 1 := by simp [hx1]
      have hnext : f y (cw scr (Ks + j + 1) x1) = acc sig y0 (Ks + j + 1) x1 := by
        rw [s1 _ hn1, if_pos rfl, if_pos (by omega)]
      rw [v1 x hx (f y) h, hlow, ← hx1, hnext, acc_line sig y0 j hj x1, Bool.eq_iff_iff,
        Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro (a | ⟨x2, b1, b2, b3⟩)
        · exact ⟨x, fun _ _ => rfl, le_refl _, a⟩
        · refine ⟨x2, fun i hi => ?_, ?_, b3⟩
          · rw [b1 i hi, hx1, Function.update_of_ne hi]
          · rw [Fin.le_def] at b2 ⊢
            omega
      · rintro ⟨x2, b1, b2, b3⟩
        rw [Fin.le_def] at b2
        rcases Nat.lt_or_ge t (x2 ⟨j, hj⟩ : ℕ) with c | c
        · refine Or.inr ⟨x2, fun i hi => ?_, ?_, b3⟩
          · rw [b1 i hi, hx1, Function.update_of_ne hi]
          · rw [Fin.le_def]
            omega
        · refine Or.inl ?_
          have : x2 = x := by
            funext i
            by_cases hi : i = ⟨j, hj⟩
            · rw [hi]
              exact Fin.ext (by omega)
            · exact b1 i hi
          rwa [this] at b3
    · rw [v2 x hx (f y) h, hlow, Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · intro a
        exact ⟨x, fun _ _ => rfl, le_refl _, a⟩
      · rintro ⟨x2, b1, b2, b3⟩
        rw [Fin.le_def] at b2
        have : x2 = x := by
          funext i
          by_cases hi : i = ⟨j, hj⟩
          · rw [hi]
            have := (x2 ⟨j, hj⟩).isLt
            exact Fin.ext (by omega)
          · exact b1 i hi
        rwa [this] at b3

include hsc hdj in
/-- All accumulators up to `n` can be computed. -/
lemma compute (M : ℕ) (hM : ∀ j, L j ≤ M) :
    ∀ n, n ≤ Ks + D →
    ∃ f : (Wire L q K → Bool) → _,
      Step (19 * (Ks + D * M)) (19 * Fintype.card (Site L) * (Ks + D * M)) f ∧
      ∀ y0, (∀ m x, y0 (cw scr m x) = false) → Done sig scr y0 n (f y0) := by
  have weaken : ∀ {d s d' s' : ℕ} {f : (Wire L q K → Bool) → _}, Step d s f → d ≤ d' → s ≤ s' →
      Step d' s' f := by
    rintro d s d' s' f ⟨C, a, b, c, e⟩ h1 h2
    exact ⟨C, a, b.trans h1, c.trans h2, e⟩
  have main : ∀ n, n ≤ Ks + D → ∃ f : (Wire L q K → Bool) → _,
      Step (19 * (min n Ks + (n - Ks) * M))
        (19 * Fintype.card (Site L) * (min n Ks + (n - Ks) * M)) f ∧
      ∀ y0, (∀ m x, y0 (cw scr m x) = false) → Done sig scr y0 n (f y0) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨id, weaken Step.id (Nat.zero_le _) (Nat.zero_le _), fun y0 h0 => ⟨?_, fun _ _ => rfl⟩⟩
      intro m _ x
      rw [id, h0]
      split_ifs with h
      · rw [Nat.le_zero.1 h]; rfl
      · rfl
    | succ n ih =>
      intro hn
      obtain ⟨f, hf, hspec⟩ := ih (by omega)
      by_cases hk : n < Ks
      · obtain ⟨g, hg, gspec⟩ := local_stage (q := q) (L := L) sig scr hsc hdj n hk
        refine ⟨g ∘ f, ?_, fun y0 h0 => gspec y0 _ (hspec y0 h0)⟩
        have e : min (n + 1) Ks + (n + 1 - Ks) * M = (min n Ks + (n - Ks) * M) + 1 := by
          have e1 : min (n + 1) Ks = min n Ks + 1 := by omega
          have e2 : n + 1 - Ks = 0 := by omega
          have e3 : n - Ks = 0 := by omega
          rw [e1, e2, e3]
          omega
        rw [e]
        exact weaken (Step.comp hf hg) (by rw [Nat.mul_succ]) (by rw [Nat.mul_succ])
      · set j := n - Ks with hj'
        have hj : j < D := by omega
        have hnj : n = Ks + j := by omega
        obtain ⟨g, hg, gspec⟩ := line_stage (q := q) (L := L) sig scr hsc j hj (L ⟨j, hj⟩) le_rfl
        refine ⟨g ∘ f, ?_, fun y0 h0 => ?_⟩
        · have e : min (n + 1) Ks + (n + 1 - Ks) * M = (min n Ks + j * M) + M := by
            have e1 : min (n + 1) Ks = min n Ks := by omega
            have e2 : n + 1 - Ks = j + 1 := by omega
            rw [e1, e2, Nat.succ_mul, add_assoc]
          rw [e]
          refine weaken (Step.comp hf hg) ?_ ?_
          · rw [Nat.mul_add 19 (min n Ks + j * M) M]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hM _)) _
          · rw [Nat.mul_add _ (min n Ks + j * M) M]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hM _)) _
        have hy := hspec y0 h0
        rw [hnj] at hy
        obtain ⟨s1, s2⟩ := gspec y0 _ hy
        refine ⟨fun m hm x => ?_, fun w hw => ?_⟩
        · show g (f y0) (cw scr m x) = _
          rw [s1 m hm x]
          by_cases h : m = Ks + j + 1
          · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
          · rw [if_neg h, hy.1 m hm]
            exact if_congr (by omega) rfl rfl
        · show g (f y0) w = _
          rw [s2 w hw, hy.2 w hw]
  intro n hn
  obtain ⟨f, hf, h⟩ := main n hn
  have hle : min n Ks + (n - Ks) * M ≤ Ks + D * M :=
    Nat.add_le_add (min_le_right _ _) (Nat.mul_le_mul_right _ (by omega))
  exact ⟨f, weaken hf (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_left _ hle), h⟩

include hsc hdj hL in
/-- A nearest-neighbour circuit for `±(2|0⟩⟨0| − I)` on the signal qubits, valid on inputs whose
accumulator qubits are zero. -/
theorem reflection (M : ℕ) (hM : ∀ j, L j ≤ M) (s : ℂ) (hs : star s * s = 1) :
    ∃ V : Circuit (Wire L q K), IsNN V ∧ Circuit.depth V ≤ 2 * (19 * (Ks + D * M)) + 1 ∧
      Circuit.size V ≤ 2 * (19 * Fintype.card (Site L) * (Ks + D * M)) + 1 ∧
      ∀ x y : Wire L q K → Bool, (∀ site m, y (Sum.inr (site, scr m)) = false) →
        Circuit.matrix V x y =
          if x = y then (if ∀ site k, y (Sum.inr (site, sig k)) = false then s else -s) else 0 := by
  classical
  obtain ⟨f, ⟨C, hnn, hd, hsz, hmono⟩, hspec⟩ :=
    compute (q := q) (L := L) sig scr hsc hdj M hM (Ks + D) le_rfl
  let x0 : Site L := fun j => ⟨0, hL j⟩
  let r : Wire L q K := cw scr (Ks + D) x0
  let d : Bool → ℂ := fun b => if b then -s else s
  have hd' : ∀ b, star (d b) * d b = 1 := by
    intro b
    cases b
    · exact hs
    · simp only [d, if_true, star_neg, neg_mul_neg]; exact hs
  let g : Gate (Wire L q K) := .one r (diagU d hd')
  have hg : IsNN (seq [g]) := by
    intro l hl h hh
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg0] at hh
    rw [List.mem_singleton.1 hh]
    trivial
  refine ⟨C ++ seq [g] ++ adjC C, nn_append (nn_append hnn hg) (adj_nn C hnn), ?_, ?_, ?_⟩
  · rw [depth_append, depth_append, adjC_depth, seq_depth, List.length_singleton]
    omega
  · rw [size_append, size_append, adjC_size, seq_size, List.length_singleton]
    omega
  intro x y hy
  have hmat : Circuit.matrix (C ++ seq [g] ++ adjC C) =
      (Circuit.matrix C)ᴴ * (g.matrix * Circuit.matrix C) := by
    rw [circ_append, circ_append, adjC_matrix C (nn_std C hnn)]
    show _ * (gmat [g] * _) = _
    rw [gmat_cons, gmat_nil, one_mul]
  have hZC := hmono.mul (mono_diag r d hd')
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    by_contra hne
    have hu := (Unitary.mem_iff.1 (circ_unitary C (nn_std C hnn))).1
    have := congrFun (congrFun hu a) b
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply, Finset.sum_eq_single (f a)] at this
    · rw [Matrix.star_apply, hmono, hmono, if_pos rfl, if_pos hab, star_one, one_mul] at this
      exact one_ne_zero this
    · intro z _ hz
      rw [Matrix.star_apply, hmono, if_neg hz, star_zero, zero_mul]
    · simp
  rw [hmat, Matrix.mul_apply, Finset.sum_eq_single (f x)]
  swap
  · intro z _ hz
    rw [Matrix.conjTranspose_apply, hmono, if_neg hz, star_zero, zero_mul]
  swap
  · simp
  rw [Matrix.conjTranspose_apply, hmono, if_pos rfl, star_one, one_mul, hZC]
  have hroot : f y r = acc sig y (Ks + D) x0 := by
    have := (hspec y fun m x => hy _ _).1 (Ks + D) (Nat.lt_succ_self _) x0
    rwa [if_pos le_rfl] at this
  have hval : acc sig y (Ks + D) x0 = true ↔ ¬ ∀ site k, y (Sum.inr (site, sig k)) = false := by
    rw [acc_all sig y D le_rfl]
    constructor
    · rintro ⟨x', _, _, h⟩ hall
      obtain ⟨k, _, hk⟩ := (acc_local sig y Ks le_rfl x').1 h
      rw [sw, hall] at hk
      exact Bool.false_ne_true hk
    · intro h
      push Not at h
      obtain ⟨site, k, hk⟩ := h
      refine ⟨site, fun i hi => absurd i.isLt (not_lt.2 hi), fun i _ => ?_, ?_⟩
      · exact Fin.le_def.2 (Nat.zero_le _)
      · exact (acc_local sig y Ks le_rfl site).2 ⟨k, k.isLt, Bool.eq_true_of_not_eq_false hk⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, id_eq, Function.comp_apply, mul_one]
    show d (f x r) = _
    rw [hroot]
    by_cases hz : ∀ site k, x (Sum.inr (site, sig k)) = false
    · rw [if_pos hz]
      have : acc sig x (Ks + D) x0 = false :=
        Bool.eq_false_iff.2 fun h => hval.1 h hz
      rw [this]; rfl
    · rw [if_neg hz, hval.2 hz]; rfl
  · have : f x ≠ f y := fun h => hxy (inj _ _ h)
    rw [if_neg (by simpa using this), if_neg hxy]

end Refl

end Lattice

end OptLocalHamSim.Dev.T5
end

section
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T5

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T16

/-! ### A proper colouring of the Pauli summands -/

lemma greedy {α : Type} [Fintype α] [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hs : ∀ a b, adj a b → adj b a) (Δ : ℕ)
    (hd : ∀ a, (Finset.univ.filter fun b => adj a b ∧ b ≠ a).card ≤ Δ) :
    ∃ col : α → Fin (Δ + 1), ∀ a b, a ≠ b → col a = col b → ¬ adj a b := by
  have : ∀ s : Finset α, ∃ col : α → Fin (Δ + 1),
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → col a = col b → ¬ adj a b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun a ha => by simp at ha⟩
    | insert v s hv ih =>
      obtain ⟨col, hcol⟩ := ih
      set used := (s.filter fun b => adj v b).image col with hused
      have hlt : used.card < Δ + 1 := by
        refine Nat.lt_succ_of_le (Finset.card_image_le.trans (le_trans ?_ (hd v)))
        refine Finset.card_le_card fun b hb => ?_
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, hb.2, fun h => hv (h ▸ hb.1)⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin (Δ + 1), k ∉ used := by
        by_contra h
        push Not at h
        have : used = Finset.univ := Finset.eq_univ_iff_forall.2 h
        rw [this, Finset.card_univ, Fintype.card_fin] at hlt
        exact lt_irrefl _ hlt
      refine ⟨Function.update col v k, fun a ha b hb hab heq hadj => ?_⟩
      rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
      · exact hab (h1.trans h2.symm)
      · have hbv : b ≠ v := fun h => hv (h ▸ h2)
        rw [h1, Function.update_self, Function.update_of_ne hbv] at heq
        refine hk (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨h2, h1 ▸ hadj⟩, heq.symm⟩)
      · have hav : a ≠ v := fun h => hv (h ▸ h1)
        rw [h2, Function.update_self, Function.update_of_ne hav] at heq
        exact hk (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨h1, h2 ▸ hs _ _ hadj⟩, heq⟩)
      · have hav : a ≠ v := fun h => hv (h ▸ h1)
        have hbv : b ≠ v := fun h => hv (h ▸ h2)
        rw [Function.update_of_ne hav, Function.update_of_ne hbv] at heq
        exact hcol a h1 b h2 hab heq hadj
  obtain ⟨col, h⟩ := this Finset.univ
  exact ⟨col, fun a b => h a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

variable {D q : ℕ} {L : Fin D → ℕ} {R J : ℝ}

def ball (y : Site L) (r : ℕ) : Finset (Site L) := Finset.univ.filter fun x => l1dist y x ≤ r

lemma card_ball (y : Site L) (r : ℕ) : (ball y r).card ≤ (2 * r + 1) ^ D := by
  have hb : ∀ x ∈ ball y r, ∀ j, Int.natAbs ((y j : ℤ) - (x j : ℤ)) ≤ r := by
    intro x hx j
    have hx' : l1dist y x ≤ r := (Finset.mem_filter.mp hx).2
    unfold l1dist at hx'
    exact le_trans (Finset.single_le_sum (f := fun j => Int.natAbs ((y j : ℤ) - (x j : ℤ)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hx'
  let f : Site L → (Fin D → Fin (2 * r + 1)) := fun x j =>
    Fin.ofNat (2 * r + 1) (((x j : ℤ) - (y j : ℤ) + r).toNat)
  have : (ball y r).card ≤ (Finset.univ : Finset (Fin D → Fin (2 * r + 1))).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb' hab
    funext j
    have h1 := hb a ha j
    have h2 := hb b hb' j
    have h3 := congrArg Fin.val (congrFun hab j)
    simp only [f, Fin.val_ofNat] at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact Fin.ext (by omega)
  simpa using this

variable {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}

lemma summand_ne (a : Summand h) : h a.1.1 ≠ 0 := by
  intro h0
  apply a.2.2
  simp [pauliCoeff, h0]

lemma summand_subset_ball (hh : IsLocalHam R J h) (a : Summand h) (y : Site L)
    (hy : y ∈ a.1.1) : a.1.1 ⊆ ball y ⌊R⌋₊ := by
  intro x hx
  have hd := (hh.2.2.1 _ (summand_ne a)).2
  have h1 : l1dist y x ≤ diam a.1.1 :=
    le_trans (Finset.le_sup (f := fun x => l1dist y x) hx)
      (Finset.le_sup (f := fun y => a.1.1.sup fun x => l1dist y x) hy)
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.le_floor (le_trans (by exact_mod_cast h1) hd)

def NZ (D q ρ : ℕ) : ℕ := 2 ^ ((2 * ρ + 1) ^ D) * 4 ^ (q * (2 * ρ + 1) ^ D)

lemma card_summands_at (hh : IsLocalHam R J h) (y : Site L) :
    (Finset.univ.filter fun a : Summand h => y ∈ a.1.1).card ≤ NZ D q ⌊R⌋₊ := by
  set B := ball y ⌊R⌋₊ with hB
  let T := B.powerset ×ˢ (Finset.univ : Finset (B → Fin q → Fin 4))
  let f : Summand h → Finset (Site L) × (B → Fin q → Fin 4) :=
    fun a => (a.1.1, fun z k => a.1.2 (z.1, k))
  have h1 : (Finset.univ.filter fun a : Summand h => y ∈ a.1.1).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun a ha => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at ha
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      exact Finset.mem_powerset.mpr (summand_subset_ball hh a y ha.2)
    · intro a ha b _ hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨e1, e2⟩ := Prod.mk.inj hab
      refine Subtype.ext (Prod.ext e1 (funext fun d => ?_))
      by_cases hd : d.1 ∈ a.1.1
      · have hdB : d.1 ∈ B := summand_subset_ball hh a y ha.2 hd
        exact congrFun (congrFun e2 ⟨d.1, hdB⟩) d.2
      · rw [a.2.1 d hd, b.2.1 d (e1 ▸ hd)]
  refine h1.trans ?_
  have hc : B.card ≤ (2 * ⌊R⌋₊ + 1) ^ D := card_ball y _
  have e : T.card = 2 ^ B.card * 4 ^ (q * B.card) := by
    simp only [T, Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, ← pow_mul]
  rw [e, NZ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hc)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hc))

noncomputable def ncol (D q : ℕ) (R : ℝ) : ℕ := (2 * ⌊R⌋₊ + 1) ^ D * NZ D q ⌊R⌋₊ + 1

lemma exists_coloring (hh : IsLocalHam R 1 h) :
    ∃ col : Summand h → Fin (ncol D q R), IsProperColoring col := by
  classical
  obtain ⟨col, hcol⟩ := greedy (fun a b : Summand h => ¬ Disjoint a.1.1 b.1.1)
    (fun a b h1 h2 => h1 h2.symm) ((2 * ⌊R⌋₊ + 1) ^ D * NZ D q ⌊R⌋₊) (fun a => by
      obtain ⟨y0, hy0⟩ := (hh.2.2.1 _ (summand_ne a)).1
      have hcard : a.1.1.card ≤ (2 * ⌊R⌋₊ + 1) ^ D :=
        (Finset.card_le_card (summand_subset_ball hh a y0 hy0)).trans (card_ball _ _)
      have : (Finset.univ.filter fun b : Summand h => ¬ Disjoint a.1.1 b.1.1 ∧ b ≠ a)
          ⊆ a.1.1.biUnion fun y => Finset.univ.filter fun b : Summand h => y ∈ b.1.1 := by
        intro b hb
        rw [Finset.mem_filter, Finset.not_disjoint_iff] at hb
        obtain ⟨_, ⟨y, h1, h2⟩, _⟩ := hb
        exact Finset.mem_biUnion.mpr ⟨y, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
      refine le_trans (Finset.sum_le_sum fun y _ => card_summands_at hh y) ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard)
  exact ⟨col, fun a b hab he => not_not.1 (hcol a b hab he)⟩

/-! ### Padding the residual table -/

lemma sum_pad {M : Type*} [AddCommMonoid M] (A N : ℕ) (hAN : A ≤ N) (f : Fin A → M)
    (g : Fin N → M) (h1 : ∀ i : Fin N, ∀ hi : (i : ℕ) < A, g i = f ⟨i, hi⟩)
    (h2 : ∀ i : Fin N, A ≤ (i : ℕ) → g i = 0) : ∑ i, g i = ∑ j, f j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hAN
  rw [Fin.sum_univ_add]
  have a : ∑ i : Fin A, g (Fin.castAdd e i) = ∑ j, f j :=
    Finset.sum_congr rfl fun i _ => h1 (Fin.castAdd e i) i.isLt
  have b : ∑ i : Fin e, g (Fin.natAdd A i) = 0 :=
    Finset.sum_eq_zero fun i _ => h2 _ (by simp)
  rw [a, b, add_zero]

lemma solves_pad {n : Type} [Fintype n] [DecidableEq n] {A N : ℕ} (hAN : A ≤ N)
    (c : Fin A → ℂ) (ω : Fin A → ℝ) (P : Fin A → Matrix n n ℂ)
    (c' : Fin N → ℂ) (ω' : Fin N → ℝ) (P' : Fin N → Matrix n n ℂ)
    (h1 : ∀ i : Fin N, ∀ hi : (i : ℕ) < A, c' i = c ⟨i, hi⟩ ∧ ω' i = ω ⟨i, hi⟩ ∧ P' i = P ⟨i, hi⟩)
    (h2 : ∀ i : Fin N, A ≤ (i : ℕ) → c' i = 0) (p : ℕ) (E : ℝ → Matrix n n ℂ)
    (hE : SolvesResidual c ω P p E) : SolvesResidual c' ω' P' p E := by
  have e1 : tableGen c' ω' P' = tableGen c ω P := by
    funext s
    unfold tableGen
    refine sum_pad A N hAN _ _ (fun i hi => ?_) (fun i hi => ?_)
    · obtain ⟨a, b, d⟩ := h1 i hi
      rw [a, b, d]
    · rw [h2 i hi, zero_mul, zero_smul]
  refine ⟨hE.1, fun s => ?_, fun s => ?_⟩
  · rw [e1]; exact hE.2.1 s
  · rw [e1]
    have e2 : (fun j : ℕ => ∑ l, (c' l * (Complex.I * (ω' l : ℂ)) ^ (j + p) /
        ((j + p).factorial : ℂ) * (s : ℂ) ^ (j + p)) • P' l) =
        (fun j : ℕ => ∑ l, (c l * (Complex.I * (ω l : ℂ)) ^ (j + p) /
        ((j + p).factorial : ℂ) * (s : ℂ) ^ (j + p)) • P l) := by
      funext j
      refine sum_pad A N hAN _ _ (fun i hi => ?_) (fun i hi => ?_)
      · obtain ⟨a, b, d⟩ := h1 i hi
        rw [a, b, d]
      · rw [h2 i hi, zero_mul, zero_div, zero_mul, zero_smul]
    rw [e2]; exact hE.2.2 s

/-- Padded table size and site assignment. -/
lemma pad_table {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (A B : ℕ) (x : Fin A → S)
    (hx : ∀ y, (Finset.univ.filter fun l => x l = y).card ≤ B) :
    ∃ a : ℕ, A ≤ 2 ^ a ∧ 2 ^ a ≤ 2 * (A + 1) ∧ ∃ x' : Fin (2 ^ a) → S,
      (∀ i : Fin (2 ^ a), ∀ hi : (i : ℕ) < A, x' i = x ⟨i, hi⟩) ∧
      ∀ y, (Finset.univ.filter fun l => x' l = y).card ≤ 2 * B + 3 := by
  classical
  set v := Fintype.card S with hv
  have hv0 : 0 < v := Fintype.card_pos
  have hAB : A ≤ B * v := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin A)))
      (t := (Finset.univ : Finset S)) (f := x) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    refine (Finset.sum_le_sum fun y _ => hx y).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  set a := Nat.clog 2 (A + 1) with ha
  have h1 : A + 1 ≤ 2 ^ a := Nat.le_pow_clog one_lt_two _
  have h2 : 2 ^ a ≤ 2 * (A + 1) := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · have : a = 0 := by rw [ha, h0]; simp
      rw [this, h0]
      norm_num
    · have h3 := Nat.pow_pred_clog_lt_self one_lt_two (x := A + 1) (by omega)
      have h4 : 0 < a := Nat.clog_pos one_lt_two (by omega)
      have h5 : 2 ^ a = 2 ^ a.pred * 2 := by
        rw [← pow_succ]
        congr 1
        exact (Nat.succ_pred_eq_of_pos h4).symm
      rw [← ha] at h3
      omega
  have e := (Fintype.equivFin S).symm
  let g : ℕ → S := fun k => e ⟨k % v, Nat.mod_lt _ hv0⟩
  let x' : Fin (2 ^ a) → S := fun i =>
    if h : (i : ℕ) < A then x ⟨i, h⟩ else g ((i : ℕ) - A)
  refine ⟨a, by omega, h2, x', fun i hi => dif_pos hi, fun y => ?_⟩
  have hsub : (Finset.univ.filter fun l => x' l = y) ⊆
      ((Finset.univ.filter fun l : Fin A => x l = y).image
        fun l : Fin A => (⟨l, by have := l.isLt; omega⟩ : Fin (2 ^ a))) ∪
      (Finset.univ.filter fun i : Fin (2 ^ a) => A ≤ (i : ℕ) ∧ g ((i : ℕ) - A) = y) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union]
    by_cases h : (i : ℕ) < A
    · left
      simp only [x', dif_pos h] at hi
      exact Finset.mem_image.2 ⟨⟨i, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    · right
      simp only [x', dif_neg h] at hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hi.2⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have c1 : ((Finset.univ.filter fun l : Fin A => x l = y).image
      fun l : Fin A => (⟨l, by have := l.isLt; omega⟩ : Fin (2 ^ a))).card ≤ B :=
    Finset.card_image_le.trans (hx y)
  have c2 : (Finset.univ.filter fun i : Fin (2 ^ a) => A ≤ (i : ℕ) ∧ g ((i : ℕ) - A) = y).card
      ≤ B + 3 := by
    have : (Finset.univ.filter fun i : Fin (2 ^ a) => A ≤ (i : ℕ) ∧ g ((i : ℕ) - A) = y).card
        ≤ (Finset.range (B + 3)).card := by
      refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) - A) / v) (fun i _ => ?_) ?_
      · rw [Finset.mem_coe, Finset.mem_range]
        refine Nat.div_lt_of_lt_mul ?_
        have := i.isLt
        have e1 : v * (B + 3) = B * v + 3 * v := by ring
        omega
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_filter] at hi hj
        have hm : ((i : ℕ) - A) % v = ((j : ℕ) - A) % v := by
          have := e.injective (hi.2.2.trans hj.2.2.symm)
          exact Fin.mk.inj this
        have hd : ((i : ℕ) - A) / v = ((j : ℕ) - A) / v := hij
        have := Nat.div_add_mod ((i : ℕ) - A) v
        have := Nat.div_add_mod ((j : ℕ) - A) v
        rw [hm, hd] at *
        exact Fin.ext (by omega)
    simpa using this
  omega

/-! ### Reindexing -/

lemma norm_submatrix_left {m m' n : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    [Fintype n] [DecidableEq n] (e : m' ≃ m) (A : Matrix m n ℂ) :
    ‖A‖ ≤ ‖(A.submatrix e id : Matrix m' n ℂ)‖ := by
  set P : Matrix m m' ℂ := (1 : Matrix m m ℂ).submatrix id e with hP
  have Pv : ∀ i z, P i z = (1 : Matrix m m ℂ) i (e z) := fun _ _ => rfl
  have h1 : A = (P * (A.submatrix e id : Matrix m' n ℂ) : Matrix m n ℂ) := by
    ext i j
    have Av : ∀ z, (A.submatrix e id : Matrix m' n ℂ) z j = A (e z) j := fun _ => rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
    · rw [Pv, Av, e.apply_symm_apply, Matrix.one_apply_eq, one_mul]
    · intro z _ hz
      have : i ≠ e z := fun h => hz (by rw [h, e.symm_apply_apply])
      rw [Pv, Matrix.one_apply_ne this, zero_mul]
    · simp
  have h2 : ‖P‖ ≤ 1 := by
    refine norm_isometry_le P ?_
    ext i j
    have : (Pᴴ * P : Matrix m' m' ℂ) i j = (1 : Matrix m m ℂ) (e i) (e j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
      · rw [Matrix.conjTranspose_apply, Pv, Pv, Matrix.one_apply_eq, star_one, one_mul]
      · intro z _ hz
        rw [Matrix.conjTranspose_apply, Pv, Matrix.one_apply_ne hz, star_zero, zero_mul]
      · simp
    rw [this]
    simp [Matrix.one_apply, e.injective.eq_iff]
  conv_lhs => rw [h1]
  exact norm_mul_le_of_le_one_left P _ h2

/-- A unitary preserving a coordinate subspace also maps its complement away from it. -/
lemma block_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ unitary (Matrix n n ℂ)) (K : n → Prop) [DecidablePred K]
    (h : ∀ x y, K y → ¬ K x → U x y = 0) (x y : n) (hx : K x) (hy : ¬ K y) : U x y = 0 := by
  have e : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have col : ∀ j, ∑ i, Complex.normSq (U i j) = 1 := by
    intro j
    have h1 := congrFun (congrFun (Unitary.mem_iff.1 hU).1 j) j
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
    have h2 : ∑ i, (Complex.normSq (U i j) : ℂ) = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => (e (U i j)).symm
    exact_mod_cast h2
  have row : ∀ i, ∑ j, Complex.normSq (U i j) = 1 := by
    intro i
    have h1 := congrFun (congrFun (Unitary.mem_iff.1 hU).2 i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
    have h2 : ∑ j, (Complex.normSq (U i j) : ℂ) = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => ((e (U i j)).symm.trans (mul_comm _ _))
    exact_mod_cast h2
  set S := Finset.univ.filter K with hS
  have a : ∑ j ∈ S, ∑ i ∈ S, Complex.normSq (U i j) = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.cast_one, ← col j]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [h i j (Finset.mem_filter.1 hj).2 (fun hk => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)),
      map_zero]
  have b : ∑ i ∈ S, ∑ j, Complex.normSq (U i j) = S.card := by
    simp only [row, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm] at a
  have c : ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j => ¬ K j), Complex.normSq (U i j) = 0 := by
    have : ∀ i, ∑ j, Complex.normSq (U i j) = ∑ j ∈ S, Complex.normSq (U i j) +
        ∑ j ∈ Finset.univ.filter (fun j => ¬ K j), Complex.normSq (U i j) :=
      fun i => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    simp only [this, Finset.sum_add_distrib] at b
    linarith
  have d := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).1 c x
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  have e := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 d y
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  exact Complex.normSq_eq_zero.1 e

/-! ### Amplitude amplification on the lattice wires -/

section Amp

variable {Ks Ko : ℕ}

/-- Wires `=` (other ancillas) `⊕` (signal ancillas `⊕` data). -/
def wsplit : Wire L q (Ks + Ko) ≃ (Site L × Fin Ko) ⊕ ((Site L × Fin Ks) ⊕ Dat L q) :=
  (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _))).trans
    ((Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))

lemma wsplit_symm_sig (s : Site L × Fin Ks) :
    (wsplit (L := L) (q := q) (Ks := Ks) (Ko := Ko)).symm (Sum.inr (Sum.inl s)) =
      Sum.inr (s.1, Fin.castAdd Ko s.2) := rfl

lemma wsplit_symm_other (s : Site L × Fin Ko) :
    (wsplit (L := L) (q := q) (Ks := Ks) (Ko := Ko)).symm (Sum.inl s) =
      Sum.inr (s.1, Fin.natAdd Ks s.2) := rfl

/-- The register decomposition of the basis states. -/
def reg : ((Site L × Fin Ko → Bool) × ((Site L × Fin Ks → Bool) × (Dat L q → Bool))) ≃
    (Wire L q (Ks + Ko) → Bool) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr wsplit.symm (Equiv.refl _))

lemma reg_sig (t : (Site L × Fin Ko → Bool) × ((Site L × Fin Ks → Bool) × (Dat L q → Bool)))
    (s : Site L) (k : Fin Ks) : reg t (Sum.inr (s, Fin.castAdd Ko k)) = t.2.1 (s, k) := by
  have : (wsplit (L := L) (q := q) (Ks := Ks) (Ko := Ko)) (Sum.inr (s, Fin.castAdd Ko k)) =
      Sum.inr (Sum.inl (s, k)) := by
    rw [← wsplit_symm_sig (q := q) (s, k), Equiv.apply_symm_apply]
  show Sum.elim t.1 (Sum.elim t.2.1 t.2.2) (wsplit (Sum.inr (s, Fin.castAdd Ko k))) = _
  rw [this]
  rfl

lemma reg_other (t : (Site L × Fin Ko → Bool) × ((Site L × Fin Ks → Bool) × (Dat L q → Bool)))
    (s : Site L) (k : Fin Ko) : reg t (Sum.inr (s, Fin.natAdd Ks k)) = t.1 (s, k) := by
  have : (wsplit (L := L) (q := q) (Ks := Ks) (Ko := Ko)) (Sum.inr (s, Fin.natAdd Ks k)) =
      Sum.inl (s, k) := by
    rw [← wsplit_symm_other (q := q) (s, k), Equiv.apply_symm_apply]
  show Sum.elim t.1 (Sum.elim t.2.1 t.2.2) (wsplit (Sum.inr (s, Fin.natAdd Ks k))) = _
  rw [this]
  rfl

/-- All the non-signal ancillas vanish. -/
def ZW (y : Wire L q (Ks + Ko) → Bool) : Prop :=
  ∀ (s : Site L) (k : Fin Ko), y (Sum.inr (s, Fin.natAdd Ks k)) = false

instance : DecidablePred (ZW (L := L) (q := q) (Ks := Ks) (Ko := Ko)) := fun y =>
  inferInstanceAs (Decidable (∀ (s : Site L) (k : Fin Ko), y (Sum.inr (s, Fin.natAdd Ks k)) = false))

lemma ZW_reg (t : (Site L × Fin Ko → Bool) × ((Site L × Fin Ks → Bool) × (Dat L q → Bool))) :
    ZW (reg t) ↔ t.1 = fun _ => false := by
  unfold ZW
  simp only [reg_other]
  constructor
  · intro h
    funext ⟨s, k⟩
    exact h s k
  · intro h s k
    rw [h]

lemma iotaZero_eq :
    iotaZero (Dd := Dat L q → Bool) (fun _ : Site L × Fin Ko => false)
        (fun _ : Site L × Fin Ks => false) =
      (iota0 (L := L) (q := q) (K := Ks + Ko)).submatrix reg id := by
  ext t d
  rw [Matrix.submatrix_apply, id, iota_apply]
  unfold iotaZero
  rw [Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  have hz : reg ((fun _ => false), ((fun _ => false), d)) =
      zext (L := L) (q := q) (K := Ks + Ko) d := by
    funext w
    rcases w with w | ⟨s, k⟩
    · rfl
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [reg_sig]; rfl
      · rw [reg_other]; rfl
  rw [← hz, reg.injective.eq_iff]
  obtain ⟨a, b, c⟩ := t
  simp only [Prod.mk.injEq]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
/-- One step of oblivious amplitude amplification, as a circuit identity. -/
lemma amplify (B V W : Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ)
    (hB : B ∈ unitary (Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ))
    (hpres : ∀ u v, ZW v → ¬ ZW u → B u v = 0)
    (hV : ∀ x y, ZW y → V x y = if x = y then
      (if ∀ s k, y (Sum.inr (s, Fin.castAdd Ko k)) = false then 1 else -1) else 0)
    (hW : ∀ x y, ZW y → W x y = if x = y then
      (if ∀ s k, y (Sum.inr (s, Fin.castAdd Ko k)) = false then -1 else 1) else 0)
    (Ahat E : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (hA : (iota0 (L := L) (q := q) (K := Ks + Ko))ᴴ * B * iota0 (L := L) (q := q) (K := Ks + Ko) =
      (1 / 2 : ℂ) • Ahat)
    (hE : E ∈ Matrix.unitaryGroup (Dat L q → Bool) ℂ) (hδ : ‖Ahat - E‖ ≤ 1) :
    ‖((B * (W * (Bᴴ * (V * B)))) * iota0 (L := L) (q := q) (K := Ks + Ko) -
        iota0 (L := L) (q := q) (K := Ks + Ko) * E :
          Matrix (Wire L q (Ks + Ko) → Bool) (Dat L q → Bool) ℂ)‖ ≤ 4 * ‖Ahat - E‖ := by
  set w0 : Site L × Fin Ko → Bool := fun _ => false with hw0
  set s0 : Site L × Fin Ks → Bool := fun _ => false with hs0
  set B' := B.submatrix (reg (L := L) (q := q) (Ks := Ks) (Ko := Ko)) reg with hB'
  set ι := iota0 (L := L) (q := q) (K := Ks + Ko) with hι
  have hB'u := submatrix_unitary (reg (L := L) (q := q) (Ks := Ks) (Ko := Ko)) hB
  have hZ : iotaZero (Dd := Dat L q → Bool) w0 s0 = ι.submatrix reg id := iotaZero_eq
  have hK : PreservesK (S := Site L × Fin Ks → Bool) (Dd := Dat L q → Bool) w0 B' := by
    intro v
    set u := B' *ᵥ (iotaSig (Dd := Dat L q → Bool) w0 *ᵥ v) with hu
    have hzero : ∀ t, t.1 ≠ w0 → u t = 0 := by
      intro t ht
      rw [hu, Matrix.mulVec_mulVec]
      refine Finset.sum_eq_zero fun y _ => mul_eq_zero_of_left ?_ _
      · show ∑ z, B' t z * iotaSig (S := Site L × Fin Ks → Bool) (Dd := Dat L q → Bool) w0 z y = 0
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z.1 = w0 ∧ z.2 = y
        · have : B' t z = 0 := by
            rw [hB', Matrix.submatrix_apply]
            exact hpres _ _ ((ZW_reg z).2 hz.1) (fun h => ht ((ZW_reg t).1 h))
          rw [this, zero_mul]
        · unfold iotaSig
          rw [Matrix.of_apply, if_neg hz, mul_zero]
    refine ⟨fun y => u (w0, y), ?_⟩
    funext t
    rw [Matrix.mulVecLin_apply]
    show ∑ y, iotaSig (Dd := Dat L q → Bool) w0 t y * u (w0, y) = u t
    by_cases ht : t.1 = w0
    · rw [Finset.sum_eq_single t.2]
      · unfold iotaSig
        rw [Matrix.of_apply, if_pos ⟨ht, rfl⟩, one_mul, ← ht]
      · intro y _ hy
        unfold iotaSig
        rw [Matrix.of_apply, if_neg (fun h => hy h.2.symm), zero_mul]
      · simp
    · rw [hzero t ht]
      refine Finset.sum_eq_zero fun y _ => ?_
      unfold iotaSig
      rw [Matrix.of_apply, if_neg (fun h => ht h.1), zero_mul]
  have hAB : (iotaZero (Dd := Dat L q → Bool) w0 s0)ᴴ * B' *
      iotaZero (Dd := Dat L q → Bool) w0 s0 = (1 / 2 : ℂ) • Ahat := by
    rw [hZ, hB', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact hA
  have hl := lemma_15 (W := Site L × Fin Ko → Bool) (S := Site L × Fin Ks → Bool)
    (Dd := Dat L q → Bool) w0 s0 B' hB'u hK Ahat hAB
  have h15 := (hl.2 E hE hδ)
  -- the circuit agrees with the amplified operator on clean inputs
  have clean : ∀ (X : Matrix (Wire L q (Ks + Ko) → Bool) (Dat L q → Bool) ℂ),
      (∀ u d, ¬ ZW u → X u d = 0) →
      ∀ (M : Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ) (sg : ℂ),
      (∀ x y, ZW y → M x y = if x = y then
        (if ∀ s k, y (Sum.inr (s, Fin.castAdd Ko k)) = false then sg else -sg) else 0) →
      (M * X : Matrix _ (Dat L q → Bool) ℂ) = Matrix.of (fun u d =>
        (if ∀ s k, u (Sum.inr (s, Fin.castAdd Ko k)) = false then sg else -sg) * X u d) := by
    intro X hX M sg hM
    ext u d
    rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_eq_single u]
    · by_cases hu : ZW u
      · rw [hM u u hu, if_pos rfl]
      · rw [hX u d hu, mul_zero, mul_zero]
    · intro z _ hz
      by_cases hzz : ZW z
      · rw [hM u z hzz, if_neg (Ne.symm hz), zero_mul]
      · rw [hX z d hzz, mul_zero]
    · simp
  have presX : ∀ (M : Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ)
      (X : Matrix (Wire L q (Ks + Ko) → Bool) (Dat L q → Bool) ℂ),
      (∀ u v, ZW v → ¬ ZW u → M u v = 0) → (∀ u d, ¬ ZW u → X u d = 0) →
      ∀ u d, ¬ ZW u → (M * X : Matrix _ (Dat L q → Bool) ℂ) u d = 0 := by
    intro M X hM hX u d hu
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : ZW z
    · rw [hM u z hz hu, zero_mul]
    · rw [hX z d hz, mul_zero]
  have hι0 : ∀ u d, ¬ ZW u → ι u d = 0 := by
    intro u d hu
    rw [hι, iota_apply, if_neg]
    intro h
    exact hu fun s k => by rw [h]; rfl
  have hBH : ∀ u v, ZW v → ¬ ZW u → Bᴴ u v = 0 := by
    intro u v hv hu
    rw [Matrix.conjTranspose_apply, block_unitary B hB ZW hpres v u hv hu, star_zero]
  have h1 := presX B ι hpres hι0
  have hV' : ∀ x y, ZW y → V x y = if x = y then
      (if ∀ s k, y (Sum.inr (s, Fin.castAdd Ko k)) = false then (1:ℂ) else -1) else 0 := hV
  have h2 : ∀ u d, ¬ ZW u → (V * (B * ι : Matrix _ (Dat L q → Bool) ℂ) :
      Matrix _ (Dat L q → Bool) ℂ) u d = 0 := by
    intro u d hu
    rw [clean _ h1 V 1 hV', Matrix.of_apply, h1 u d hu, mul_zero]
  have h3 := presX Bᴴ _ hBH h2
  set Rm : Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ :=
    Matrix.diagonal (fun u => if ∀ s k, u (Sum.inr (s, Fin.castAdd Ko k)) = false then 1 else -1)
    with hRm
  have hVR : (V * (B * ι : Matrix _ (Dat L q → Bool) ℂ) : Matrix _ (Dat L q → Bool) ℂ) =
      (Rm * (B * ι : Matrix _ (Dat L q → Bool) ℂ) : Matrix _ (Dat L q → Bool) ℂ) := by
    rw [clean _ h1 V 1 hV']
    ext u d
    rw [Matrix.of_apply, hRm, Matrix.diagonal_mul]
  have hWR : ∀ X : Matrix (Wire L q (Ks + Ko) → Bool) (Dat L q → Bool) ℂ,
      (∀ u d, ¬ ZW u → X u d = 0) → (W * X : Matrix _ (Dat L q → Bool) ℂ) =
        -(Rm * X : Matrix _ (Dat L q → Bool) ℂ) := by
    intro X hX
    have hW' : ∀ x y, ZW y → W x y = if x = y then
        (if ∀ s k, y (Sum.inr (s, Fin.castAdd Ko k)) = false then (-1:ℂ) else -(-1)) else 0 := by
      intro x y hy
      rw [hW x y hy, neg_neg]
    rw [clean X hX W (-1) hW']
    ext u d
    rw [Matrix.of_apply, Matrix.neg_apply, hRm, Matrix.diagonal_mul]
    split_ifs <;> ring
  have key : ((B * (W * (Bᴴ * (V * B)))) * ι : Matrix _ (Dat L q → Bool) ℂ) =
      -((B * (Rm * (Bᴴ * (Rm * (B * ι : Matrix _ (Dat L q → Bool) ℂ) :
        Matrix _ (Dat L q → Bool) ℂ) : Matrix _ (Dat L q → Bool) ℂ) :
        Matrix _ (Dat L q → Bool) ℂ) : Matrix _ (Dat L q → Bool) ℂ)) := by
    simp only [Matrix.mul_assoc]
    have h3' := h3
    rw [hVR] at h3' ⊢
    rw [hWR _ h3', Matrix.mul_neg]
  have hR : Rsig (W := Site L × Fin Ko → Bool) (Dd := Dat L q → Bool) s0 = Rm.submatrix reg reg := by
    ext t t'
    rw [Matrix.submatrix_apply, hRm]
    unfold Rsig
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    refine if_congr reg.injective.eq_iff.symm ?_ rfl
    refine if_congr ?_ rfl rfl
    simp only [reg_sig]
    constructor
    · intro h s k
      rw [h]
    · intro h
      funext ⟨s, k⟩
      exact h s k
  have final : (oaaCircuit s0 B' * iotaZero (Dd := Dat L q → Bool) w0 s0 -
        iotaZero (Dd := Dat L q → Bool) w0 s0 * E :
          Matrix _ (Dat L q → Bool) ℂ) =
      (((B * (W * (Bᴴ * (V * B)))) * ι - ι * E : Matrix _ (Dat L q → Bool) ℂ)).submatrix reg id := by
    rw [key, hZ]
    unfold oaaCircuit
    rw [hR, hB', Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.neg_mul]
    have e1 : ∀ M : Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ,
        (M.submatrix reg reg * ι.submatrix reg id :
          Matrix _ (Dat L q → Bool) ℂ) = (M * ι : Matrix _ (Dat L q → Bool) ℂ).submatrix reg id :=
      fun M => Matrix.submatrix_mul_equiv M ι reg reg id
    have e2 : (ι.submatrix reg id * E : Matrix _ (Dat L q → Bool) ℂ) =
        (ι * E : Matrix _ (Dat L q → Bool) ℂ).submatrix reg id := by
      ext a b
      rfl
    rw [e1, e2]
    simp only [Matrix.mul_assoc]
    rfl
  refine (norm_submatrix_left reg _).trans ?_
  rw [← final]
  exact h15.1.trans h15.2

end Amp

end OptLocalHamSim.Dev.T5
end

section
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T5

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T16 Filter Topology

/-! ### Unitarity of the product formula and of Pauli strings -/

section Unit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma ps_herm' (σ : ι → Fin 4) : (pauliString σ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold pauliString
  rw [Matrix.of_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : ∀ (k : Fin 4) (a b : Bool), star (pauliMat k b a) = pauliMat k a b := by
    intro k a b
    fin_cases k <;> cases a <;> cases b <;> simp [pauliMat]
  exact this _ _ _

lemma ps_unitary' (σ : ι → Fin 4) : pauliString σ ∈ unitary (Matrix (ι → Bool) (ι → Bool) ℂ) := by
  have sq : pauliString σ * pauliString σ = 1 := by
    have one : ∀ (k : Fin 4) (a c : Bool),
        ∑ b : Bool, pauliMat k a b * pauliMat k b c = if a = c then 1 else 0 := by
      intro k a c
      rw [Fintype.sum_bool]
      fin_cases k <;> cases a <;> cases c <;> simp [pauliMat]
    ext x y
    rw [Matrix.mul_apply]
    unfold pauliString
    simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => pauliMat (σ i) (x i) b * pauliMat (σ i) b (y i))]
    simp only [one]
    by_cases h : x = y
    · subst h
      simp
    · rw [Matrix.one_apply_ne h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, (ps_herm' σ).eq]
  exact ⟨sq, sq⟩

variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}

lemma suzuki_unitary (H : Fin c → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (p : ℕ) (s : ℝ) :
    suzuki H p s ∈ unitary (Matrix n n ℂ) := by
  have base : ∀ t : ℝ, suzuki2 H t ∈ unitary (Matrix n n ℂ) := by
    intro t
    refine mul_mem (Submonoid.list_prod_mem _ fun M hM => ?_)
      (Submonoid.list_prod_mem _ fun M hM => ?_)
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hM
      exact evol_unitary _ (hH j) _
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_reverse.1 hM)
      exact evol_unitary _ (hH j) _
  have aux : ∀ (k : ℕ) (t : ℝ), suzukiAux H k t ∈ unitary (Matrix n n ℂ) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
      intro t
      rw [suzukiAux]
      exact mul_mem (mul_mem (pow_mem (ih _) _) (ih _)) (pow_mem (ih _) _)
  exact aux _ _

end Unit

variable {D q : ℕ} {L : Fin D → ℕ}

lemma colorHam_herm {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {c : ℕ}
    (col : Summand h → Fin c) (j : Fin c) : (colorHam col j).IsHermitian := by
  unfold colorHam Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [summandMat, Matrix.conjTranspose_smul, (ps_herm' _).eq, Complex.star_def,
    Complex.conj_ofReal]

lemma Ham_herm {R J : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hh : IsLocalHam R J h) : (Ham h).IsHermitian := by
  unfold Ham Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun Z _ => (hh.1 Z).eq

lemma evol_pow {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (t : ℝ) (r : ℕ) :
    evol G t ^ r = evol G (r * t) := by
  unfold evol
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  ring

lemma ev_log (K s ε : ℝ) (k : ℕ) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, K * (Real.log M) ^ k / M ^ s ≤ ε := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  have h3 := h2.eventually (eventually_le_nhds hε)
  refine h3.mono fun M hM => ?_
  rw [Real.rpow_natCast] at hM
  rwa [mul_div_assoc]

/-! ### Embedding the block circuit into more ancillas -/

lemma nn_map {K K' : ℕ} (φ : Wire L q K → Wire L q K') (hφ : Function.Injective φ)
    (hs : ∀ w, wireSite (φ w) = wireSite w) (U : Circuit (Wire L q K)) (hU : IsNN U) :
    IsNN (mapCirc φ hφ U) := by
  intro l hl g hg
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have := hU l0 hl0 g0 hg0
  cases g0 with
  | one _ _ => trivial
  | two a b h u =>
    obtain ⟨h1, h2⟩ := this
    refine ⟨h1, ?_⟩
    rw [hs, hs]
    exact h2
  | fanout _ _ _ _ => exact this.elim

lemma map_depth {K K' : ℕ} (φ : Wire L q K → Wire L q K') (hφ : Function.Injective φ)
    (U : Circuit (Wire L q K)) : Circuit.depth (mapCirc φ hφ U) = Circuit.depth U := by
  simp [mapCirc, Circuit.depth]

lemma map_size {K K' : ℕ} (φ : Wire L q K → Wire L q K') (hφ : Function.Injective φ)
    (U : Circuit (Wire L q K)) : Circuit.size (mapCirc φ hφ U) = Circuit.size U := by
  simp [mapCirc, Circuit.size, mapLayer, Function.comp_def]

lemma iota_sandwich {K : ℕ} (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ)
    (d d' : Dat L q → Bool) :
    ((iota0 (L := L) (q := q) (K := K))ᴴ * M * iota0 (L := L) (q := q) (K := K) :
      Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) d d' = M (zext d) (zext d') := by
  have e : ((iota0 (L := L) (q := q) (K := K))ᴴ * M * iota0 (L := L) (q := q) (K := K) :
      Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) d d' =
      ∑ z, (iota0 (L := L) (q := q) (K := K))ᴴ d z * M z (zext d') := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [mul_iota]
  rw [e, Finset.sum_eq_single (zext d)]
  · rw [Matrix.conjTranspose_apply, iota_apply, if_pos rfl, star_one, one_mul]
  · intro z _ hz
    rw [Matrix.conjTranspose_apply, iota_apply, if_neg hz, star_zero, zero_mul]
  · simp

end OptLocalHamSim.Dev.T5

open scoped Matrix.Norms.L2Operator

namespace OptLocalHamSim

open ConstDepthUnitary OptLocalHamSim.Dev.T16 OptLocalHamSim.Dev.T5 Filter

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem chk_theorem_5 (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (R cm cp : ℝ) (hcm : 0 < cm)
    (hcmp : cm ≤ cp) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
        ∀ h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, IsLocalHam R 1 h →
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
          ∃ U : ConstDepthUnitary.Circuit (Wire L q K), IsNN U ∧
            (U.depth : ℝ) ≤ C * M ∧
            (U.size : ℝ) ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
            ((K * ∏ j, L j : ℕ) : ℝ) ≤ C * ((∏ j, L j : ℕ) : ℝ) ∧
            ‖(U.matrix * iota0 (L := L) (q := q) (K := K) - iota0 (L := L) (q := q) (K := K) * evol (Ham h) τ :
              Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ Real.exp (-M) := by
  have hcp : 0 < cp := lt_of_lt_of_le hcm hcmp
  obtain ⟨p, hp, hp2, hpD⟩ : ∃ p : ℕ, Even p ∧ 2 ≤ p ∧ D < p :=
    ⟨2 * (D / 2 + 1), even_two_mul _, by omega, by omega⟩
  set c := ncol D q R with hc
  obtain ⟨Ctab, B, ρ, cs, ωs, hcs, hωs, h7⟩ := lemma_7 D q hD hq R p hp hp2 c
  set θ : ℝ := ((p : ℝ) - D) / (2 * ((p : ℝ) + 1)) with hθ
  have hpDr : (D : ℝ) < p := by exact_mod_cast hpD
  have hθ0 : 0 < θ := div_pos (by linarith) (by positivity)
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    have : (0:ℝ) ≤ D := Nat.cast_nonneg D
    have : (0:ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  set Cpar : ℝ := 4 / θ + 1 with hCpar
  set Ct : ℝ := 2 * (|Ctab| + 1) with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨M1, C1, hC1, Ks, Kw, hleaf⟩ :=
    lcu_block_encoding D q hD hq R p hp hp2 c (2 * B + 3) ρ Ct cm cp Cpar hcm hcmp
  have hs5 : (0:ℝ) < ((p : ℝ) - D) / 2 := by linarith
  have ev : ∀ᶠ M : ℝ in atTop, M1 ≤ M ∧ Real.exp 1 ≤ M ∧
      ((p : ℝ) + 1) * θ / 4 * (Real.log M) ^ 1 / M ^ (1:ℝ) ≤ 1 ∧
      ωs * θ / 4 * (Real.log M) ^ 1 / M ^ (1 - θ) ≤ 1 / 2 ∧
      2 * cs * Ct * cp ^ D * (ωs * θ / 4) ^ p * (Real.log M) ^ p / M ^ (((p : ℝ) - D) / 2)
        ≤ 1 / 8 := by
    refine (eventually_ge_atTop M1).and ((eventually_ge_atTop _).and
      ((ev_log _ _ _ _ one_pos one_pos).and
        ((ev_log _ _ _ _ (by linarith) (by norm_num)).and (ev_log _ _ _ _ hs5 (by norm_num)))))
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ev
  set Ko : ℕ := Kw + (Ks + D + 1) with hKo
  set C : ℝ := max (3 * C1 + 80 * ((Ks : ℝ) + D * cp + 1)) ((Ks + Ko : ℕ) : ℝ) with hCdef
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M0, C, hC, Ks + Ko, fun M hM L hL h hh τ hτ hτ1 => ?_⟩
  obtain ⟨hMM1, hMe, ev2, ev4, ev5⟩ := hM0 M hM
  have he : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have hM1 : 1 < M := by linarith
  have hMpos : 0 < M := by linarith
  have hlog1 : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hMpos).2 hMe
  have hlog : 0 < Real.log M := by linarith
  have hlogM : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos hMpos
    linarith
  have hLpos : ∀ j, 0 < L j := by
    intro j
    have : (0:ℝ) < L j := lt_of_lt_of_le (mul_pos hcm hMpos) (hL j).1
    exact_mod_cast this
  set v : ℕ := ∏ j, L j with hv
  have hv1 : 1 ≤ v := Finset.prod_pos fun j _ => hLpos j
  have hv1r : (1:ℝ) ≤ v := by exact_mod_cast hv1
  have hvD : (v : ℝ) ≤ cp ^ D * M ^ D := by
    rw [← mul_pow, hv, Nat.cast_prod]
    refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => (hL j).2).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Site L) = v := by
    rw [Fintype.card_pi]
    simp [hv]
  have : Nonempty (Site L) := ⟨fun j => ⟨0, hLpos j⟩⟩
  -- the residual table
  obtain ⟨col, hcol⟩ := exists_coloring (R := R) hh
  obtain ⟨A, x, cc, ω, σ, hA, hper, hrad, hbd, hsolve⟩ := h7 L h hh col hcol
  obtain ⟨a, hAa, haA, x', hx', hper'⟩ := pad_table A B x hper
  set cc' : Fin (2 ^ a) → ℂ := fun i => if h : (i : ℕ) < A then cc ⟨i, h⟩ else 0 with hcc'
  set ω' : Fin (2 ^ a) → ℝ := fun i => if h : (i : ℕ) < A then ω ⟨i, h⟩ else 0 with hω'
  set σ' : Fin (2 ^ a) → Dat L q → Fin 4 :=
    fun i => if h : (i : ℕ) < A then σ ⟨i, h⟩ else fun _ => 0 with hσ'
  have hsize : ((2 ^ a : ℕ) : ℝ) ≤ Ct * v := by
    have h1 : ((2 ^ a : ℕ) : ℝ) ≤ 2 * ((A : ℝ) + 1) := by exact_mod_cast haA
    have h2 : (A : ℝ) ≤ |Ctab| * v :=
      hA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
    rw [hCt]
    nlinarith
  have hrad' : ∀ l (dq : Dat L q), σ' l dq ≠ 0 → l1dist (x' l) dq.1 ≤ ρ := by
    intro l dq hne
    by_cases hl : (l : ℕ) < A
    · simp only [hσ', dif_pos hl] at hne
      rw [hx' l hl]
      exact hrad _ _ hne
    · simp only [hσ', dif_neg hl] at hne
      exact absurd rfl hne
  -- parameters
  set Q : ℕ := ⌈4 * M / (θ * Real.log M)⌉₊ with hQdef
  have hθlog : 0 < θ * Real.log M := mul_pos hθ0 hlog
  have hQge : 4 * M / (θ * Real.log M) ≤ Q := Nat.le_ceil _
  have hQlt : (Q : ℝ) < 4 * M / (θ * Real.log M) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hθlog.le)
  have hQp : p + 1 ≤ Q := by
    have h1 : ((p : ℝ) + 1) ≤ 4 * M / (θ * Real.log M) := by
      rw [pow_one, Real.rpow_one, div_le_one hMpos] at ev2
      rw [le_div_iff₀ hθlog]
      linarith
    have : ((p + 1 : ℕ) : ℝ) ≤ Q := by
      push_cast
      exact h1.trans hQge
    exact_mod_cast this
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ1
  have hQlog : (Q : ℝ) * Real.log M ≤ Cpar * M := by
    have h1 := mul_le_mul_of_nonneg_right hQlt.le hlog.le
    have e : (4 * M / (θ * Real.log M) + 1) * Real.log M = 4 / θ * M + Real.log M := by
      have := hθ0.ne'
      have := hlog.ne'
      field_simp
    rw [hCpar]
    linarith
  set s : ℝ := τ / Q with hs
  have hs0 : 0 < s := div_pos hτ hQpos
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hQpos]
    exact hτ1.trans (by exact_mod_cast hQ1)
  set S := suzuki (colorHam col) p s with hS
  have hSu : S ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :=
    suzuki_unitary _ (colorHam_herm col) _ _
  set d : LCUData (Dat L q → Bool) :=
    ⟨2 ^ a, cc', ω', fun l => pauliString (σ' l), S, p, Q, Q, s, cs, ωs⟩ with hd
  set E : ℝ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
    fun t => (suzuki (colorHam col) p t)ᴴ * evol (Ham h) t with hEdef
  have hE : SolvesResidual d.c d.ω d.P d.p E := by
    refine solves_pad hAa cc ω (fun l => pauliString (σ l)) cc' ω' (fun l => pauliString (σ' l))
      (fun i hi => ?_) (fun i hi => ?_) p E hsolve
    · exact ⟨dif_pos hi, dif_pos hi, congrArg pauliString (dif_pos hi)⟩
    · exact dif_neg (not_lt.2 hi)
  have hccb : ∀ l, ‖d.c l‖ ≤ d.cs := by
    intro l
    show ‖cc' l‖ ≤ cs
    by_cases hl : (l : ℕ) < A
    · simp only [hcc', dif_pos hl]
      exact (hbd _).1
    · simp only [hcc', dif_neg hl, norm_zero]
      linarith
  have hωb : ∀ l, |d.ω l| ≤ d.ωs := by
    intro l
    show |ω' l| ≤ ωs
    by_cases hl : (l : ℕ) < A
    · simp only [hω', dif_pos hl]
      exact (hbd _).2
    · simp only [hω', dif_neg hl, abs_zero]
      linarith
  -- the degree weight
  set ξ : ℝ := M ^ θ with hξdef
  have hξ1 : 1 < ξ := Real.one_lt_rpow hM1 hθ0
  have hξ0 : 0 < ξ := by linarith
  have hQinv : 1 / (Q : ℝ) ≤ θ * Real.log M / (4 * M) := by
    have h1 := one_div_le_one_div_of_le (div_pos (by linarith) hθlog) hQge
    rwa [one_div_div] at h1
  have htω : d.tω ≤ ωs / Q := by
    show ωs * (τ / Q) ≤ ωs / Q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by linarith) hτ1) hQpos.le
  have htω0 : 0 ≤ d.tω := mul_nonneg (by show (0:ℝ) ≤ ωs; linarith) hs0.le
  have htω' : d.tω ≤ ωs * θ / 4 * (Real.log M / M) := by
    refine htω.trans ?_
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hQinv (by linarith)).trans (le_of_eq ?_)
    field_simp
  have htξ : d.tω * ξ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right htω' hξ0.le).trans (le_trans (le_of_eq ?_) ev4)
    rw [pow_one, Real.rpow_sub hMpos, Real.rpow_one, ← hξdef]
    have := hξ0.ne'
    have := hMpos.ne'
    field_simp
  have htξ1 : d.tω * ξ < 1 := lt_of_le_of_lt htξ (by norm_num)
  have hrA : (d.r : ℝ) * d.Aξ ξ ≤ 1 / 8 := by
    have hQs : (Q : ℝ) * s = τ := by
      rw [hs]
      field_simp
    have e1 : (d.r : ℝ) * d.Aξ ξ = cs * ((2 ^ a : ℕ) : ℝ) * τ * d.tω ^ p * ξ ^ (p + 1) /
        ((p.factorial : ℝ) * (1 - d.tω * ξ)) := by
      rw [← hQs]
      show (Q : ℝ) * (cs * ((2 ^ a : ℕ) : ℝ) * s * d.tω ^ p * ξ ^ (p + 1) /
        ((p.factorial : ℝ) * (1 - d.tω * ξ))) = _
      ring
    have hden : (1:ℝ) / 2 ≤ (p.factorial : ℝ) * (1 - d.tω * ξ) := by
      have h1 : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
      have h2 : (1:ℝ) / 2 ≤ 1 - d.tω * ξ := by linarith
      have := mul_le_mul h1 h2 (by norm_num) (by positivity)
      linarith
    have hcs0 : (0:ℝ) ≤ cs := by linarith
    have hnum : cs * ((2 ^ a : ℕ) : ℝ) * τ * d.tω ^ p * ξ ^ (p + 1) ≤
        cs * (Ct * (cp ^ D * M ^ D)) * 1 * (ωs * θ / 4 * (Real.log M / M)) ^ p * ξ ^ (p + 1) := by
      have hA2 : ((2 ^ a : ℕ) : ℝ) ≤ Ct * (cp ^ D * M ^ D) :=
        hsize.trans (mul_le_mul_of_nonneg_left hvD hCt0.le)
      gcongr
    have hξp : ξ ^ (p + 1) = M ^ (((p : ℝ) - D) / 2) := by
      rw [hξdef, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      congr 1
      rw [hθ]
      push_cast
      field_simp
    set w : ℝ := M ^ (((p : ℝ) - D) / 2) with hw
    have hw0 : 0 < w := Real.rpow_pos_of_pos hMpos _
    have hww : M ^ D * (w * w) = M ^ p := by
      rw [hw, ← Real.rpow_add hMpos, ← Real.rpow_natCast M D, ← Real.rpow_add hMpos,
        ← Real.rpow_natCast M p]
      congr 1
      ring
    have e2 : cs * (Ct * (cp ^ D * M ^ D)) * 1 * (ωs * θ / 4 * (Real.log M / M)) ^ p * w =
        (2 * cs * Ct * cp ^ D * (ωs * θ / 4) ^ p * (Real.log M) ^ p / w) / 2 := by
      rw [mul_pow, div_pow (Real.log M), ← hww]
      have := hw0.ne'
      have := hMpos.ne'
      field_simp
    rw [e1]
    have hnum0 : 0 ≤ cs * ((2 ^ a : ℕ) : ℝ) * τ * d.tω ^ p * ξ ^ (p + 1) := by positivity
    refine (div_le_div_of_nonneg_left hnum0 (by norm_num) hden).trans ?_
    rw [hξp] at hnum ⊢
    rw [e2] at hnum
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hCu : d.C ∈ Matrix.unitaryGroup (Dat L q → Bool) ℂ := hSu
  have hPu : ∀ l, d.P l ∈ Matrix.unitaryGroup (Dat L q → Bool) ℂ := fun l => ps_unitary' _
  have l10 := lemma_10 d (Nat.two_pow_pos a) hQ1 hQp hs0 hcs hωs hccb hωb hCu hPu E hE ξ hξ1 htξ1
  have herr := l10.1 hrA
  have hbounds := l10.2 hrA htξ
  -- the exact evolution
  set U0 := evol (Ham h) τ with hU0
  have hHh := Ham_herm hh
  have hU0u : U0 ∈ Matrix.unitaryGroup (Dat L q → Bool) ℂ := evol_unitary _ hHh _
  have hCE : (d.C * E d.h) ^ d.r = U0 := by
    have e1 : d.C * E d.h = evol (Ham h) s := by
      show S * (Sᴴ * evol (Ham h) s) = _
      rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, (Unitary.mem_iff.1 hSu).2,
        Matrix.one_mul]
    rw [e1]
    show evol (Ham h) s ^ Q = _
    rw [evol_pow, hU0]
    congr 1
    rw [hs]
    field_simp
  have hξQ : Real.exp (4 * M) ≤ ξ ^ Q := by
    rw [hξdef, Real.rpow_def_of_pos hMpos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := (div_le_iff₀ hθlog).1 hQge
    linarith
  have hδ : ‖d.AhatQ - U0‖ ≤ 4 * Real.exp (-(4 * M)) := by
    rw [← hCE]
    refine herr.trans ?_
    have h1 : Real.exp (1 / 8) + 2 ≤ 4 := by
      have : Real.exp (1 / 8) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        have := Real.log_two_gt_d9
        linarith
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div₀ (by norm_num) h1 (Real.exp_pos _) hξQ
  have hexp3 : 16 ≤ Real.exp (3 * M) := by
    have h1 : (2.7:ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h2 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : (16:ℝ) ≤ Real.exp 1 ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
    rw [h2] at h3
    exact h3.trans (Real.exp_le_exp.2 (by linarith))
  have hfinal : 4 * (4 * Real.exp (-(4 * M))) ≤ Real.exp (-M) := by
    have e : Real.exp (-M) = Real.exp (3 * M) * Real.exp (-(4 * M)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hδ1 : ‖d.AhatQ - U0‖ ≤ 1 := by
    have := Real.exp_pos (-M)
    have h1 : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-(4 * M))
    linarith
  -- the block encoding circuit
  obtain ⟨U, hUnn, hUd, hUs, hUpres, hUblock⟩ :=
    hleaf M (le_trans (hM0 M hM).1 le_rfl) L hL h hh col hcol a hsize x' σ' cc' ω' hper' hrad'
      s cs ωs hs0 hs1 hcs hωs Q Q hQ1 hQp hQlog hQlog d hd hbounds.2.2.2.2.1
      (fun l β hβ => hbounds.2.2.2.2.2 l β hβ)
  -- embed it
  have hKle : Ks + Kw ≤ Ks + Ko := by omega
  set φ : Wire L q (Ks + Kw) → Wire L q (Ks + Ko) :=
    Sum.map id (Prod.map id (Fin.castLE hKle)) with hφdef
  have hφ : Function.Injective φ :=
    Sum.map_injective.2 ⟨Function.injective_id,
      Function.Injective.prodMap Function.injective_id (Fin.castLE_injective hKle)⟩
  have hφs : ∀ w, wireSite (φ w) = wireSite w := by
    rintro (w | w) <;> rfl
  set Bc := mapCirc φ hφ U with hBc
  have hBnn : IsNN Bc := nn_map φ hφ hφs U hUnn
  set Bm := Circuit.matrix Bc with hBm
  have hBlift : Bm = lift φ (Circuit.matrix U) := mapCirc_matrix φ hφ U (nn_std U hUnn)
  have hBu : Bm ∈ unitary (Matrix (Wire L q (Ks + Ko) → Bool) (Wire L q (Ks + Ko) → Bool) ℂ) :=
    circ_unitary Bc (nn_std Bc hBnn)
  -- images of the smaller ancilla registers
  have hsmall : ∀ (site : Site L) (k : Fin Kw),
      φ (Sum.inr (site, Fin.natAdd Ks k)) =
        Sum.inr (site, Fin.natAdd Ks (Fin.castAdd (Ks + D + 1) k)) := by
    intro site k
    rfl
  have hout : ∀ (site : Site L) (k : Fin Ko), Kw ≤ (k : ℕ) →
      Sum.inr (site, Fin.natAdd Ks k) ∉ Set.range φ := by
    rintro site k hk ⟨w, hw⟩
    rcases w with w | ⟨s', k'⟩
    · exact Sum.inl_ne_inr hw
    · have h1 := (Prod.mk.inj (Sum.inr.inj hw)).2
      have h2 := congrArg Fin.val h1
      simp only [id, Fin.val_castLE, Fin.val_natAdd] at h2
      have := k'.isLt
      omega
  have hpres : ∀ u w : Wire L q (Ks + Ko) → Bool, ZW w → ¬ ZW u → Bm u w = 0 := by
    intro u w hw hu
    rw [hBlift, lift_apply]
    split_ifs with hoff
    swap
    · rfl
    unfold ZW at hu
    push Not at hu
    obtain ⟨site, k, hk⟩ := hu
    by_cases hkw : (k : ℕ) < Kw
    · refine hUpres _ _ (fun site' k' => ?_) ⟨site, ⟨k, hkw⟩, ?_⟩
      · rw [Function.comp_apply, hsmall]
        exact hw _ _
      · rw [Function.comp_apply, hsmall]
        exact Bool.eq_true_of_not_eq_false hk
    · refine absurd ?_ hk
      rw [hoff _ (hout site k (not_lt.1 hkw))]
      exact hw _ _
  have hzext : ∀ e : Dat L q → Bool,
      (zext (L := L) (q := q) (K := Ks + Ko) e) ∘ φ = zext e := by
    intro e
    funext w
    rcases w with w | w <;> rfl
  have hblock : (iota0 (L := L) (q := q) (K := Ks + Ko))ᴴ * Bm *
      iota0 (L := L) (q := q) (K := Ks + Ko) = (1 / 2 : ℂ) • d.AhatQ := by
    rw [← hUblock]
    ext e e'
    rw [iota_sandwich, iota_sandwich, hBlift, lift_apply, if_pos, hzext, hzext]
    rintro (w | w) hw
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · rfl
  -- the reflection
  have hMx : ∀ j, L j ≤ ⌊cp * M⌋₊ := fun j => Nat.le_floor (hL j).2
  set sig : Fin Ks → Fin (Ks + Ko) := Fin.castAdd Ko with hsig
  set scr : Fin (Ks + D + 1) → Fin (Ks + Ko) :=
    fun m => Fin.natAdd Ks (Fin.natAdd Kw m) with hscr
  have hscrinj : Function.Injective scr := fun m m' e =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ e)
  have hdj : ∀ k m, sig k ≠ scr m := by
    intro k m e
    have := congrArg Fin.val e
    simp only [hsig, hscr, Fin.val_castAdd, Fin.val_natAdd] at this
    have := k.isLt
    omega
  have hZWscr : ∀ w : Wire L q (Ks + Ko) → Bool, ZW w →
      ∀ site m, w (Sum.inr (site, scr m)) = false := fun w hw site m => hw site _
  obtain ⟨V, hVnn, hVd, hVs, hVm⟩ := reflection (q := q) (L := L) sig scr hscrinj hdj hLpos
    ⌊cp * M⌋₊ hMx 1 (by simp)
  obtain ⟨W, hWnn, hWd, hWs, hWm⟩ := reflection (q := q) (L := L) sig scr hscrinj hdj hLpos
    ⌊cp * M⌋₊ hMx (-1) (by simp)
  have hamp := amplify (Ks := Ks) (Ko := Ko) Bm (Circuit.matrix V) (Circuit.matrix W) hBu hpres
    (fun x y hy => hVm x y (hZWscr y hy))
    (fun x y hy => by
      have := hWm x y (hZWscr y hy)
      rwa [neg_neg] at this)
    d.AhatQ U0 hblock hU0u hδ1
  set Tot := Bc ++ V ++ adjC Bc ++ W ++ Bc with hTot
  have hTm : Circuit.matrix Tot =
      Bm * (Circuit.matrix W * (Bmᴴ * (Circuit.matrix V * Bm))) := by
    rw [hTot, circ_append, circ_append, circ_append, circ_append,
      adjC_matrix Bc (nn_std Bc hBnn), ← hBm]
  have hTnn : IsNN Tot :=
    nn_append (nn_append (nn_append (nn_append hBnn hVnn) (adj_nn Bc hBnn)) hWnn) hBnn
  have hTd : Circuit.depth Tot = 3 * Circuit.depth U + Circuit.depth V + Circuit.depth W := by
    rw [hTot, depth_append, depth_append, depth_append, depth_append, adjC_depth, hBc, map_depth]
    ring
  have hTs : Circuit.size Tot = 3 * Circuit.size U + Circuit.size V + Circuit.size W := by
    rw [hTot, size_append, size_append, size_append, size_append, adjC_size, hBc, map_size]
    ring
  -- resources
  set P : ℝ := (Ks : ℝ) + D * cp + 1 with hP
  have hP1 : 1 ≤ P := by
    have h1 : (0:ℝ) ≤ D * cp := mul_nonneg (Nat.cast_nonneg _) hcp.le
    have h2 : (0:ℝ) ≤ Ks := Nat.cast_nonneg _
    rw [hP]; linarith
  have hrow : ((Ks + D * ⌊cp * M⌋₊ : ℕ) : ℝ) ≤ P * M := by
    have h1 : ((⌊cp * M⌋₊ : ℕ) : ℝ) ≤ cp * M := Nat.floor_le (mul_nonneg hcp.le hMpos.le)
    have h2 : (Ks : ℝ) ≤ Ks * M := le_mul_of_one_le_right (Nat.cast_nonneg _) hM1.le
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D)
    push_cast
    rw [hP]
    linarith only [h2, h3, hMpos]
  have hPM : 1 ≤ P * M := one_le_mul_of_one_le_of_one_le hP1 hM1.le
  have hCC : 3 * C1 + 80 * P ≤ C := le_max_left _ _
  have hdepthR : ∀ X : Circuit (Wire L q (Ks + Ko)),
      Circuit.depth X ≤ 2 * (19 * (Ks + D * ⌊cp * M⌋₊)) + 1 →
      (Circuit.depth X : ℝ) ≤ 40 * (P * M) := by
    intro X hX
    have h1 : (Circuit.depth X : ℝ) ≤ 2 * (19 * ((Ks + D * ⌊cp * M⌋₊ : ℕ) : ℝ)) + 1 := by
      exact_mod_cast hX
    linarith
  have hsizeR : ∀ X : Circuit (Wire L q (Ks + Ko)),
      Circuit.size X ≤ 2 * (19 * Fintype.card (Site L) * (Ks + D * ⌊cp * M⌋₊)) + 1 →
      (Circuit.size X : ℝ) ≤ 40 * (v : ℝ) * (P * M) := by
    intro X hX
    rw [hcard] at hX
    have h1 : (Circuit.size X : ℝ) ≤
        2 * (19 * (v : ℝ) * ((Ks + D * ⌊cp * M⌋₊ : ℕ) : ℝ)) + 1 := by
      exact_mod_cast hX
    have h2 := mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg (α := ℝ) v)
    have h3 : 1 ≤ (v : ℝ) * (P * M) := one_le_mul_of_one_le_of_one_le hv1r hPM
    linarith only [h1, h2, h3]
  refine ⟨Tot, hTnn, ?_, ?_, ?_, ?_⟩
  · rw [hTd]
    push_cast
    have h1 := hdepthR V hVd
    have h2 := hdepthR W hWd
    have h3 := mul_le_mul_of_nonneg_right hCC hMpos.le
    linarith only [h1, h2, h3, hUd]
  · rw [hTs]
    push_cast [-Nat.cast_prod]
    have h1 := hsizeR V hVs
    have h2 := hsizeR W hWs
    have h3 := mul_le_mul_of_nonneg_right hCC (mul_nonneg (Nat.cast_nonneg (α := ℝ) v) hMpos.le)
    have h4 : (Circuit.size U : ℝ) ≤ C1 * v * M := hUs
    show _ ≤ C * (v : ℝ) * M
    linarith only [h1, h2, h3, h4]
  · show (((Ks + Ko) * v : ℕ) : ℝ) ≤ C * (v : ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · rw [hTm]
    exact hamp.trans ((mul_le_mul_of_nonneg_left hδ (by norm_num)).trans hfinal)

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_theorem_5 := @OptLocalHamSim.chk_theorem_5
