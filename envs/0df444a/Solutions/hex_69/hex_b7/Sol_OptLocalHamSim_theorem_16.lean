-- Prove2me | solution 1 for OptLocalHamSim.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:08:20.662671+00:00
-- url     : https://prove2.me/submissions/15da727d-3199-4f97-93c9-bf9b1bd80c11

import Mathlib
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Definitions.hex_e1.hex_6b.Def_OptLocalHamSim_boxOf
import Definitions.hex_26.hex_11.Def_OptLocalHamSim_descProd
import Theorems.hex_74.hex_9f.Thm_OptLocalHamSim_theorem_5
import Theorems.hex_e3.hex_41.Thm_OptLocalHamSim_lemma_4
import Theorems.hex_bb.hex_d2.Thm_OptLocalHamSim_eq_102_103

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

lemma lift_extend {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ)
    (a b : α → Bool) :
    lift f A (Function.extend f a fun _ => false) (Function.extend f b fun _ => false) = A a b := by
  rw [lift_apply, if_pos, extend_comp_self hf, extend_comp_self hf]
  intro i hi
  rw [extend_off _ _ hi, extend_off _ _ hi]

lemma lift_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (lift f) := by
  intro A B h
  ext a b
  rw [← lift_extend hf A a b, ← lift_extend hf B a b, h]

noncomputable local instance instCStarM (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

lemma lift_norm {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    ‖lift f A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (liftHom f hf) (lift_injective hf) A

lemma lift_exp {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (NormedSpace.exp A) = NormedSpace.exp (lift f A) := by
  have hc : Continuous (liftHom f hf) :=
    (liftHom f hf).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  letI : NormedAlgebra ℚ (Matrix (α → Bool) (α → Bool) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (β → Bool) (β → Bool) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (liftHom f hf) hc A

lemma lift_evol {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ)
    (t : ℝ) : lift f (evol A t) = evol (lift f A) t := by
  unfold evol
  rw [lift_exp hf, lift_smul]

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

lemma eq_lift_of_supportedOn {f : α → β} (S : Set β) (hS : S ⊆ Set.range f)
    (G : Matrix (β → Bool) (β → Bool) ℂ) (hG : SupportedOn S G)
    (hf : Function.Injective f) :
    G = lift f (G.submatrix (fun a => Function.extend f a fun _ => false)
      (fun a => Function.extend f a fun _ => false)) := by
  classical
  ext u v
  rw [lift_apply]
  split_ifs with h
  · rw [Matrix.submatrix_apply]
    by_cases h' : ∀ i, i ∉ S → u i = v i
    · refine hG.2 u v _ _ h' ?_ ?_
      · intro i hi
        by_cases hif : i ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hif
          rw [hf.extend_apply, hf.extend_apply]
          exact h' _ hi
        · rw [extend_off _ _ hif, extend_off _ _ hif]
      · intro i hi
        obtain ⟨a, rfl⟩ := hS hi
        rw [hf.extend_apply, hf.extend_apply]
        exact ⟨rfl, rfl⟩
    · push Not at h'
      obtain ⟨i, hiS, hne⟩ := h'
      have hif : i ∈ Set.range f := by
        by_contra hc
        exact hne (h i hc)
      obtain ⟨a, rfl⟩ := hif
      rw [hG.1 u v ⟨_, hiS, hne⟩, hG.1]
      refine ⟨f a, hiS, ?_⟩
      rw [hf.extend_apply, hf.extend_apply]
      exact hne
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact hG.1 u v ⟨i, fun hc => hi (hS hc), hne⟩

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

lemma good_std {S : Set (Site L)} {c : Circuit (Wire L q K)} (h : Good S c) : Std c :=
  fun l hl g hg => nn_standard (h.1 l hl g hg)

lemma good_mono {S T : Set (Site L)} {c : Circuit (Wire L q K)} (h : Good S c) (hST : S ⊆ T) :
    Good T c :=
  ⟨h.1, fun l hl g hg w hw => hST (h.2 l hl g hg w hw)⟩

lemma good_nil (S : Set (Site L)) : Good S ([] : Circuit (Wire L q K)) :=
  ⟨fun l hl => by simp at hl, fun l hl => by simp at hl⟩

lemma good_append {S : Set (Site L)} {a b : Circuit (Wire L q K)} (ha : Good S a)
    (hb : Good S b) : Good S (a ++ b) := by
  constructor
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact ha.1 l h
    · exact hb.1 l h
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact ha.2 l h
    · exact hb.2 l h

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

lemma norm_unitary_le (U : Matrix n n ℂ) (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  refine norm_isometry_le U ?_
  rw [← Matrix.star_eq_conjTranspose]
  exact (Unitary.mem_iff.1 hU).1

lemma norm_mul_le_of_le_one_left {k : Type} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (B : Matrix n k ℂ) (hA : ‖A‖ ≤ 1) : ‖(A * B : Matrix m k ℂ)‖ ≤ ‖B‖ := by
  refine (Matrix.l2_opNorm_mul A B).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg B) hA

lemma norm_mul_le_of_le_one_right {k : Type} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (B : Matrix n k ℂ) (hB : ‖B‖ ≤ 1) : ‖(A * B : Matrix m k ℂ)‖ ≤ ‖A‖ := by
  refine (Matrix.l2_opNorm_mul A B).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg A) hB

lemma two_step (A B : Matrix m m ℂ) (a b : Matrix n n ℂ) (ι : Matrix m n ℂ)
    (hA : A ∈ unitary (Matrix m m ℂ)) (hb : b ∈ unitary (Matrix n n ℂ)) :
    ‖((A * B : Matrix m m ℂ) * ι - ι * (a * b) : Matrix m n ℂ)‖ ≤
      ‖(A * ι - ι * a : Matrix m n ℂ)‖ + ‖(B * ι - ι * b : Matrix m n ℂ)‖ := by
  have e : ((A * B : Matrix m m ℂ) * ι - ι * (a * b) : Matrix m n ℂ) =
      (A * (B * ι - ι * b : Matrix m n ℂ) : Matrix m n ℂ) +
        ((A * ι - ι * a : Matrix m n ℂ) * b : Matrix m n ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm ‖(A * ι - ι * a : Matrix m n ℂ)‖]
  exact add_le_add (norm_mul_le_of_le_one_left _ _ (norm_unitary_le A hA))
    (norm_mul_le_of_le_one_right _ _ (norm_unitary_le b hb))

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

lemma iota_mul (E : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (w : Wire L q K → Bool)
    (d : Dat L q → Bool) :
    (iota0 (L := L) (q := q) (K := K) * E :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d =
      if (∀ a, w (Sum.inr a) = false) then E (w ∘ Sum.inl) d else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (w ∘ Sum.inl)]
    · rw [iota_apply, if_pos, one_mul]
      funext x
      cases x with
      | inl x => rfl
      | inr a => exact h a
    · intro b _ hb
      rw [iota_apply, if_neg, zero_mul]
      intro e
      apply hb
      rw [e]
      rfl
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [iota_apply, if_neg, zero_mul]
    intro e
    exact h fun a => by rw [e]; rfl

lemma iota_isometry :
    ((iota0 (L := L) (q := q) (K := K))ᴴ * iota0 (L := L) (q := q) (K := K) :
      Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota_apply]
  rw [Finset.sum_eq_single (zext a)]
  · rw [if_pos rfl, star_one, one_mul, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      funext x
      exact congrFun h (Sum.inl x)
    · rintro rfl
      rfl
  · intro w _ hw
    rw [if_neg hw, star_zero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

lemma iota_norm : ‖iota0 (L := L) (q := q) (K := K)‖ ≤ 1 :=
  norm_isometry_le _ iota_isometry

end Iota

end OptLocalHamSim.Dev.T16
end

section
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.T16

open OptLocalHamSim ConstDepthUnitary

/-! ### Restricting to a box -/

section Box

variable {D q K : ℕ} {L s c : Fin D → ℕ}

/-- The translation of the block lattice into the box with corner `c`. -/
def emb (hc : ∀ j, c j + s j ≤ L j) (x : Site s) : Site L :=
  fun j => ⟨c j + (x j : ℕ), by have := (x j).2; have := hc j; omega⟩

variable (hc : ∀ j, c j + s j ≤ L j)

lemma emb_inj : Function.Injective (emb hc) := by
  intro x y h
  funext j
  have := congrArg Fin.val (congrFun h j)
  simp only [emb] at this
  exact Fin.ext (by omega)

lemma emb_l1dist (x y : Site s) : l1dist (emb hc x) (emb hc y) = l1dist x y := by
  unfold l1dist
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [emb]
  push_cast
  ring

lemma emb_diam (Z : Finset (Site s)) : diam (Z.image (emb hc)) = diam Z := by
  unfold diam
  rw [Finset.sup_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [Finset.sup_image]
  congr 1
  funext y
  simp only [Function.comp_apply]
  exact emb_l1dist hc x y

def embD (x : Dat s q) : Dat L q := (emb hc x.1, x.2)

def embA (x : Anc s K) : Anc L K := (emb hc x.1, x.2)

def embW : Wire s q K → Wire L q K := Sum.map (embD hc) (embA hc)

lemma embD_inj : Function.Injective (embD (q := q) hc) := by
  intro x y h
  simp only [embD, Prod.mk.injEq] at h
  exact Prod.ext (emb_inj hc h.1) h.2

lemma embA_inj : Function.Injective (embA (K := K) hc) := by
  intro x y h
  simp only [embA, Prod.mk.injEq] at h
  exact Prod.ext (emb_inj hc h.1) h.2

lemma embW_inj : Function.Injective (embW (q := q) (K := K) hc) :=
  Sum.map_injective.2 ⟨embD_inj hc, embA_inj hc⟩

lemma wireSite_embW (w : Wire s q K) : wireSite (embW hc w) = emb hc (wireSite w) := by
  cases w <;> rfl

noncomputable def extD (x : Dat s q → Bool) : Dat L q → Bool :=
  Function.extend (embD hc) x fun _ => false

noncomputable def restr (g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (Z : Finset (Site s)) : Matrix (Dat s q → Bool) (Dat s q → Bool) ℂ :=
  (g (Z.image (emb hc))).submatrix (extD hc) (extD hc)

variable {R : ℝ} {g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}

lemma restr_lift (hg : IsLocalHam R 1 g) (Z : Finset (Site s)) :
    g (Z.image (emb hc)) = lift (embD hc) (restr hc g Z) := by
  refine eq_lift_of_supportedOn (qubitsOf q (Z.image (emb hc))) ?_ _ (hg.2.1 _) (embD_inj hc)
  intro d hd
  simp only [qubitsOf, Set.mem_setOf_eq, Finset.mem_image] at hd
  obtain ⟨x, _, hx⟩ := hd
  exact ⟨(x, d.2), Prod.ext hx rfl⟩

lemma mem_qubitsOf_embD (Z : Finset (Site s)) (i : Dat s q) :
    embD hc i ∈ qubitsOf q (Z.image (emb hc)) ↔ i ∈ qubitsOf q Z := by
  simp only [qubitsOf, Set.mem_setOf_eq, embD]
  exact (emb_inj hc).mem_finset_image

lemma restr_supported (hg : IsLocalHam R 1 g) (Z : Finset (Site s)) :
    SupportedOn (qubitsOf q Z) (restr hc g Z) := by
  have hext : ∀ (x : Dat s q → Bool) (i : Dat s q), extD hc x (embD hc i) = x i :=
    fun x i => (embD_inj hc).extend_apply _ _ _
  constructor
  · rintro x y ⟨i, hi, hne⟩
    refine (hg.2.1 _).1 _ _ ⟨embD hc i, fun h => hi ((mem_qubitsOf_embD hc Z i).1 h), ?_⟩
    rwa [hext, hext]
  · intro x y x' y' h1 h2 h3
    have off : ∀ (a b : Dat s q → Bool), (∀ i, i ∉ qubitsOf q Z → a i = b i) →
        ∀ d, d ∉ qubitsOf q (Z.image (emb hc)) → extD hc a d = extD hc b d := by
      intro a b h d hd
      by_cases hr : d ∈ Set.range (embD hc)
      · obtain ⟨i, rfl⟩ := hr
        rw [hext, hext]
        exact h i fun hi => hd ((mem_qubitsOf_embD hc Z i).2 hi)
      · unfold extD
        rw [extend_off _ _ hr, extend_off _ _ hr]
    refine (hg.2.1 _).2 _ _ _ _ (off x y h1) (off x' y' h2) ?_
    intro d hd
    have hr : d ∈ Set.range (embD hc) := by
      simp only [qubitsOf, Set.mem_setOf_eq, Finset.mem_image] at hd
      obtain ⟨x, _, hx⟩ := hd
      exact ⟨(x, d.2), Prod.ext hx rfl⟩
    obtain ⟨i, rfl⟩ := hr
    rw [hext, hext, hext, hext]
    exact h3 i ((mem_qubitsOf_embD hc Z i).1 hd)

lemma restr_local (hg : IsLocalHam R 1 g) : IsLocalHam R 1 (restr hc g) := by
  have hnorm : ∀ Z : Finset (Site s), ‖restr hc g Z‖ = ‖g (Z.image (emb hc))‖ := by
    intro Z
    rw [restr_lift hc hg Z, lift_norm (embD_inj hc)]
  refine ⟨fun Z => (hg.1 _).submatrix _, restr_supported hc hg, ?_, ?_⟩
  · intro Z hZ
    have h0 : g (Z.image (emb hc)) ≠ 0 := by
      intro h
      apply hZ
      unfold restr
      rw [h]
      rfl
    obtain ⟨h1, h2⟩ := hg.2.2.1 _ h0
    rw [emb_diam] at h2
    exact ⟨Finset.image_nonempty.1 h1, h2⟩
  · intro x
    refine le_trans ?_ (hg.2.2.2 (emb hc x))
    simp only [hnorm]
    rw [← Finset.sum_image (f := fun Z => ‖g Z‖) (g := fun Z : Finset (Site s) => Z.image (emb hc))]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
      intro Z' hZ'
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 hZ'
      rw [Finset.mem_filter] at hZ ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hZ.2⟩
    · intro a _ b _ h
      exact Finset.image_injective (emb_inj hc) h

lemma restr_Ham (hg : IsLocalHam R 1 g) :
    HamOn g (Finset.univ.image (emb hc)) = lift (embD hc) (Ham (restr hc g)) := by
  have himg : Finset.univ.filter (fun Z : Finset (Site L) => Z ⊆ Finset.univ.image (emb hc)) =
      Finset.univ.image fun Z : Finset (Site s) => Z.image (emb hc) := by
    ext Z'
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨Z, _, hZ⟩ := Finset.subset_image_iff.1 h
      exact ⟨Z, Finset.mem_univ _, hZ⟩
    · rintro ⟨Z, _, rfl⟩
      exact ⟨Finset.mem_univ _, Finset.image_subset_image (Finset.subset_univ _)⟩
  unfold HamOn Ham
  rw [himg, Finset.sum_image, ← liftHom_apply _ (embD_inj hc), map_sum]
  · exact Finset.sum_congr rfl fun Z _ => restr_lift hc hg Z
  · intro a _ b _ h
    exact Finset.image_injective (emb_inj hc) h

lemma boxOf_eq (cs : List ℕ × List ℕ) (hc' : ∀ j : Fin D, cs.1.getD j 0 + cs.2.getD j 0 ≤ L j) :
    boxOf L cs = Finset.univ.image
      (emb (c := fun j : Fin D => cs.1.getD j 0) (s := fun j : Fin D => cs.2.getD j 0) hc') := by
  ext x
  simp only [boxOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    refine ⟨fun j => ⟨(x j : ℕ) - cs.1.getD j 0, by
      show (x j : ℕ) - cs.1.getD j 0 < cs.2.getD j 0
      have := h j; omega⟩, ?_⟩
    funext j
    refine Fin.ext ?_
    show cs.1.getD j 0 + ((x j : ℕ) - cs.1.getD j 0) = (x j : ℕ)
    have := h j
    omega
  · rintro ⟨y, rfl⟩ j
    show cs.1.getD j 0 ≤ cs.1.getD j 0 + (y j : ℕ) ∧
      cs.1.getD j 0 + (y j : ℕ) < cs.1.getD j 0 + cs.2.getD j 0
    have : (y j : ℕ) < cs.2.getD j 0 := (y j).2
    omega

/-! ### Embedding the block circuit -/

lemma block_iota (E : Matrix (Dat s q → Bool) (Dat s q → Bool) ℂ) :
    (lift (embW (q := q) (K := K) hc)
        ((iota0 (L := s) (q := q) (K := K) * E : Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ) *
          (iota0 (L := s) (q := q) (K := K))ᴴ) * iota0 (L := L) (q := q) (K := K) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      iota0 (L := L) (q := q) (K := K) * lift (embD hc) E := by
  classical
  ext w d
  rw [mul_iota, iota_mul, lift_apply, lift_apply]
  have hz : zext (q := q) (K := K) d ∘ embW hc = zext (d ∘ embD hc) := by
    funext x
    cases x <;> rfl
  have hP : ∀ (a : Wire s q K → Bool) (d' : Dat s q → Bool),
      (((iota0 (L := s) (q := q) (K := K) * E : Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ) *
        (iota0 (L := s) (q := q) (K := K))ᴴ :
          Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ)) a (zext d') =
      if (∀ y, a (Sum.inr y) = false) then E (a ∘ Sum.inl) d' else 0 := by
    intro a d'
    rw [← iota_mul, Matrix.mul_apply, Finset.sum_eq_single d']
    · rw [Matrix.conjTranspose_apply, iota_apply, if_pos rfl, star_one, mul_one]
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, iota_apply, if_neg, star_zero, mul_zero]
      intro e
      apply hb
      funext x
      exact (congrFun e (Sum.inl x)).symm
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [hz, hP]
  rw [← ite_and, ← ite_and]
  refine if_congr ?_ rfl rfl
  have rl : ∀ i : Dat L q, (Sum.inl i : Wire L q K) ∈ Set.range (embW (q := q) (K := K) hc) ↔
      i ∈ Set.range (embD (q := q) hc) := by
    intro i
    constructor
    · rintro ⟨x | x, hx⟩
      · exact ⟨x, Sum.inl.inj hx⟩
      · simp [embW] at hx
    · rintro ⟨x, rfl⟩
      exact ⟨Sum.inl x, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun i hi => h1 (Sum.inl i) fun h => hi ((rl i).1 h)⟩
    by_cases ha : (Sum.inr a : Wire L q K) ∈ Set.range (embW (q := q) (K := K) hc)
    · obtain ⟨x | x, hx⟩ := ha
      · simp [embW] at hx
      · rw [← hx]
        exact h2 x
    · exact h1 _ ha
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun y => h1 _⟩
    cases x with
    | inl i => exact h2 i fun h => hx ((rl i).2 h)
    | inr a => exact h1 a

lemma block_error (M : Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ)
    (E : Matrix (Dat s q → Bool) (Dat s q → Bool) ℂ) :
    ‖(lift (embW (q := q) (K := K) hc) M * iota0 (L := L) (q := q) (K := K) -
          iota0 (L := L) (q := q) (K := K) * lift (embD hc) E :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤
      ‖(M * iota0 (L := s) (q := q) (K := K) - iota0 (L := s) (q := q) (K := K) * E :
        Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ)‖ := by
  set ι := iota0 (L := s) (q := q) (K := K) with hι
  set ιL := iota0 (L := L) (q := q) (K := K) with hιL
  have h1 : (lift (embW (q := q) (K := K) hc) (ι * ιᴴ :
        Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ) * ιL :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) = ιL := by
    have := block_iota (q := q) (K := K) hc (1 : Matrix (Dat s q → Bool) (Dat s q → Bool) ℂ)
    rw [← hι, ← hιL, Matrix.mul_one, lift_one, Matrix.mul_one] at this
    exact this
  have h2 := block_iota (q := q) (K := K) hc E
  rw [← hι, ← hιL] at h2
  have h3 : (lift (embW (q := q) (K := K) hc) M * ιL -
        ιL * lift (embD hc) E : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (lift (embW (q := q) (K := K) hc)
        ((M * ι - ι * E : Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ) * ιᴴ) * ιL :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    have e : ((M * ι - ι * E : Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ) * ιᴴ :
          Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ) =
        M * (ι * ιᴴ : Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ) -
          (ι * E : Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ) * ιᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc]
    have lsub : ∀ X Y : Matrix (Wire s q K → Bool) (Wire s q K → Bool) ℂ,
        lift (embW (q := q) (K := K) hc) (X - Y) = lift (embW hc) X - lift (embW hc) Y :=
      fun X Y => map_sub (liftHom _ (embW_inj hc)) X Y
    rw [e, lsub,
      lift_mul (embW_inj hc), Matrix.sub_mul, Matrix.mul_assoc, h1, h2]
  rw [h3]
  refine (norm_mul_le_of_le_one_right _ _ ?_).trans ?_
  · rw [hιL]
    exact iota_norm
  rw [lift_norm (embW_inj hc)]
  refine norm_mul_le_of_le_one_right _ _ ?_
  rw [Matrix.l2_opNorm_conjTranspose, hι]
  exact iota_norm

lemma block_good (U : Circuit (Wire s q K)) (hU : IsNN U) :
    Good (Set.range (emb hc)) (mapCirc (embW hc) (embW_inj hc) U) := by
  have key : ∀ g : Gate (Wire s q K), IsNNGate g →
      IsNNGate (mapGate (embW hc) (embW_inj hc) g) ∧
      ∀ w ∈ (mapGate (embW hc) (embW_inj hc) g).support, wireSite w ∈ Set.range (emb hc) := by
    intro g hg
    constructor
    · cases g with
      | one q u => trivial
      | two p p' h u =>
        refine ⟨hg.1, ?_⟩
        rw [wireSite_embW, wireSite_embW, emb_l1dist]
        exact hg.2
      | fanout c T h1 h2 => exact hg.elim
    · intro w hw
      rw [mapGate_support] at hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨wireSite x, (wireSite_embW hc x).symm⟩
  constructor
  · intro l hl g hg
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact (key g0 (hU l0 hl0 g0 hg0)).1
  · intro l hl g hg
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact (key g0 (hU l0 hl0 g0 hg0)).2

lemma mapCirc_depth (U : Circuit (Wire s q K)) :
    Circuit.depth (mapCirc (embW hc) (embW_inj hc) U) = Circuit.depth U := by
  simp [mapCirc, Circuit.depth]

lemma mapCirc_size (U : Circuit (Wire s q K)) :
    Circuit.size (mapCirc (embW hc) (embW_inj hc) U) = Circuit.size U := by
  simp [mapCirc, mapLayer, Circuit.size, Function.comp_def]

end Box

/-! ### Assembly -/

section Assembly

variable {D q K : ℕ} {L : Fin D → ℕ} {R M B τ : ℝ}

/-- What Theorem 5 gives at scale `M`, time `τ`, for blocks with sides in `[lo, hi]`. -/
def BlockSim (D q K : ℕ) (R M B τ lo hi : ℝ) : Prop :=
  ∀ s : Fin D → ℕ, (∀ j, lo ≤ (s j : ℝ) ∧ (s j : ℝ) ≤ hi) →
    ∀ h : Finset (Site s) → Matrix (Dat s q → Bool) (Dat s q → Bool) ℂ, IsLocalHam R 1 h →
      ∃ U : Circuit (Wire s q K), IsNN U ∧ (U.depth : ℝ) ≤ B * M ∧
        (U.size : ℝ) ≤ B * ((∏ j, s j : ℕ) : ℝ) * M ∧
        ‖(U.matrix * iota0 (L := s) (q := q) (K := K) -
            iota0 (L := s) (q := q) (K := K) * evol (Ham h) τ :
            Matrix (Wire s q K → Bool) (Dat s q → Bool) ℂ)‖ ≤ Real.exp (-M)

lemma smul_local {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {J a : ℝ}
    (hh : IsLocalHam R J h) (ha : |a| * J ≤ 1) :
    IsLocalHam R 1 (fun Z => (a : ℂ) • h Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z
    show ((a : ℂ) • h Z)ᴴ = (a : ℂ) • h Z
    rw [Matrix.conjTranspose_smul, (hh.1 Z).eq, Complex.star_def, Complex.conj_ofReal]
  · intro Z
    refine ⟨fun x y hxy => ?_, fun x y x' y' h1 h2 h3 => ?_⟩
    · simp only [Matrix.smul_apply, (hh.2.1 Z).1 x y hxy, smul_zero]
    · simp only [Matrix.smul_apply, (hh.2.1 Z).2 x y x' y' h1 h2 h3]
  · intro Z hZ
    refine hh.2.2.1 Z fun h0 => hZ ?_
    show (a : ℂ) • h Z = 0
    rw [h0, smul_zero]
  · intro x
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [← Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (hh.2.2.2 x) (abs_nonneg a)) ha

lemma HamOn_smul (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (a : ℂ)
    (Y : Finset (Site L)) : HamOn (fun Z => a • h Z) Y = a • HamOn h Y := by
  unfold HamOn
  rw [Finset.smul_sum]

lemma Ham_smul (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (a : ℂ) :
    Ham (fun Z => a • h Z) = a • Ham h := by
  unfold Ham
  rw [Finset.smul_sum]

lemma evol_smul {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (a t : ℝ) :
    evol ((a : ℂ) • G) t = evol G (a * t) := by
  unfold evol
  rw [smul_smul]
  congr 2
  push_cast
  ring

lemma herm_HamOn {g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hg : IsLocalHam R 1 g) (Y : Finset (Site L)) : (HamOn g Y).IsHermitian := by
  unfold HamOn Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun Z _ => hg.1 Z

lemma herm_Ham {g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (hg : IsLocalHam R 1 g) : (Ham g).IsHermitian := by
  unfold Ham Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun Z _ => hg.1 Z

variable {lo hi : ℝ} {g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}

lemma region (hsim : BlockSim D q K R M B τ lo hi) (hg : IsLocalHam R 1 g)
    (Y : (List ℕ × List ℕ) × Bool) (hY : BoxFits L lo hi Y.1) :
    ∃ W : Circuit (Wire L q K), Good (boxOf L Y.1 : Set (Site L)) W ∧
      (W.depth : ℝ) ≤ B * M ∧ (W.size : ℝ) ≤ B * M * ((boxOf L Y.1).card : ℝ) ∧
      ‖(W.matrix * iota0 (L := L) (q := q) (K := K) -
          iota0 (L := L) (q := q) (K := K) * evol (HamOn g (boxOf L Y.1)) (signOf Y.2 * τ) :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ Real.exp (-M) := by
  obtain ⟨_, _, hY⟩ := hY
  set s : Fin D → ℕ := fun j => Y.1.2.getD j 0 with hs
  have hc : ∀ j : Fin D, Y.1.1.getD j 0 + s j ≤ L j := fun j => (hY j).2.2
  have hbox : boxOf L Y.1 = Finset.univ.image (emb hc) := boxOf_eq Y.1 hc
  have hcard : (boxOf L Y.1).card = ∏ j, s j := by
    rw [hbox, Finset.card_image_of_injective _ (emb_inj hc), Finset.card_univ, Fintype.card_pi]
    simp
  have habs : |signOf Y.2| * 1 ≤ 1 := by
    cases Y.2 <;> simp [signOf]
  have hgb : IsLocalHam R 1 (fun Z => (signOf Y.2 : ℂ) • g Z) := smul_local hg habs
  obtain ⟨U, hU, hd, hsz, herr⟩ := hsim s (fun j => ⟨(hY j).1, (hY j).2.1⟩)
    (restr hc fun Z => (signOf Y.2 : ℂ) • g Z) (restr_local hc hgb)
  have hstd : Std U := fun l hl g' hg' => nn_standard (hU l hl g' hg')
  refine ⟨mapCirc (embW hc) (embW_inj hc) U, ?_, ?_, ?_, ?_⟩
  · refine good_mono (block_good hc U hU) ?_
    rintro x ⟨y, rfl⟩
    rw [hbox]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [mapCirc_depth]
    exact hd
  · rw [mapCirc_size, hcard]
    refine hsz.trans (le_of_eq ?_)
    ring
  · have hE : evol (HamOn g (boxOf L Y.1)) (signOf Y.2 * τ) =
        lift (embD hc) (evol (Ham (restr hc fun Z => (signOf Y.2 : ℂ) • g Z)) τ) := by
      rw [lift_evol (embD_inj hc), ← restr_Ham hc hgb, HamOn_smul, evol_smul, ← hbox]
    rw [hE, mapCirc_matrix _ _ _ hstd]
    exact (block_error hc _ _).trans herr

lemma layer_sim (hsim : BlockSim D q K R M B τ lo hi) (hg : IsLocalHam R 1 g) (hBM : 0 ≤ B * M)
    (layer : List ((List ℕ × List ℕ) × Bool)) (hfit : ∀ Y ∈ layer, BoxFits L lo hi Y.1)
    (hdis : layer.Pairwise fun Y Y' => Disjoint (boxOf L Y.1) (boxOf L Y'.1)) :
    ∃ W : Circuit (Wire L q K), Good {x | ∃ Y ∈ layer, x ∈ boxOf L Y.1} W ∧
      (W.depth : ℝ) ≤ B * M ∧
      (W.size : ℝ) ≤ B * M * (((layer.map fun Y => (boxOf L Y.1).card).sum : ℕ) : ℝ) ∧
      ‖(W.matrix * iota0 (L := L) (q := q) (K := K) -
          iota0 (L := L) (q := q) (K := K) * layerUnitary L g layer τ :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤
        (layer.length : ℝ) * Real.exp (-M) := by
  induction layer with
  | nil =>
    refine ⟨[], good_nil _, ?_, ?_, ?_⟩
    · simpa [Circuit.depth] using hBM
    · simp [Circuit.size]
    · simp [Circuit.matrix, layerUnitary]
  | cons Y l ih =>
    rw [List.pairwise_cons] at hdis
    obtain ⟨V, hV, hVd, hVs, hVe⟩ := region hsim hg Y (hfit Y List.mem_cons_self)
    obtain ⟨W, hW, hWd, hWs, hWe⟩ :=
      ih (fun Y' hY' => hfit Y' (List.mem_cons_of_mem _ hY')) hdis.2
    have hST : Disjoint (boxOf L Y.1 : Set (Site L)) {x | ∃ Y' ∈ l, x ∈ boxOf L Y'.1} := by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨Y', hY', hx'⟩ := hx'
      exact Finset.disjoint_left.1 (hdis.1 Y' hY') hx hx'
    obtain ⟨C, hC, hCd, hCs, hCm⟩ := merge hST V W hV hW
    have hWu := circ_unitary W (good_std hW)
    have hVu := circ_unitary V (good_std hV)
    refine ⟨C, good_mono hC ?_, ?_, ?_, ?_⟩
    · rintro x (hx | ⟨Y', hY', hx⟩)
      · exact ⟨Y, List.mem_cons_self, hx⟩
      · exact ⟨Y', List.mem_cons_of_mem _ hY', hx⟩
    · rw [hCd, Nat.cast_max]
      exact max_le hVd hWd
    · rw [hCs, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add, mul_add]
      exact add_le_add hVs hWs
    · have hlu : layerUnitary L g (Y :: l) τ =
          evol (HamOn g (boxOf L Y.1)) (signOf Y.2 * τ) * layerUnitary L g l τ := by
        simp [layerUnitary]
      have hlU : layerUnitary L g l τ ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
        refine Submonoid.list_prod_mem _ fun X hX => ?_
        obtain ⟨Y', _, rfl⟩ := List.mem_map.1 hX
        exact evol_unitary _ (herm_HamOn hg _) _
      rw [hlu, hCm]
      refine (two_step _ _ _ _ _ hVu hlU).trans ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm
        ((l.length : ℝ) * Real.exp (-M))]
      exact add_le_add hVe hWe

lemma layersProduct_cons (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (l : List ((List ℕ × List ℕ) × Bool)) (lay : List (List ((List ℕ × List ℕ) × Bool)))
    (t : ℝ) : layersProduct L h (l :: lay) t = layersProduct L h lay t * layerUnitary L h l t := by
  simp [layersProduct]

lemma layers_sim (hsim : BlockSim D q K R M B τ lo hi) (hg : IsLocalHam R 1 g) (hBM : 0 ≤ B * M)
    (lay : List (List ((List ℕ × List ℕ) × Bool)))
    (hfit : ∀ layer ∈ lay, ∀ Y ∈ layer, BoxFits L lo hi Y.1)
    (hdis : ∀ layer ∈ lay,
      layer.Pairwise fun Y Y' => Disjoint (boxOf L Y.1) (boxOf L Y'.1)) :
    ∃ W : Circuit (Wire L q K), Good Set.univ W ∧
      (W.depth : ℝ) ≤ (lay.length : ℝ) * (B * M) ∧
      (W.size : ℝ) ≤ B * M *
        (((lay.map fun layer => (layer.map fun Y => (boxOf L Y.1).card).sum).sum : ℕ) : ℝ) ∧
      ‖(W.matrix * iota0 (L := L) (q := q) (K := K) -
          iota0 (L := L) (q := q) (K := K) * layersProduct L g lay τ :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤
        (((lay.map List.length).sum : ℕ) : ℝ) * Real.exp (-M) := by
  induction lay with
  | nil =>
    refine ⟨[], good_nil _, ?_, ?_, ?_⟩
    · simp [Circuit.depth]
    · simp [Circuit.size]
    · simp [Circuit.matrix, layersProduct]
  | cons l lay ih =>
    obtain ⟨V, hV, hVd, hVs, hVe⟩ := layer_sim hsim hg hBM l (hfit l List.mem_cons_self)
      (hdis l List.mem_cons_self)
    obtain ⟨W, hW, hWd, hWs, hWe⟩ :=
      ih (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdis x (List.mem_cons_of_mem _ hx))
    have hV' : Good Set.univ V := good_mono hV (Set.subset_univ _)
    have hWu := circ_unitary W (good_std hW)
    refine ⟨V ++ W, good_append hV' hW, ?_, ?_, ?_⟩
    · rw [depth_append, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm ((lay.length : ℝ) * (B * M))]
      exact add_le_add hVd hWd
    · rw [size_append, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add, mul_add]
      exact add_le_add hVs hWs
    · have hlU : layerUnitary L g l τ ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
        refine Submonoid.list_prod_mem _ fun X hX => ?_
        obtain ⟨Y', _, rfl⟩ := List.mem_map.1 hX
        exact evol_unitary _ (herm_HamOn hg _) _
      rw [layersProduct_cons, circ_append]
      refine (two_step _ _ _ _ _ hWu hlU).trans ?_
      rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, add_comm
        ((l.length : ℝ) * Real.exp (-M))]
      exact add_le_add hWe hVe

lemma descProd_const {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (k : ℕ) :
    descProd (fun _ => X) 0 k = X ^ k := by
  unfold descProd
  rw [List.ofFn_const, List.reverse_replicate, List.prod_replicate]

/-- Repeating a circuit `T` times: the errors add (eqs. (102)–(103)). -/
lemma repeat_sim (S : Circuit (Wire L q K)) (hS : Good Set.univ S)
    (U : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (hU : U ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)) (η : ℝ)
    (hη : ‖(S.matrix * iota0 (L := L) (q := q) (K := K) - iota0 (L := L) (q := q) (K := K) * U :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ η) (T : ℕ) :
    ∃ W : Circuit (Wire L q K), Good Set.univ W ∧ W.depth = T * S.depth ∧
      W.size = T * S.size ∧
      ‖(W.matrix * iota0 (L := L) (q := q) (K := K) -
          iota0 (L := L) (q := q) (K := K) * U ^ T :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ (T : ℝ) * η := by
  have hW : ∀ T : ℕ, ∃ W : Circuit (Wire L q K), Good Set.univ W ∧ W.depth = T * S.depth ∧
      W.size = T * S.size ∧ W.matrix = S.matrix ^ T := by
    intro T
    induction T with
    | zero =>
      exact ⟨[], good_nil _, by simp [Circuit.depth], by simp [Circuit.size],
        by simp [Circuit.matrix]⟩
    | succ T ih =>
      obtain ⟨W, h1, h2, h3, h4⟩ := ih
      refine ⟨S ++ W, good_append hS h1, ?_, ?_, ?_⟩
      · rw [depth_append, h2]; ring
      · rw [size_append, h3]; ring
      · rw [circ_append, h4, pow_succ]
  obtain ⟨W, h1, h2, h3, h4⟩ := hW T
  refine ⟨W, h1, h2, h3, ?_⟩
  have key := (eq_102_103 (fun _ => S.matrix) (fun _ => U)
    (iota0 (L := L) (q := q) (K := K)) T).2
    (fun _ _ => ⟨circ_unitary S (good_std hS), hU⟩) (fun _ => η) (fun _ _ => hη)
  rw [descProd_const, descProd_const] at key
  rw [h4]
  refine key.1.trans (key.2.trans (le_of_eq ?_))
  simp

end Assembly

end OptLocalHamSim.Dev.T16

namespace OptLocalHamSim

open OptLocalHamSim.Dev.T16 ConstDepthUnitary

theorem chk_theorem_16 (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (R : ℝ) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ K : ℕ,
      ∀ (L : Fin D → ℕ) (J : ℝ)
        (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
        0 < J → IsLocalHam R J h →
        ∀ T ε : ℝ, 0 < ε → ε < 1 →
          (∀ j, c₁ * logScale (numQubits L q) (timeCount J T) ε ≤ (L j : ℝ)) →
          ∃ U : ConstDepthUnitary.Circuit (Wire L q K), IsNN U ∧
            (U.depth : ℝ) ≤
              C * (timeCount J T : ℝ) * logScale (numQubits L q) (timeCount J T) ε ∧
            (U.size : ℝ) ≤ C * (numQubits L q : ℝ) * (timeCount J T : ℝ) *
              logScale (numQubits L q) (timeCount J T) ε ∧
            ((K * ∏ j, L j : ℕ) : ℝ) ≤ C * (numQubits L q : ℝ) ∧
            ‖(U.matrix * iota0 (L := L) (q := q) (K := K) - iota0 (L := L) (q := q) (K := K) * evol (Ham h) T :
              Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨Cl, μ, ℓ0, LH, hCl, hμ, layersOf, _, h4⟩ := lemma_4 D q hD hq R
  have hcm : 0 < 1 / μ := by positivity
  have hcmp : 1 / μ ≤ 2 * max Cl 1 / μ := by
    refine div_le_div_of_nonneg_right ?_ hμ.le
    have := le_max_right Cl 1
    linarith
  obtain ⟨M0, B, hB, K, h5⟩ := theorem_5 D q hD hq R (1 / μ) (2 * max Cl 1 / μ) hcm hcmp
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c0 : ℝ := 1 + 2 * Cl / Real.log 2 + |M0| / Real.log 2 + μ * ((ℓ0 : ℝ) + 1) / Real.log 2
    with hc0
  have t1 : 0 ≤ 2 * Cl / Real.log 2 := by positivity
  have t2 : 0 ≤ |M0| / Real.log 2 := by positivity
  have t3 : 0 ≤ μ * ((ℓ0 : ℝ) + 1) / Real.log 2 := by positivity
  have hc0pos : 0 < c0 := by rw [hc0]; linarith
  set C : ℝ := (LH : ℝ) * B * c0 + B * Cl * c0 + K + 1 with hC
  have u1 : 0 ≤ (LH : ℝ) * B * c0 := by positivity
  have u2 : 0 ≤ B * Cl * c0 := by positivity
  have u3 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hCpos : 0 < C := by rw [hC]; linarith
  refine ⟨Cl * (2 * c0 / μ), C, by positivity, hCpos, K, ?_⟩
  intro L J h hJ hh T ε hε hε1 hside
  set 𝒯 := timeCount J T with h𝒯
  set n := numQubits L q with hn
  set Lg := logScale n 𝒯 ε with hLg
  set A : ℝ := 2 + (n : ℝ) * 𝒯 / ε with hA
  have h𝒯1 : 1 ≤ 𝒯 := le_max_left _ _
  have hfrac : 0 ≤ (n : ℝ) * 𝒯 / ε := by positivity
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hLgA : Lg = Real.log A := rfl
  have hLg2 : Real.log 2 ≤ Lg := by
    rw [hLgA]; exact Real.log_le_log two_pos hA2
  have hLg0 : 0 < Lg := lt_of_lt_of_le hl2 hLg2
  have hKanc : ((K * ∏ j, L j : ℕ) : ℝ) ≤ C * (n : ℝ) := by
    have h1 : ∏ j, L j ≤ n := by
      rw [hn]
      exact Nat.le_mul_of_pos_left _ hq
    have h2 : (K : ℝ) ≤ C := by rw [hC]; linarith
    rw [Nat.cast_mul]
    exact mul_le_mul h2 (by exact_mod_cast h1) (Nat.cast_nonneg _) hCpos.le
  by_cases hT : T = 0
  · refine ⟨[], fun l hl => by simp at hl, ?_, ?_, hKanc, ?_⟩
    · have : 0 ≤ C * (𝒯 : ℝ) * Lg := by positivity
      simpa [Circuit.depth] using this
    · have : 0 ≤ C * (n : ℝ) * (𝒯 : ℝ) * Lg := by positivity
      simpa [Circuit.size] using this
    · have e0 : evol (Ham h) T = 1 := by
        rw [hT]
        unfold evol
        simp [NormedSpace.exp_zero]
      rw [e0, Matrix.mul_one]
      simp only [Circuit.matrix, Matrix.one_mul, sub_self, norm_zero]
      exact hε.le
  -- the scale `M` and the buffer length
  set M : ℝ := c0 * Lg with hM
  have hMc : c0 * Real.log 2 ≤ M := mul_le_mul_of_nonneg_left hLg2 hc0pos.le
  have hc0l : c0 * Real.log 2 =
      Real.log 2 + 2 * Cl + |M0| + μ * ((ℓ0 : ℝ) + 1) := by
    rw [hc0]
    field_simp
  have v1 : 0 ≤ μ * ((ℓ0 : ℝ) + 1) := by positivity
  have hM0 : M0 ≤ M := by
    have := le_abs_self M0
    linarith
  have hMμℓ : μ * ((ℓ0 : ℝ) + 1) ≤ M := by
    have := abs_nonneg M0
    linarith
  have hMμ : μ ≤ M := by
    refine le_trans ?_ hMμℓ
    have : (0 : ℝ) ≤ μ * ℓ0 := by positivity
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le hμ hMμ
  set ℓ : ℕ := ⌈M / μ⌉₊ with hℓ
  have hℓlo : M / μ ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hMμ1 : 1 ≤ M / μ := (one_le_div hμ).2 hMμ
  have hℓhi : (ℓ : ℝ) ≤ 2 * (M / μ) := by
    have := Nat.ceil_lt_add_one (a := M / μ) (by positivity)
    rw [← hℓ] at this
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := le_trans hMμ1 hℓlo
    exact_mod_cast this
  have hℓ0 : ℓ0 ≤ ℓ := by
    have h1 : (ℓ0 : ℝ) + 1 ≤ M / μ := by
      rw [le_div_iff₀ hμ, mul_comm]
      exact hMμℓ
    have : (ℓ0 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hμℓ : M ≤ μ * ℓ := by
    rw [div_le_iff₀ hμ, mul_comm] at hℓlo
    exact hℓlo
  have hfitL : ∀ j, Cl * (ℓ : ℝ) ≤ (L j : ℝ) := by
    intro j
    refine le_trans ?_ (hside j)
    have : (ℓ : ℝ) ≤ 2 * c0 / μ * Lg := by
      refine hℓhi.trans (le_of_eq ?_)
      rw [hM]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hCl.le
  obtain ⟨hlen, hfits, hdis, hvol, herr4⟩ := h4 L ℓ hℓ0 hfitL
  set lay := layersOf (List.ofFn L, ℓ) with hlay
  -- the normalized Hamiltonian and time
  set τ : ℝ := J * |T| / 𝒯 with hτ
  set a : ℝ := (if 0 ≤ T then 1 else -1) / J with ha
  have h𝒯R : (0 : ℝ) < 𝒯 := by exact_mod_cast h𝒯1
  have hτ0 : 0 < τ := by
    have : 0 < |T| := abs_pos.2 hT
    positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one h𝒯R]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_max_right 1 ⌈J * |T|⌉₊
  have haJ : |a| * J ≤ 1 := by
    have : |a| = 1 / J := by
      rw [ha, abs_div, abs_of_pos hJ]
      split_ifs <;> simp
    rw [this, one_div, inv_mul_cancel₀ hJ.ne']
  set g : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
    fun Z => (a : ℂ) • h Z with hg
  have hgl : IsLocalHam R 1 g := smul_local hh haJ
  have haτ : a * τ = T / 𝒯 := by
    rw [ha, hτ]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
      field_simp
    · rw [abs_of_neg (not_le.1 h0)]
      field_simp
  have hpow : evol (Ham g) τ ^ 𝒯 = evol (Ham h) T := by
    rw [hg, Ham_smul, evol_smul, haτ]
    unfold evol
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    have : (𝒯 : ℂ) ≠ 0 := by exact_mod_cast h𝒯R.ne'
    push_cast
    field_simp
  -- the block simulator
  have hsim : BlockSim D q K R M B τ (ℓ : ℝ) (Cl * ℓ) := by
    intro s hs hb hhb
    have hsides : ∀ j, 1 / μ * M ≤ (s j : ℝ) ∧ (s j : ℝ) ≤ 2 * max Cl 1 / μ * M := by
      intro j
      constructor
      · rw [one_div_mul_eq_div]
        exact hℓlo.trans (hs j).1
      · refine (hs j).2.trans ?_
        have : Cl * (ℓ : ℝ) ≤ max Cl 1 * (2 * (M / μ)) :=
          mul_le_mul (le_max_left _ _) hℓhi (Nat.cast_nonneg _)
            (le_trans zero_le_one (le_max_right _ _))
        refine this.trans (le_of_eq ?_)
        ring
    obtain ⟨U, hU, hd, hsz, _, herr⟩ := h5 M hM0 s hsides hb hhb τ hτ0 hτ1
    exact ⟨U, hU, hd, hsz, herr⟩
  have hBM : 0 ≤ B * M := by positivity
  obtain ⟨S, hS, hSd, hSs, hSe⟩ := layers_sim hsim hgl hBM lay hfits hdis
  set N : ℕ := (lay.map fun layer => (layer.map fun Y => (boxOf L Y.1).card).sum).sum with hN
  have hcount : (lay.map List.length).sum ≤ N := by
    rw [hN]
    refine List.sum_le_sum fun layer hl => ?_
    have : ∀ x ∈ layer.map (fun Y => (boxOf L Y.1).card), 1 ≤ x := by
      intro x hx
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, hbf⟩ := hfits layer hl Y hY
      have hc : ∀ j : Fin D, Y.1.1.getD j 0 + Y.1.2.getD j 0 ≤ L j := fun j => (hbf j).2.2
      rw [boxOf_eq Y.1 hc]
      refine Finset.card_pos.2 (Finset.Nonempty.image ?_ _)
      have hpos : ∀ j : Fin D, 0 < Y.1.2.getD j 0 := by
        intro j
        have : (ℓ : ℝ) ≤ (Y.1.2.getD j 0 : ℝ) := (hbf j).1
        have : ℓ ≤ Y.1.2.getD j 0 := by exact_mod_cast this
        omega
      exact ⟨fun j => ⟨0, hpos j⟩, Finset.mem_univ _⟩
    have := List.length_le_sum_of_one_le _ this
    simpa using this
  -- one time step
  set U1 := evol (Ham g) τ with hU1
  have hU1u : U1 ∈ unitary (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :=
    Dev.T16.evol_unitary _ (herm_Ham hgl) _
  have hexp : Real.exp (-(μ * ℓ)) ≤ Real.exp (-M) := Real.exp_le_exp.2 (by linarith)
  have hstep : ‖(S.matrix * iota0 (L := L) (q := q) (K := K) -
      iota0 (L := L) (q := q) (K := K) * U1 :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ 2 * Cl * n * Real.exp (-M) := by
    have h1 : ‖(S.matrix * iota0 (L := L) (q := q) (K := K) -
        iota0 (L := L) (q := q) (K := K) * layersProduct L g lay τ :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ Cl * n * Real.exp (-M) := by
      refine hSe.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      exact le_trans (by exact_mod_cast hcount) hvol
    have h2 : ‖(iota0 (L := L) (q := q) (K := K) * layersProduct L g lay τ -
        iota0 (L := L) (q := q) (K := K) * U1 :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)‖ ≤ Cl * n * Real.exp (-M) := by
      rw [← Matrix.mul_sub]
      refine (norm_mul_le_of_le_one_left _ _ iota_norm).trans ?_
      rw [norm_sub_rev]
      refine (herr4 g hgl τ (by rw [abs_of_pos hτ0]; exact hτ1)).trans ?_
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (iota0 (L := L) (q := q) (K := K) * layersProduct L g lay τ :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) _).trans ?_
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  obtain ⟨W, hW, hWd, hWs, hWe⟩ := repeat_sim S hS U1 hU1u _ hstep 𝒯
  refine ⟨W, hW.1, ?_, ?_, hKanc, ?_⟩
  · rw [hWd, Nat.cast_mul]
    have h1 : (S.depth : ℝ) ≤ C * Lg := by
      refine hSd.trans ?_
      have h2 : (lay.length : ℝ) * (B * M) ≤ (LH : ℝ) * (B * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hBM
      refine h2.trans ?_
      have h3 : (LH : ℝ) * (B * M) = ((LH : ℝ) * B * c0) * Lg := by rw [hM]; ring
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ hLg0.le
      rw [hC]; linarith
    refine (mul_le_mul_of_nonneg_left h1 h𝒯R.le).trans (le_of_eq ?_)
    ring
  · rw [hWs, Nat.cast_mul]
    have h1 : (S.size : ℝ) ≤ C * n * Lg := by
      refine hSs.trans ?_
      refine (mul_le_mul_of_nonneg_left hvol hBM).trans ?_
      have h3 : B * M * (Cl * (n : ℝ)) = (B * Cl * c0) * ((n : ℝ) * Lg) := by rw [hM]; ring
      rw [h3, mul_assoc C]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hC]; linarith
    refine (mul_le_mul_of_nonneg_left h1 h𝒯R.le).trans (le_of_eq ?_)
    ring
  · rw [← hpow]
    refine hWe.trans ?_
    have hexpM : Real.exp (-M) ≤ A⁻¹ * (1 / (2 * Cl)) := by
      have e1 : -M = -Lg + -((c0 - 1) * Lg) := by rw [hM]; ring
      rw [e1, Real.exp_add]
      have e2 : Real.exp (-Lg) = A⁻¹ := by
        rw [Real.exp_neg, hLgA, Real.exp_log hA0]
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hA0.le)
      have h1 : 2 * Cl ≤ (c0 - 1) * Lg := by
        have h2 : 2 * Cl ≤ (c0 - 1) * Real.log 2 := by
          have : (c0 - 1) * Real.log 2 = 2 * Cl + |M0| + μ * ((ℓ0 : ℝ) + 1) := by
            rw [sub_mul, hc0l]; ring
          have := abs_nonneg M0
          linarith
        refine h2.trans (mul_le_mul_of_nonneg_left hLg2 ?_)
        rw [hc0]; linarith
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) (h1.trans ?_)
      have := Real.add_one_le_exp ((c0 - 1) * Lg)
      linarith
    have hfin : (n : ℝ) * 𝒯 * A⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hA0]
      have : ε * A = 2 * ε + (n : ℝ) * 𝒯 := by
        rw [hA]
        field_simp
      rw [this]
      linarith
    calc (𝒯 : ℝ) * (2 * Cl * n * Real.exp (-M))
        ≤ (𝒯 : ℝ) * (2 * Cl * n * (A⁻¹ * (1 / (2 * Cl)))) := by
          refine mul_le_mul_of_nonneg_left ?_ h𝒯R.le
          exact mul_le_mul_of_nonneg_left hexpM (by positivity)
      _ = (n : ℝ) * 𝒯 * A⁻¹ := by field_simp
      _ ≤ ε := hfin

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_theorem_16 := @OptLocalHamSim.chk_theorem_16
