-- Prove2me | solution 1 for AutLimits.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:08:58.910619+00:00
-- url     : https://prove2.me/submissions/574b5bda-7f32-4b70-ab9a-a540e6666b55

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Theorems.hex_65.hex_ee.Thm_AutLimits_lemma_9
import Theorems.hex_5d.hex_40.Thm_AutLimits_proposition_6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise

namespace AT5

open AutLimits

/-! ### The standard symplectic form -/

section Symp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma omega_apply (a b : ι ⊕ ι) : omegaMat ι a b = if a = Sum.swap b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_eq (v w : BVec ι) : symp v w = ∑ a, v a * w (Sum.swap a) := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, mul_one]
  · intro b _ hb
    rw [omega_apply, if_neg (fun h => hb (by rw [h, Sum.swap_swap])), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_comm (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq, ← (Equiv.sumComm ι ι).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

lemma symp_add_left (u v w : BVec ι) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; rw [LinearMap.map_add₂]

lemma symp_add_right (u v w : BVec ι) : symp u (v + w) = symp u v + symp u w := by
  unfold symp; rw [map_add]

lemma symp_sub_left (u v w : BVec ι) : symp (u - v) w = symp u w - symp v w := by
  unfold symp; rw [LinearMap.map_sub₂]

lemma symp_smul_left (c : ZMod 2) (u w : BVec ι) : symp (c • u) w = c * symp u w := by
  unfold symp; rw [LinearMap.map_smul₂, smul_eq_mul]

lemma symp_smul_right (c : ZMod 2) (u w : BVec ι) : symp u (c • w) = c * symp u w := by
  unfold symp; rw [map_smul, smul_eq_mul]

lemma symp_sum_left {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp (∑ a ∈ s, f a) w = ∑ a ∈ s, symp (f a) w := by
  unfold symp; rw [LinearMap.map_sum₂]

lemma symp_sum_right {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp w (∑ a ∈ s, f a) = ∑ a ∈ s, symp w (f a) := by
  unfold symp; rw [map_sum]

lemma mem_sympPerp (U : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma symp_single (v : BVec ι) (a : ι ⊕ ι) : symp v (Pi.single (Sum.swap a) 1) = v a := by
  rw [symp_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hb
    have := congrArg Sum.swap h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_nondeg : (sympForm ι).Nondegenerate := by
  constructor
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    unfold symp at h2
    rw [h2] at this
    simpa using this
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    rw [symp_comm] at h2
    unfold symp at h2
    rw [h2] at this
    simpa using this

lemma symp_refl : (sympForm ι).IsRefl := by
  intro x y h
  have : symp x y = 0 := h
  rw [symp_comm] at this
  exact this

lemma omega_mul_left (A : BMat ι) (a b : ι ⊕ ι) : (omegaMat ι * A) a b = A (Sum.swap a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, one_mul]
  · intro x _ hx
    rw [omega_apply, if_neg (fun h => hx (by rw [h, Sum.swap_swap])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_right (A : BMat ι) (a b : ι ⊕ ι) : (A * omegaMat ι) a b = A a (Sum.swap b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap b)]
  · rw [omega_apply, if_pos rfl, mul_one]
  · intro x _ hx
    rw [omega_apply, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_self : omegaMat ι * omegaMat ι = 1 := by
  ext a b
  rw [omega_mul_left, omega_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; have := congrArg Sum.swap h; simpa using this
  · intro h; rw [h]

end Symp

/-! ### Symplectic matrices -/

section SpFacts

variable {k : ℕ}

lemma J_eq : Matrix.J (Fin k) (ZMod 2) = omegaMat (Fin k) := by
  unfold Matrix.J omegaMat
  have : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [this]

lemma sp_transpose (h : Sp (Fin k)) :
    (toBMat h)ᵀ * omegaMat (Fin k) * toBMat h = omegaMat (Fin k) := by
  have := SymplecticGroup.mem_iff'.mp h.2
  rwa [J_eq] at this

lemma sp_inv_mul (h : Sp (Fin k)) : toBMat h⁻¹ * toBMat h = 1 := by
  have h1 : ((h⁻¹ * h : Sp (Fin k)) : BMat (Fin k)) = toBMat h⁻¹ * toBMat h := rfl
  rw [← h1, inv_mul_cancel]; rfl

lemma sp_mul_inv (h : Sp (Fin k)) : toBMat h * toBMat h⁻¹ = 1 := by
  have h1 : ((h * h⁻¹ : Sp (Fin k)) : BMat (Fin k)) = toBMat h * toBMat h⁻¹ := rfl
  rw [← h1, mul_inv_cancel]; rfl

lemma hi_formula (h : Sp (Fin k)) (a e : Fin k ⊕ Fin k) :
    toBMat h⁻¹ a e = toBMat h (Sum.swap e) (Sum.swap a) := by
  have h1 : omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) = toBMat h⁻¹ := by
    calc omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k)
        = omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ := by
          rw [show omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ =
              omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) * (toBMat h * toBMat h⁻¹) by
              simp only [Matrix.mul_assoc], sp_mul_inv, Matrix.mul_one]
      _ = toBMat h⁻¹ := by rw [sp_transpose, omega_mul_self, Matrix.one_mul]
  rw [← h1, omega_mul_right, omega_mul_left, Matrix.transpose_apply]

end SpFacts

/-! ### Rotating a logical basis by a symplectic matrix -/

section Rot

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- The logical basis rotated by `h`: `vec' b = Σ_a h_{a b} vec a`. -/
def rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k)) : LogicalBasis C where
  vec := fun b => ∑ a, toBMat h a b • L.vec a
  mem_perp := fun b => Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  symp_vec := by
    intro b d
    rw [symp_sum_left]
    simp_rw [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
    conv_rhs => rw [← sp_transpose h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

lemma logicalMat_rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k))
    (M : BMat Q) : logicalMat (rot L h) M = toBMat h⁻¹ * logicalMat L M * toBMat h := by
  ext a b
  simp only [logicalMat, rot, Matrix.of_apply, Matrix.mul_apply]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, symp_sum_left, symp_smul_left, symp_sum_right, symp_smul_right,
    hi_formula]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← (Equiv.sumComm (Fin k) (Fin k)).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

end Rot

/-! ### Codes and logical bases -/

section Code

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pair_indep {I : Type} [Fintype I] [DecidableEq I] (U : Submodule (ZMod 2) (BVec Q))
    (v w : I → BVec Q) (hvw : ∀ i j, symp (v i) (w j) = if i = j then 1 else 0)
    (hUw : ∀ u ∈ U, ∀ j, symp u (w j) = 0) :
    LinearIndependent (ZMod 2) v ∧ U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥ := by
  have key : ∀ u ∈ U, ∀ g : I → ZMod 2, u = ∑ i, g i • v i → ∀ j, g j = 0 := by
    intro u hu g hg j
    have h1 := hUw u hu j
    rw [hg, symp_sum_left] at h1
    simp_rw [symp_smul_left, hvw] at h1
    simpa using h1
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    exact key 0 U.zero_mem g hg.symm j
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx.2
    rw [Submodule.mem_bot, ← hg]
    have := key x hx.1 g hg.symm
    simp [this]

lemma finrank_sup_span {I : Type} [Fintype I] (U : Submodule (ZMod 2) (BVec Q)) (v : I → BVec Q)
    (hli : LinearIndependent (ZMod 2) v)
    (hdis : U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥) :
    Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) (Set.range v)) =
      Module.finrank (ZMod 2) U + Fintype.card I := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) (Set.range v))
  rw [hdis, finrank_bot, add_zero, finrank_span_eq_card hli] at this
  exact this

lemma perp_eq {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) :
    C.space ⊔ Submodule.span (ZMod 2) (Set.range L.vec) = sympPerp C.space := by
  obtain ⟨hli, hdis⟩ := pair_indep C.space L.vec (fun j => L.vec (Sum.swap j))
    (by
      intro i j
      rw [L.symp_vec, omega_apply, Sum.swap_swap])
    (fun u hu j => (mem_sympPerp _ _).mp (L.mem_perp _) u hu)
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · intro c hc
      rw [mem_sympPerp]
      intro u hu
      exact C.isotropic u hu c hc
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact L.mem_perp a
  · rw [finrank_sup_span _ _ hli hdis]
    unfold sympPerp
    rw [LinearMap.BilinForm.finrank_orthogonal symp_nondeg, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    have := C.finrank_add
    omega

lemma mem_C_of {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (y : BVec Q)
    (hy : y ∈ sympPerp C.space) (hyL : ∀ a, symp y (L.vec a) = 0) : y ∈ C.space := by
  have hCC : sympPerp (sympPerp C.space) = C.space :=
    LinearMap.BilinForm.orthogonal_orthogonal symp_nondeg symp_refl C.space
  rw [← hCC, mem_sympPerp]
  intro v hv
  rw [← perp_eq C L, Submodule.mem_sup] at hv
  obtain ⟨c, hc, s, hs, rfl⟩ := hv
  rw [symp_add_left, (mem_sympPerp _ _).mp hy c hc, zero_add]
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs
  rw [symp_sum_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [symp_smul_left, symp_comm, hyL, mul_zero]

/-! ### Automorphism gates are symplectic -/

lemma permMat_mulVec (π : Equiv.Perm Q) (u : BVec Q) :
    permMat π *ᵥ u = fun p => u (Sum.map π.symm π.symm p) := by
  ext p
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map π.symm π.symm p)]
  · rw [if_pos (by rcases p with i | i <;> simp), one_mul]
  · intro q _ hq
    rw [if_neg, zero_mul]
    intro h; apply hq; rw [h]; rcases q with i | i <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_symp (π : Equiv.Perm Q) (u w : BVec Q) :
    symp (permMat π *ᵥ u) (permMat π *ᵥ w) = symp u w := by
  rw [permMat_mulVec, permMat_mulVec, symp_eq, symp_eq]
  rw [← (Equiv.sumCongr π π).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rcases a with i | i <;> simp

lemma localMat_mulVec (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (p : Q ⊕ Q) :
    (localMat V *ᵥ u) p = V (qubitOf p) (bitType p) 0 * u (Sum.inl (qubitOf p)) +
      V (qubitOf p) (bitType p) 1 * u (Sum.inr (qubitOf p)) := by
  simp only [localMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single (qubitOf p), Finset.sum_eq_single (qubitOf p)]
  · simp [qubitOf, bitType]
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qubit_identity : ∀ a b c d x z x' z' : ZMod 2, a * d - c * b = 1 →
    (a * x + c * z) * (b * x' + d * z') + (b * x + d * z) * (a * x' + c * z') =
      x * z' + z * x' := by decide

lemma localMat_symp (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ w) = symp u w := by
  rw [symp_eq, symp_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [localMat_mulVec, Sum.swap_inl, Sum.swap_inr, qubitOf, bitType, Sum.elim_inl,
    Sum.elim_inr, id]
  have hdet : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
    have hu : IsUnit (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (V i))
    have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
    exact this _ hu
  rw [Matrix.det_fin_two] at hdet
  exact qubit_identity _ _ _ _ _ _ _ _ hdet

lemma autMat_symp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (autMat π V *ᵥ u) (autMat π V *ᵥ w) = symp u w := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMat_symp, localMat_symp]

lemma perp_closed {k : ℕ} (C : StabilizerCode Q k) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (v : BVec Q) (hv : v ∈ sympPerp C.space) : M *ᵥ v ∈ sympPerp C.space := by
  rw [mem_sympPerp] at hv ⊢
  intro c hc
  have hc' : c ∈ C.space.map (Matrix.toLin' M) := by rw [hP]; exact hc
  obtain ⟨c', hc'', rfl⟩ := Submodule.mem_map.mp hc'
  rw [Matrix.toLin'_apply, hsym]
  exact hv c' hc''

lemma action_mod {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (b : Fin k ⊕ Fin k) :
    M *ᵥ L.vec b - ∑ p, logicalMat L M p b • L.vec p ∈ C.space := by
  apply mem_C_of C L
  · apply Submodule.sub_mem
    · exact perp_closed C M hsym hP _ (L.mem_perp b)
    · exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (L.mem_perp p))
  · intro r
    rw [symp_sub_left, symp_sum_left]
    simp_rw [symp_smul_left, L.symp_vec, omega_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [logicalMat, Sum.swap_swap]

end Code


/-! ### Logical matrices are symplectic; change of logical basis -/

section Logic

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma gram_of_mod (C : StabilizerCode Q k) (L : LogicalBasis C) (v : Fin k ⊕ Fin k → BVec Q)
    (K : BMat (Fin k)) (hv : ∀ b, v b ∈ sympPerp C.space)
    (hmod : ∀ b, v b - ∑ a, K a b • L.vec a ∈ C.space)
    (hg : ∀ b d, symp (v b) (v d) = omegaMat (Fin k) b d) :
    Kᵀ * omegaMat (Fin k) * K = omegaMat (Fin k) := by
  ext b d
  have h1 := hg b d
  have hS : ∀ b, ∑ a, K a b • L.vec a ∈ sympPerp C.space :=
    fun b => Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  have eb : v b = (v b - ∑ a, K a b • L.vec a) + ∑ a, K a b • L.vec a := by abel
  have ed : v d = (v d - ∑ a, K a d • L.vec a) + ∑ a, K a d • L.vec a := by abel
  rw [eb, ed, symp_add_left, symp_add_right, symp_add_right] at h1
  have z1 := C.isotropic _ (hmod b) _ (hmod d)
  have z2 := (mem_sympPerp _ _).mp (hS d) _ (hmod b)
  have z3 : symp (∑ a, K a b • L.vec a) (v d - ∑ a, K a d • L.vec a) = 0 := by
    rw [symp_comm]; exact (mem_sympPerp _ _).mp (hS b) _ (hmod d)
  simp only [z1, z2, z3, zero_add] at h1
  rw [← h1, symp_sum_left]
  simp_rw [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

lemma logicalMat_sp (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M) :
    logicalMat L M ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq]
  exact gram_of_mod C L (fun b => M *ᵥ L.vec b) _ (fun b => perp_closed C M hsym hP _ (L.mem_perp b))
    (fun b => action_mod C L M hsym hP b) (fun b d => by rw [hsym, L.symp_vec])

/-- The coordinate matrix of a logical basis `L'` in the logical basis `L`. -/
def coordMat {C : StabilizerCode Q k} (L L' : LogicalBasis C) : BMat (Fin k) :=
  Matrix.of fun a b => symp (L'.vec b) (L.vec (Sum.swap a))

lemma coord_mod (C : StabilizerCode Q k) (L L' : LogicalBasis C) (b : Fin k ⊕ Fin k) :
    L'.vec b - ∑ a, coordMat L L' a b • L.vec a ∈ C.space := by
  apply mem_C_of C L
  · exact Submodule.sub_mem _ (L'.mem_perp b)
      (Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a)))
  · intro r
    rw [symp_sub_left, symp_sum_left]
    simp_rw [symp_smul_left, L.symp_vec, omega_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [coordMat, Sum.swap_swap]

lemma coord_sp (C : StabilizerCode Q k) (L L' : LogicalBasis C) :
    coordMat L L' ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq]
  exact gram_of_mod C L L'.vec _ L'.mem_perp (coord_mod C L L') L'.symp_vec

lemma logicalMat_change (C : StabilizerCode Q k) (L L' : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M) :
    logicalMat L' M = toBMat (⟨coordMat L L', coord_sp C L L'⟩ : Sp (Fin k))⁻¹ * logicalMat L M *
      coordMat L L' := by
  rw [← logicalMat_rot L ⟨coordMat L L', coord_sp C L L'⟩ M]
  ext a b
  simp only [logicalMat, Matrix.of_apply]
  set h : Sp (Fin k) := ⟨coordMat L L', coord_sp C L L'⟩
  have hrot : ∀ c, (rot L h).vec c = ∑ a, coordMat L L' a c • L.vec a := fun c => rfl
  have hy : ∀ c, L'.vec c = (rot L h).vec c + (L'.vec c - (rot L h).vec c) := fun c => by abel
  have hyC : ∀ c, L'.vec c - (rot L h).vec c ∈ C.space := fun c => by
    rw [hrot]; exact coord_mod C L L' c
  have hMC : ∀ y ∈ C.space, M *ᵥ y ∈ C.space := by
    intro y hyy
    have : M *ᵥ y ∈ C.space.map (Matrix.toLin' M) := ⟨y, hyy, rfl⟩
    rwa [hP] at this
  rw [hy b, hy (Sum.swap a), Matrix.mulVec_add, symp_add_left, symp_add_right, symp_add_right]
  have z1 : symp (M *ᵥ (rot L h).vec b) (L'.vec (Sum.swap a) - (rot L h).vec (Sum.swap a)) = 0 := by
    rw [symp_comm]
    exact (mem_sympPerp _ _).mp (perp_closed C M hsym hP _ ((rot L h).mem_perp b)) _ (hyC _)
  have z2 : symp (M *ᵥ (L'.vec b - (rot L h).vec b)) ((rot L h).vec (Sum.swap a)) = 0 :=
    (mem_sympPerp _ _).mp ((rot L h).mem_perp _) _ (hMC _ (hyC b))
  have z3 : symp (M *ᵥ (L'.vec b - (rot L h).vec b))
      (L'.vec (Sum.swap a) - (rot L h).vec (Sum.swap a)) = 0 :=
    C.isotropic _ (hMC _ (hyC b)) _ (hyC _)
  rw [z1, z2, z3, add_zero, add_zero, add_zero]

end Logic

/-! ### Uniform transversal gates on SSD CSS codes -/

section SSD

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  simp only [permMat, Matrix.of_apply, Matrix.one_apply, Equiv.Perm.coe_one, Sum.map_id_id, id]

lemma localMat_inl (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (i : Q) :
    (localMat (fun _ => V) *ᵥ v) (Sum.inl i) = V 0 0 * v (Sum.inl i) + V 0 1 * v (Sum.inr i) := by
  rw [localMat_mulVec]; rfl

lemma localMat_inr (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (i : Q) :
    (localMat (fun _ => V) *ᵥ v) (Sum.inr i) = V 1 0 * v (Sum.inl i) + V 1 1 * v (Sum.inr i) := by
  rw [localMat_mulVec]; rfl

lemma ssd_map (C : CSSCode Q k) (hS : IsSSD C) (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q)
    (hv : v ∈ C.space) : localMat (fun _ => V) *ᵥ v ∈ C.space := by
  rw [C.space_eq] at hv ⊢
  have hx : xPart (localMat (fun _ => V) *ᵥ v) = V 0 0 • xPart v + V 0 1 • zPart v := by
    ext i; simp only [xPart, zPart, localMat_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hz : zPart (localMat (fun _ => V) *ᵥ v) = V 1 0 • xPart v + V 1 1 • zPart v := by
    ext i; simp only [xPart, zPart, localMat_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold IsSSD at hS
  rw [hx, hz]
  obtain ⟨h1, h2⟩ := hv
  rw [hS] at h1 ⊢
  exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2),
    Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)⟩

lemma autMat_uniform (V : GL (Fin 2) (ZMod 2)) :
    autMat (1 : Equiv.Perm Q) (fun _ => V) = localMat (fun _ => (V : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  unfold autMat; rw [permMat_one, Matrix.one_mul]

lemma ssd_preserves (C : CSSCode Q k) (hS : IsSSD C) (V : GL (Fin 2) (ZMod 2)) :
    Preserves C.toStabilizerCode (autMat 1 (fun _ => V)) := by
  unfold Preserves
  rw [autMat_uniform]
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact ssd_map C hS _ v hv
  · intro v hv
    refine ⟨localMat (fun _ => ((V⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ v,
      ssd_map C hS _ v hv, ?_⟩
    have hVW : (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
        ((V⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by simp
    have e00 := congrFun (congrFun hVW 0) 0
    have e01 := congrFun (congrFun hVW 0) 1
    have e10 := congrFun (congrFun hVW 1) 0
    have e11 := congrFun (congrFun hVW 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e00 e01 e10 e11
    simp only [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide,
      show (0 : Fin 2) ≠ 1 by decide, if_true, if_false] at e00 e01 e10 e11
    ext p
    rw [Matrix.toLin'_apply]
    rcases p with i | i
    · rw [localMat_inl, localMat_inl, localMat_inr]
      linear_combination e00 * v (Sum.inl i) + e01 * v (Sum.inr i)
    · rw [localMat_inr, localMat_inl, localMat_inr]
      linear_combination e10 * v (Sum.inl i) + e11 * v (Sum.inr i)

/-- The block matrix of Theorem 5. -/
def blk {C : StabilizerCode Q k} (L : LogicalBasis C) (V : GL (Fin 2) (ZMod 2)) : BMat (Fin k) :=
  Matrix.fromBlocks
    ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 • 1) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 • overlapZ L)
    ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 • overlapX L) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 • 1)

lemma css_logicalMat (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (V : GL (Fin 2) (ZMod 2)) :
    logicalMat L (autMat 1 (fun _ => V)) = blk L V := by
  have hxz : ∀ j q, L.vec (Sum.inl j) (Sum.inr q) = 0 := fun j q => congrFun (hL j).1 q
  have hzx : ∀ j q, L.vec (Sum.inr j) (Sum.inl q) = 0 := fun j q => congrFun (hL j).2 q
  have hδ : ∀ i j, ∑ q, L.vec (Sum.inl i) (Sum.inl q) * L.vec (Sum.inr j) (Sum.inr q) =
      if i = j then 1 else 0 := by
    intro i j
    have := L.symp_vec (Sum.inl i) (Sum.inr j)
    rw [symp_eq, Fintype.sum_sum_type, omega_apply] at this
    simp only [Sum.swap_inl, Sum.swap_inr, hxz, hzx, mul_zero, Finset.sum_const_zero,
      add_zero] at this
    rw [this]
    simp
  ext a b
  rw [autMat_uniform]
  simp only [logicalMat, Matrix.of_apply, blk]
  rcases a with i | i <;> rcases b with j | j
  · simp only [Sum.swap_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [symp_eq, Fintype.sum_sum_type]
    simp only [Sum.swap_inl, Sum.swap_inr, localMat_inl, localMat_inr, hxz, hzx, mul_zero,
      add_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [mul_assoc, ← Finset.mul_sum, hδ j i]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]
  · simp only [Sum.swap_inl, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
    rw [symp_eq, Fintype.sum_sum_type]
    simp only [Sum.swap_inl, Sum.swap_inr, localMat_inl, localMat_inr, hxz, hzx, mul_zero,
      add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    simp only [overlapZ, Lz, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  · simp only [Sum.swap_inr, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
    rw [symp_eq, Fintype.sum_sum_type]
    simp only [Sum.swap_inl, Sum.swap_inr, localMat_inl, localMat_inr, hxz, hzx, mul_zero,
      add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    simp only [overlapX, Lx, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  · simp only [Sum.swap_inr, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [symp_eq, Fintype.sum_sum_type]
    simp only [Sum.swap_inl, Sum.swap_inr, localMat_inl, localMat_inr, hxz, hzx, mul_zero,
      add_zero, zero_add, zero_mul, Finset.sum_const_zero]
    have : ∑ q, (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * L.vec (Sum.inr j) (Sum.inr q) *
        L.vec (Sum.inl i) (Sum.inl q) =
        (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * ∑ q, L.vec (Sum.inl i) (Sum.inl q) *
          L.vec (Sum.inr j) (Sum.inr q) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    rw [this, hδ i j]

lemma blk_mul {C : StabilizerCode Q k} (L : LogicalBasis C) (hxz : overlapX L * overlapZ L = 1)
    (hzx : overlapZ L * overlapX L = 1) (V W : GL (Fin 2) (ZMod 2)) :
    blk L (V * W) = blk L V * blk L W := by
  simp only [blk, Matrix.fromBlocks_multiply, Units.val_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hzx,
      smul_smul, smul_smul, ← add_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_smul, ← add_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_smul, ← add_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hxz,
      smul_smul, smul_smul, ← add_smul]

lemma blk_one {C : StabilizerCode Q k} (L : LogicalBasis C) : blk L 1 = 1 := by
  simp only [blk, Units.val_one, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), one_smul, zero_smul, Matrix.fromBlocks_one]

/-- `V ↦ blk L V`, a group homomorphism `GL(2, 𝔽₂) → Sp(2k, 𝔽₂)`. -/
noncomputable def psi (C : CSSCode Q k) (hS : IsSSD C) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) : GL (Fin 2) (ZMod 2) →* Sp (Fin k) where
  toFun V := ⟨blk L V, by
    rw [← css_logicalMat C L hL V]
    exact logicalMat_sp _ L _ (autMat_symp 1 _) (ssd_preserves C hS V)⟩
  map_one' := by apply Subtype.ext; exact blk_one L
  map_mul' := by
    intro V W
    apply Subtype.ext
    exact blk_mul L ((AutLimits.proposition_6 C hS).2.1 L hL).1
      ((AutLimits.proposition_6 C hS).2.1 L hL).2 V W

lemma psi_val (C : CSSCode Q k) (hS : IsSSD C) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) (V : GL (Fin 2) (ZMod 2)) : toBMat (psi C hS L hL V) = blk L V := rfl

lemma transL_eq (C : CSSCode Q k) (hC : ¬ IsDecomposable C.toStabilizerCode) (hS : IsSSD C)
    (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L) :
    TransL L = (psi C hS L hL).range := by
  apply le_antisymm
  · unfold TransL
    rw [Subgroup.closure_le]
    rintro g ⟨M, ⟨V, rfl⟩, hP, hg⟩
    obtain ⟨c, hc6, hc⟩ := AutLimits.lemma_9 C hC hS V hP
    have hQ : Nonempty Q := by
      have h1 := C.finrank_add
      have h2 := C.one_le_k
      rw [← Fintype.card_pos_iff]
      omega
    obtain ⟨i₀⟩ := hQ
    have hV : V = fun _ => V i₀ := by
      funext i; apply Units.ext; rw [hc i, hc i₀]
    refine ⟨V i₀, ?_⟩
    apply Subtype.ext
    show blk L (V i₀) = toBMat g
    rw [hg, hV, css_logicalMat C L hL]
  · rintro _ ⟨V, rfl⟩
    apply Subgroup.subset_closure
    exact ⟨autMat 1 (fun _ => V), ⟨fun _ => V, rfl⟩, ssd_preserves C hS V,
      (css_logicalMat C L hL V).symm⟩

lemma psi_inj (C : CSSCode Q k) (hS : IsSSD C) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) : Function.Injective (psi C hS L hL) := by
  intro V W hVW
  have hb : blk L V = blk L W := congrArg Subtype.val hVW
  have hk : 0 < k := C.one_le_k
  have hxz := ((AutLimits.proposition_6 C hS).2.1 L hL).1
  have hzx := ((AutLimits.proposition_6 C hS).2.1 L hL).2
  have hMz : ∃ i j, overlapZ L i j ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h0 : overlapZ L = 0 := by ext i j; exact hno i j
    rw [h0, Matrix.mul_zero] at hxz
    have := congrFun (congrFun hxz ⟨0, hk⟩) ⟨0, hk⟩
    simp at this
  have hMx : ∃ i j, overlapX L i j ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h0 : overlapX L = 0 := by ext i j; exact hno i j
    rw [h0, Matrix.zero_mul] at hxz
    have := congrFun (congrFun hxz ⟨0, hk⟩) ⟨0, hk⟩
    simp at this
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b
  · have := congrFun (congrFun hb (Sum.inl ⟨0, hk⟩)) (Sum.inl ⟨0, hk⟩)
    simpa [blk] using this
  · obtain ⟨i, j, hij⟩ := hMz
    have := congrFun (congrFun hb (Sum.inl i)) (Sum.inr j)
    simp only [blk, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hij this
  · obtain ⟨i, j, hij⟩ := hMx
    have := congrFun (congrFun hb (Sum.inr i)) (Sum.inl j)
    simp only [blk, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hij this
  · have := congrFun (congrFun hb (Sum.inr ⟨0, hk⟩)) (Sum.inr ⟨0, hk⟩)
    simpa [blk] using this

end SSD

/-! ### `GL(2, 𝔽₂) ≅ S₃` -/

section S3

instance nzAct : MulAction (GL (Fin 2) (ZMod 2)) {v : Fin 2 → ZMod 2 // v ≠ 0} where
  smul g v := ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1, by
    intro h
    apply v.2
    have h1 : ((g⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ
        ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1) = v.1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at h1
    exact h1.symm⟩
  one_smul v := by
    apply Subtype.ext
    show ((1 : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1 = v.1
    simp
  mul_smul g h v := by
    apply Subtype.ext
    show ((g * h : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1 =
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ((h : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1)
    rw [Units.val_mul, Matrix.mulVec_mulVec]

lemma nz_card : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp

lemma gl_card : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Fintype.card_eq_nat_card, Matrix.card_GL_field, ZMod.card]
  simp [Fin.prod_univ_two]

lemma gl_s3 : Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
  classical
  let φ := MulAction.toPermHom (GL (Fin 2) (ZMod 2)) {v : Fin 2 → ZMod 2 // v ≠ 0}
  have hinj : Function.Injective φ := by
    intro g g' hgg
    have hcol : ∀ v : {v : Fin 2 → ZMod 2 // v ≠ 0},
        (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1 = (g' : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.1 := by
      intro v
      have := congrArg (fun σ : Equiv.Perm _ => (σ v).1) hgg
      exact this
    apply Units.ext
    ext i j
    have e : (Pi.single j 1 : Fin 2 → ZMod 2) ≠ 0 := by
      intro h; have := congrFun h j; simp at this
    have := congrFun (hcol ⟨Pi.single j 1, e⟩) i
    simpa [Matrix.mulVec_single] using this
  have hcard : Fintype.card (GL (Fin 2) (ZMod 2)) =
      Fintype.card (Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0}) := by
    rw [Fintype.card_perm, nz_card, gl_card]; decide
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq nz_card))⟩

end S3

/-! ### Changing the logical basis conjugates the transversal group -/

section Change

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma transL_change (C : StabilizerCode Q k) (L L' : LogicalBasis C) :
    TransL L' = (TransL L).map
      (MulAut.conj (⟨coordMat L L', coord_sp C L L'⟩ : Sp (Fin k))⁻¹).toMonoidHom := by
  set h : Sp (Fin k) := ⟨coordMat L L', coord_sp C L L'⟩ with hh
  unfold TransL
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨M, ⟨V, rfl⟩, hP, hg⟩
    have hsym := autMat_symp 1 V
    refine ⟨⟨logicalMat L (autMat 1 V), logicalMat_sp C L _ hsym hP⟩,
      ⟨autMat 1 V, ⟨V, rfl⟩, hP, rfl⟩, ?_⟩
    apply Subtype.ext
    show toBMat h⁻¹ * logicalMat L (autMat 1 V) * toBMat h = toBMat g
    rw [hg, logicalMat_change C L L' _ hsym hP]
  · rintro ⟨g₀, ⟨M, ⟨V, rfl⟩, hP, hg₀⟩, rfl⟩
    refine ⟨autMat 1 V, ⟨V, rfl⟩, hP, ?_⟩
    rw [logicalMat_change C L L' _ (autMat_symp 1 V) hP]
    show toBMat h⁻¹ * toBMat g₀ * toBMat h = _
    rw [hg₀]

lemma conj_aux {G : Type*} [Group G] (H K : Subgroup G) (h : G)
    (hK : K = H.map (MulAut.conj h⁻¹).toMonoidHom) : MulAut.conj h • K = H := by
  subst hK
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    rw [MulAut.smul_def, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
    have : h * (h⁻¹ * z * h) * h⁻¹ = z := by group
    rw [this]; exact hz
  · intro hx
    refine ⟨h⁻¹ * x * h, Subgroup.mem_map.mpr ⟨x, hx, ?_⟩, ?_⟩
    · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    · rw [MulAut.smul_def, MulAut.conj_apply]; group

lemma transL_conjEq (C : StabilizerCode Q k) (L L' : LogicalBasis C) :
    ConjEq ⊤ (TransL L') (TransL L) :=
  ⟨_, Subgroup.mem_top _, conj_aux _ _ _ (transL_change C L L')⟩

end Change

end AT5

open AutLimits AT5 in
/-- **Theorem 5** (fixed transversal logical group on indecomposable SSD CSS codes;
arXiv:2609.19250v1, p. 54). Let `C` be an indecomposable `⟦n, k⟧` SSD CSS code and `L = (L_x, L_z)`
a CSS logical basis, `M_x = L_x L_xᵀ`, `M_z = L_z L_zᵀ` (inverses of each other). Then
`Trans_L(C) = {[[pI, rM_z], [qM_x, sI]] : [[p, r], [q, s]] ∈ Sp(2, F₂)} ≅ S₃` (B92); the six
logical actions are performed by `I^{⊗n}, S^{⊗n}, (HSH)^{⊗n}, H^{⊗n}, (HS)^{⊗n}, (SH)^{⊗n}` (each
an automorphism, after a Pauli correction): `V^{⊗n}` with `V = [[p, r], [q, s]]` has logical action
`[[pI, rM_z], [qM_x, sI]]`. In any logical basis `Trans_L(C)` is `Sp(2k, F₂)`-conjugate to this
group. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (hS : IsSSD C)
    (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L) :
    overlapX L * overlapZ L = 1 ∧
    (TransL L : Set (Sp (Fin k))) = {g | ∃ V : GL (Fin 2) (ZMod 2),
      toBMat g = Matrix.fromBlocks
        ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 • 1) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 • overlapZ L)
        ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 • overlapX L) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 • 1)} ∧
    Nonempty (TransL L ≃* Equiv.Perm (Fin 3)) ∧
    (∀ V : GL (Fin 2) (ZMod 2), Preserves C.toStabilizerCode (autMat 1 (fun _ => V)) ∧
      logicalMat L (autMat 1 (fun _ => V)) = Matrix.fromBlocks
        ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 • 1) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 • overlapZ L)
        ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 • overlapX L) ((V : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 • 1)) ∧
    ∀ L' : LogicalBasis C.toStabilizerCode, ConjEq ⊤ (TransL L') (TransL L) := by
  refine ⟨((AutLimits.proposition_6 C hS).2.1 L hL).1, ?_, ?_, ?_, fun L' => transL_conjEq _ L L'⟩
  · rw [transL_eq C hC hS L hL]
    ext g
    simp only [MonoidHom.coe_range, Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨V, rfl⟩
      exact ⟨V, rfl⟩
    · rintro ⟨V, hV⟩
      exact ⟨V, Subtype.ext hV.symm⟩
  · obtain ⟨e⟩ := gl_s3
    exact ⟨(MulEquiv.subgroupCongr (transL_eq C hC hS L hL)).trans
      ((MonoidHom.ofInjective (psi_inj C hS L hL)).symm.trans e)⟩
  · intro V
    exact ⟨ssd_preserves C hS V, css_logicalMat C L hL V⟩
