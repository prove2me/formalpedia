-- Prove2me | solution 1 for ConstGapCircuits.CG.discrete_triangle_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:51:58.99285+00:00
-- url     : https://prove2.me/submissions/9a1cc56a-9a6c-4b73-936f-30d328d42e6e

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb

open scoped ComplexOrder
namespace ConstGapCircuits.PAULib
open ConstGapCircuits ConstGapCircuits.CG Matrix

def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Mat n :=
  fun x y => ∏ i, M i (x i) (y i)

theorem pauli_eq_tens {n : ℕ} (p : Fin n → Fin 4) : pauli p = tens (fun i => pauliSingle (p i)) := rfl

theorem tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_mul_distrib]

theorem tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x z
  simp only [tens, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : x = y
  · subst h; simp
  · have : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    simp [h, this]

def letterPhase : Fin 4 → Fin 4 → ℕ := ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]]

theorem letter_mul (a b : Fin 4) :
    pauliSingle a * pauliSingle b = Complex.I ^ (letterPhase a b) • pauliSingle (letterMul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterMul, letterPhase, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

theorem letter_swap (a b : Fin 4) :
    pauliSingle a * pauliSingle b =
      (if letterAnti a b = true then (-1 : ℂ) else 1) • (pauliSingle b * pauliSingle a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterAnti, Matrix.mul_apply, Fin.sum_univ_two]

theorem letter_herm (a : Fin 4) : (pauliSingle a)ᴴ = pauliSingle a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, Matrix.conjTranspose_apply]

theorem pauli_zero {n : ℕ} : pauli (0 : Fin n → Fin 4) = 1 := by
  rw [pauli_eq_tens]
  have : (fun i : Fin n => pauliSingle ((0 : Fin n → Fin 4) i)) = fun _ => 1 := by
    funext i; simp [pauliSingle]
  rw [this, tens_one]

theorem pauli_mul {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = (∏ i, Complex.I ^ (letterPhase (p i) (q i))) • pauli (pmul p q) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, pauli_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact letter_mul _ _

theorem pauli_mul_phase {n : ℕ} (p q : Fin n → Fin 4) :
    ∃ k : Fin 4, pauli p * pauli q = (Complex.I ^ (k : ℕ)) • pauli (pmul p q) := by
  refine ⟨⟨(∑ i, letterPhase (p i) (q i)) % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [pauli_mul, Finset.prod_pow_eq_pow_sum, Complex.I_pow_eq_pow_mod]

theorem pauli_swap {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = ((-1 : ℂ) ^ (Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card) •
      (pauli q * pauli p) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, tens_mul]
  have : (fun i => pauliSingle (p i) * pauliSingle (q i)) = fun i =>
      (if letterAnti (p i) (q i) = true then (-1 : ℂ) else 1) • (pauliSingle (q i) * pauliSingle (p i)) := by
    funext i; exact letter_swap _ _
  rw [this, tens_smul, Finset.prod_ite]
  simp

theorem pauli_anti {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) :
    pauli p * pauli q = -(pauli q * pauli p) := by
  rw [pauli_swap, Odd.neg_one_pow h]; simp

theorem pauli_comm {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ anti p q) :
    pauli p * pauli q = pauli q * pauli p := by
  rw [pauli_swap]
  unfold anti at h
  rw [Nat.not_odd_iff_even] at h
  rw [Even.neg_one_pow h]; simp

theorem pmul_self {n : ℕ} (p : Fin n → Fin 4) : pmul p p = 0 := by
  funext i; simp only [pmul]; generalize p i = a; fin_cases a <;> rfl

theorem pauli_sq {n : ℕ} (p : Fin n → Fin 4) : pauli p * pauli p = 1 := by
  rw [pauli_mul, pmul_self, pauli_zero]
  have : ∀ i, letterPhase (p i) (p i) = 0 := by
    intro i; generalize p i = a; fin_cases a <;> rfl
  simp [this]

theorem pauli_herm {n : ℕ} (p : Fin n → Fin 4) : (pauli p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauli]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h := congrFun (congrFun (letter_herm (p i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

end ConstGapCircuits.PAULib

namespace ConstGapCircuits.PAULib
open ConstGapCircuits ConstGapCircuits.CG Matrix

theorem closedGenerated_fixed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : UnitaryRep G) (S : Set G) (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ closedGenerated S, Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v) ↔
      ∀ g ∈ S, Matrix.mulVec (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
  constructor
  · intro h g hg
    exact h g (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg))
  · intro h
    let H : Subgroup G :=
      { carrier := {g | Matrix.mulVec (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul]
          change Matrix.mulVec ((ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom b : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v
          rw [← Matrix.mulVec_mulVec, hb, ha]
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have h1 : (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom a : Matrix _ _ ℂ) = 1 := by
            have := congrArg (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (inv_mul_cancel a)
            simpa using this
          calc (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ).mulVec v
              = (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ).mulVec
                  ((ρ.hom a : Matrix _ _ ℂ).mulVec v) := by rw [ha]
            _ = v := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] }
    have hclosed : IsClosed (H : Set G) :=
      isClosed_eq (Continuous.matrix_mulVec (continuous_subtype_val.comp ρ.continuous_hom)
        continuous_const) continuous_const
    intro k hk
    exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le H).mpr h) hclosed hk

theorem circle_not_discrete : ¬ DiscreteTopology circleAngles := by
  intro hd
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace circleAngles :=
    isCompact_iff_compactSpace.mp circleAngles.isClosed'.isCompact
  have : Finite circleAngles := finite_of_compact_of_discrete
  have hinj : Function.Injective (fun x : Set.Ico (0 : ℝ) (0 + 2 * Real.pi) =>
      (⟨((x : ℝ) : AngleGroup), AddSubgroup.mem_top _⟩ : circleAngles)) := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only at h
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico x.2 y.2).mp h)
  have : Finite (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) := Finite.of_injective _ hinj
  have hinf : (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)).Infinite := Set.Ico_infinite (by linarith [Real.two_pi_pos])
  exact hinf (Set.toFinite _)

def cliffSet : Set AngleGroup :=
  Set.range (fun m : Fin 8 => ((((m : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : AngleGroup))

theorem cliffordAngles_sub : (cliffordAngles : Set AngleGroup) ⊆ cliffSet := by
  change ((AddSubgroup.zmultiples ((Real.pi / 4 : ℝ) : AngleGroup)).topologicalClosure : Set AngleGroup) ⊆ _
  rw [AddSubgroup.topologicalClosure_coe]
  refine closure_minimal ?_ (Set.finite_range _).isClosed
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨(k % 8).toNat, by omega⟩, ?_⟩
  have hk : k = 8 * (k / 8) + (((k % 8).toNat : ℕ) : ℤ) := by omega
  have hkR : (k : ℝ) = 8 * ((k / 8 : ℤ) : ℝ) + (((k % 8).toNat : ℕ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at this ⊢
    exact this
  simp only [Fin.val_mk]
  rw [← AddCircle.coe_zsmul]
  rw [show (k • (Real.pi / 4) : ℝ) = (((k % 8).toNat : ℕ) : ℝ) * (Real.pi / 4) + (k / 8 : ℤ) • (2 * Real.pi) by
    rw [zsmul_eq_mul, zsmul_eq_mul, hkR]; ring]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

theorem cliffordAngles_finite : (cliffordAngles : Set AngleGroup).Finite :=
  (Set.finite_range _).subset cliffordAngles_sub

theorem cliffordAngles_discrete : DiscreteTopology cliffordAngles := by
  have : Finite cliffordAngles := cliffordAngles_finite.to_subtype
  infer_instance

theorem pi4_mem_cliffordAngles : (((Real.pi / 4 : ℝ)) : AngleGroup) ∈ cliffordAngles :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)

theorem rotation_periodic {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) (k : ℤ) :
    rotation p (θ + k * (2 * Real.pi)) = rotation p θ := by
  simp only [rotation]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rotation_eq_of_coe_eq {n : ℕ} (p : Fin n → Fin 4) {θ φ : ℝ}
    (h : (θ : AngleGroup) = (φ : AngleGroup)) : rotation p θ = rotation p φ := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp
    (show ((θ - φ : ℝ) : AngleGroup) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  have : θ = φ + k * (2 * Real.pi) := by rw [zsmul_eq_mul] at hk; linarith
  rw [this, rotation_periodic]

theorem lin_mul {n : ℕ} (P : Mat n) (hP : P * P = 1) (a b c d : ℂ) :
    (a • (1 : Mat n) + b • P) * (c • 1 + d • P) = (a * c + b * d) • (1 : Mat n) + (a * d + b * c) • P := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hP, smul_smul]
  module

theorem rotation_add {n : ℕ} (p : Fin n → Fin 4) (a b : ℝ) :
    rotation p a * rotation p b = rotation p (a + b) := by
  unfold rotation
  rw [lin_mul _ (pauli_sq p)]
  congr 2
  · rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((Real.sin a : ℂ) * (Real.sin b : ℂ)) * Complex.I_sq
  · rw [Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring

theorem rotation_zero {n : ℕ} (p : Fin n → Fin 4) : rotation p 0 = 1 := by
  simp [rotation]

theorem rotation_natmul {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (m : ℕ) :
    rotation p ((m : ℝ) * φ) = rotation p φ ^ m := by
  induction m with
  | zero => simp [rotation_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← rotation_add, ih, pow_succ]

theorem rotation_conjTranspose {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    (rotation p θ)ᴴ = rotation p (-θ) := by
  unfold rotation
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (pauli_herm p).eq, Real.cos_neg, Real.sin_neg]
  congr 2
  · exact Complex.conj_ofReal _
  · rw [star_mul', Complex.ofReal_neg]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem rotation_comm {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ anti p q) (θ : ℝ) :
    pauli q * rotation p θ = rotation p θ * pauli q := by
  unfold rotation
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, mul_one, pauli_comm p q h]

theorem anti_symm {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) : anti q p := by
  unfold anti at *
  have : (Finset.univ.filter fun i => letterAnti (q i) (p i) = true) =
      (Finset.univ.filter fun i => letterAnti (p i) (q i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize p i = a; generalize q i = b
    fin_cases a <;> fin_cases b <;> decide
  rw [this]; exact h

theorem rotation_anti {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) (θ : ℝ) :
    pauli q * rotation p θ = rotation p (-θ) * pauli q := by
  unfold rotation
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, mul_one, pauli_anti q p (anti_symm p q h), Real.cos_neg, Real.sin_neg]
  push_cast
  simp only [mul_neg, neg_smul, smul_neg]

theorem exists_anti {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) : ∃ q, anti p q := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  refine ⟨fun j => if j = i then (if p i = 1 then 2 else 1) else 0, ?_⟩
  unfold anti
  have : (Finset.univ.filter fun j => letterAnti (p j)
      ((fun j => if j = i then (if p i = 1 then 2 else 1) else 0) j) = true) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj
      simp only [if_true, iff_true]
      revert hi; generalize p j = a; intro hi
      fin_cases a <;> simp_all <;> decide
    · simp only [hj, if_false, iff_false]
      generalize p j = a
      fin_cases a <;> decide
  rw [this]; simp

theorem det_rotation_sq {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det * (rotation p θ).det = 1 := by
  obtain ⟨q, hq⟩ := exists_anti p hp
  have h1 : pauli q * rotation p θ * pauli q = rotation p (-θ) := by
    rw [rotation_anti p q hq, mul_assoc, pauli_sq, mul_one]
  have h2 : (rotation p (-θ)).det = (rotation p θ).det := by
    rw [← h1, Matrix.det_mul, Matrix.det_mul, mul_comm (pauli q).det, mul_assoc, ← Matrix.det_mul,
      pauli_sq, Matrix.det_one, mul_one]
  have h3 := congrArg Matrix.det (rotation_add p θ (-θ))
  rw [Matrix.det_mul, add_neg_cancel, rotation_zero, Matrix.det_one, h2] at h3
  exact h3

theorem det_rotation {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det = 1 := by
  have := det_rotation_sq p hp (θ / 2)
  rw [← Matrix.det_mul, rotation_add, add_halves] at this
  exact this

theorem rotation_unitary {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    rotation p θ * star (rotation p θ) = 1 := by
  rw [Matrix.star_eq_conjTranspose, rotation_conjTranspose, rotation_add, add_neg_cancel, rotation_zero]

theorem rotation_mem_SU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) : rotation p θ ∈ SU n :=
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (rotation_unitary p θ), det_rotation p hp θ⟩

noncomputable def rotSU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) : SU n := ⟨rotation p θ, rotation_mem_SU p hp θ⟩

theorem rotSU_val {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    ((rotSU p hp θ : SU n) : Mat n) = rotation p θ := rfl

theorem rotSU_inv {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (((rotSU p hp θ)⁻¹ : SU n) : Mat n) = rotation p (-θ) := by
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, rotSU_val,
    Matrix.star_eq_conjTranspose, rotation_conjTranspose]

theorem rotation_double {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4)) :
    ∃ j : ℕ, rotation p φ * rotation p φ = Complex.I ^ j • pauli p := by
  rw [rotation_add]
  rcases hφ with rfl | rfl
  · refine ⟨1, ?_⟩
    rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring]
    simp [rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · refine ⟨3, ?_⟩
    rw [show -(Real.pi / 4) + -(Real.pi / 4) = -(Real.pi / 2) by ring]
    simp [rotation, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, pow_succ]

theorem conj_pauli {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4))
    (q : Fin n → Fin 4) :
    ∃ k : ℕ, ∃ r : Fin n → Fin 4, rotation p φ * pauli q * rotation p (-φ) = Complex.I ^ k • pauli r := by
  by_cases h : anti p q
  · obtain ⟨j, hj⟩ := rotation_double p φ hφ
    obtain ⟨k, hk⟩ := pauli_mul_phase p q
    refine ⟨j + k, pmul p q, ?_⟩
    rw [mul_assoc, rotation_anti p q h, neg_neg, ← mul_assoc, hj, Matrix.smul_mul, hk, smul_smul, ← pow_add]
  · refine ⟨0, q, ?_⟩
    rw [← rotation_comm p q h, mul_assoc, rotation_add, add_neg_cancel, rotation_zero, mul_one, pow_zero, one_smul]

theorem conj_mem {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4))
    (V h : SU n) (hV : (V : Mat n) = rotation p φ) (hVi : ((V⁻¹ : SU n) : Mat n) = rotation p (-φ))
    (hh : h ∈ specialPauliSet n) : V * h * V⁻¹ ∈ specialPauliSet n := by
  obtain ⟨k, q, hq⟩ := hh
  obtain ⟨k', r, hr⟩ := conj_pauli p φ hφ q
  refine ⟨⟨(k + k') % 4, Nat.mod_lt _ (by norm_num)⟩, r, ?_⟩
  show (V : Mat n) * (h : Mat n) * ((V⁻¹ : SU n) : Mat n) = Complex.I ^ ((k + k') % 4) • pauli r
  rw [hV, hq, hVi, Matrix.mul_smul, Matrix.smul_mul, hr, smul_smul, ← pow_add,
    ← Complex.I_pow_eq_pow_mod]

theorem rotSU_mem_clifford {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) :
    rotSU p hp (Real.pi / 4) ∈ clifford n := by
  show rotSU p hp (Real.pi / 4) ∈ Subgroup.normalizer (specialPauliSet n)
  rw [Subgroup.mem_set_normalizer_iff]
  intro h
  constructor
  · exact conj_mem p _ (Or.inl rfl) _ h (rotSU_val _ _ _) (rotSU_inv _ _ _)
  · intro hm
    have := conj_mem p (-(Real.pi / 4)) (Or.inr rfl) _ _ (rotSU_inv p hp _)
      (by rw [inv_inv, rotSU_val, neg_neg]) hm
    have e : (rotSU p hp (Real.pi / 4))⁻¹ * (rotSU p hp (Real.pi / 4) * h * (rotSU p hp (Real.pi / 4))⁻¹) *
        (rotSU p hp (Real.pi / 4))⁻¹⁻¹ = h := by group
    rwa [e] at this

theorem rotation_of_mem_cliffordAngles {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ)
    (hθ : (θ : AngleGroup) ∈ cliffordAngles) : ∃ m : ℕ, rotation p θ = rotation p (Real.pi / 4) ^ m := by
  obtain ⟨m, hm⟩ := cliffordAngles_sub hθ
  refine ⟨m, ?_⟩
  rw [← rotation_natmul]
  exact (rotation_eq_of_coe_eq p hm).symm

theorem cliffordTheta_fixed' (n : ℕ) (hn : 1 ≤ n) (p : PauliIndex n) (ρ : UnitaryRep (Cl n))
    (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p.val,
      (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) ↔
    ∀ U : Cl n, (((U : SU n) : Mat n) = rotation p.val (Real.pi / 4) ∨
      (U : SU n) ∈ Subgroup.center (SU n)) → (Matrix.mulVec (ρ.hom U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by
  unfold thetaSubgroup
  rw [closedGenerated_fixed]
  constructor
  · rintro h U (hU | hU)
    · exact h U (Or.inl ⟨Real.pi / 4, pi4_mem_cliffordAngles, hU⟩)
    · exact h U (Or.inr ⟨cliffordAngles_discrete, hU⟩)
  · rintro h U (⟨θ, hθ, hU⟩ | ⟨-, hU⟩)
    · obtain ⟨m, hm⟩ := rotation_of_mem_cliffordAngles p.val θ hθ
      let V : Cl n := ⟨rotSU p.val p.prop (Real.pi / 4), rotSU_mem_clifford p.val p.prop⟩
      have hV : Matrix.mulVec (ρ.hom V : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := h V (Or.inl rfl)
      have hpow : ∀ k : ℕ, (((V ^ k : Cl n) : SU n) : Mat n) = rotation p.val (Real.pi / 4) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
      have hfix : ∀ k : ℕ, Matrix.mulVec (ρ.hom (V ^ k) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, map_mul]
          change Matrix.mulVec ((ρ.hom (V ^ k) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
            (ρ.hom V : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v
          rw [← Matrix.mulVec_mulVec, hV, ih]
      have hUV : U = V ^ m := Subtype.ext (Subtype.ext (by
        change ((cliffordInclusion n U : SU n) : Mat n) = _
        rw [hU, hm, hpow]))
      rw [hUV]
      exact hfix m
    · exact h U (Or.inr hU)

end ConstGapCircuits.PAULib

namespace ConstGapCircuits.FNDLib

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

section Rep
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : UnitaryRep G)

theorem rep_continuous : Continuous fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
  continuous_subtype_val.comp ρ.continuous_hom

theorem rep_mul (g h : G) : (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom h = ρ.hom (g * h) := by
  rw [map_mul]; rfl

theorem rep_one : (ρ.hom 1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 := by
  rw [map_one]; rfl

theorem rep_star (g : G) : star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = ρ.hom g⁻¹ := by
  rw [map_inv]; rfl

theorem rep_star_mul (g : G) : star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom g = 1 := by
  rw [rep_star, rep_mul, inv_mul_cancel, rep_one]

noncomputable def comap {H : Type} [Group H] [TopologicalSpace H] (f : H →* G) (hf : Continuous f) :
    UnitaryRep H where
  dim := ρ.dim
  hom := ρ.hom.comp f
  continuous_hom := ρ.continuous_hom.comp hf

noncomputable def mulVecL (d : ℕ) (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ v
      map_add' := fun A B => Matrix.add_mulVec A B v
      map_smul' := fun c A => Matrix.smul_mulVec c A v }

end Rep

section Proj
variable {d : ℕ}

theorem proj_eq_of_fixed (P Q : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P ∧ P.IsHermitian)
    (hQ : Q * Q = Q ∧ Q.IsHermitian) (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have hPQ : P * Q = Q := by
    ext i j
    have h1 : Q *ᵥ (Pi.single j 1) = Q *ᵥ (Q *ᵥ (Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, hQ.1]
    have h2 := (h (Q *ᵥ Pi.single j 1)).2 h1.symm
    have := congrFun h2 i
    rw [Matrix.mulVec_single_one] at this
    have e : (P * Q) i j = (P *ᵥ Q.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, this]; rfl
  have hQP : Q * P = P := by
    ext i j
    have h1 : P *ᵥ (Pi.single j 1) = P *ᵥ (P *ᵥ (Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, hP.1]
    have h2 := (h (P *ᵥ Pi.single j 1)).1 h1.symm
    have := congrFun h2 i
    rw [Matrix.mulVec_single_one] at this
    have e : (Q * P) i j = (Q *ᵥ P.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, this]; rfl
  have e1 : P = Pᴴ := hP.2.symm
  have e2 : Q = Qᴴ := hQ.2.symm
  calc P = Pᴴ := e1
    _ = (Q * P)ᴴ := by rw [hQP]
    _ = Pᴴ * Qᴴ := Matrix.conjTranspose_mul Q P
    _ = P * Q := by rw [← e1, ← e2]
    _ = Q := hPQ

end Proj

section Haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : UnitaryRep G)
set_option linter.unusedSectionVars false

instance haar_leftInv : (haarProbability (G := G)).IsMulLeftInvariant := by
  unfold haarProbability; infer_instance

theorem rep_integrable (μ : Measure G) [IsFiniteMeasure μ] :
    Integrable (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) μ :=
  (rep_continuous ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_mul_left (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    X * moment μ ρ = ∫ g, X * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂μ := by
  have := (ContinuousLinearMap.mul ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) X).integral_comp_comm
    (rep_integrable ρ μ)
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [this]; rfl

theorem moment_mul_right (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    moment μ ρ * X = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * X ∂μ := by
  have := ((ContinuousLinearMap.mul ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)).flip X).integral_comp_comm
    (rep_integrable ρ μ)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at this
  rw [this]; rfl

theorem moment_mulVec (μ : Measure G) [IsFiniteMeasure μ] (v : Fin ρ.dim → ℂ) :
    moment μ ρ *ᵥ v = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v ∂μ := by
  have := (mulVecL ρ.dim v).integral_comp_comm (rep_integrable ρ μ)
  exact this.symm

theorem mul_P (h : G) : (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
    invariantProjector ρ = invariantProjector ρ := by
  unfold invariantProjector
  rw [moment_mul_left]
  simp_rw [rep_mul]
  exact integral_mul_left_eq_self (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) h

theorem P_mul_P : invariantProjector ρ * invariantProjector ρ = invariantProjector ρ := by
  nth_rewrite 1 [invariantProjector]
  rw [moment_mul_right]
  simp_rw [mul_P]
  simp

theorem starP_mul (h : G) : star (invariantProjector ρ) *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = star (invariantProjector ρ) := by
  have := congrArg star (mul_P ρ h⁻¹)
  rwa [star_mul, rep_star, inv_inv] at this

theorem star_P : star (invariantProjector ρ) = invariantProjector ρ := by
  have h1 : star (invariantProjector ρ) * invariantProjector ρ = star (invariantProjector ρ) := by
    calc star (invariantProjector ρ) * invariantProjector ρ
        = star (invariantProjector ρ) * moment (haarProbability (G := G)) ρ := rfl
      _ = ∫ g, star (invariantProjector ρ) * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
            ∂(haarProbability (G := G)) := moment_mul_left ρ _ _
      _ = star (invariantProjector ρ) := by simp_rw [starP_mul]; simp
  have h2 := congrArg star h1
  rw [star_mul, star_star] at h2
  exact h1.symm.trans h2

theorem P_mul (h : G) : invariantProjector ρ *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = invariantProjector ρ := by
  have := starP_mul ρ h
  rwa [star_P] at this

theorem invariantProjector_spec' :
    invariantProjector ρ * invariantProjector ρ = invariantProjector ρ ∧
    (invariantProjector ρ).IsHermitian ∧
    (∀ g : G, ((ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * invariantProjector ρ = invariantProjector ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (invariantProjector ρ) v = v ↔
      ∀ g : G, Matrix.mulVec ((ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by
  refine ⟨P_mul_P ρ, star_P ρ, mul_P ρ, fun v => ⟨fun hv g => ?_, fun hv => ?_⟩⟩
  · rw [← hv, Matrix.mulVec_mulVec, mul_P]
  · unfold invariantProjector
    rw [moment_mulVec]
    simp_rw [hv]
    simp

theorem moment_map {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (f : H →* G) (hf : Continuous f) (μ : Measure H) :
    moment (μ.map f) ρ = moment μ (comap ρ f hf) := by
  unfold moment
  rw [integral_map hf.measurable.aemeasurable]
  · rfl
  · exact (rep_continuous ρ).aestronglyMeasurable

def subtypeHom (K : ClosedSubgroup G) : K →* G where
  toFun := fun x => x.1
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem subtypeHom_continuous (K : ClosedSubgroup G) : Continuous (subtypeHom K) :=
  continuous_subtype_val

theorem subgroupProjector_eq (K : ClosedSubgroup G) :
    subgroupProjector K ρ = invariantProjector (comap ρ (subtypeHom K) (subtypeHom_continuous K)) := by
  unfold subgroupProjector invariantProjector haarOn
  exact moment_map ρ (subtypeHom K) (subtypeHom_continuous K) _

theorem subgroupProjector_spec' (K : ClosedSubgroup G) :
    subgroupProjector K ρ * subgroupProjector K ρ = subgroupProjector K ρ ∧
    (subgroupProjector K ρ).IsHermitian ∧
    (∀ k ∈ K, ((ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * subgroupProjector K ρ = subgroupProjector K ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (subgroupProjector K ρ) v = v ↔
      ∀ k ∈ K, Matrix.mulVec ((ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by
  rw [subgroupProjector_eq]
  obtain ⟨h1, h2, h3, h4⟩ := invariantProjector_spec' (comap ρ (subtypeHom K) (subtypeHom_continuous K))
  refine ⟨h1, h2, fun k hk => h3 ⟨k, hk⟩, fun v => ?_⟩
  exact (h4 v).trans ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩

end Haar

section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem closedGenerated_fixed' (S : Set G) (ρ : UnitaryRep G) (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ closedGenerated S, (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) ↔
      ∀ s ∈ S, (Matrix.mulVec (ρ.hom s : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by
  constructor
  · intro h s hs
    exact h s (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hs))
  · intro h
    let F : Subgroup G :=
      { carrier := {k | (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v}
        one_mem' := by
          change (ρ.hom 1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          rw [rep_one, Matrix.one_mulVec]
        mul_mem' := by
          intro a b ha hb
          change (ρ.hom (a * b) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          change (ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at ha
          change (ρ.hom b : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at hb
          rw [← rep_mul, ← Matrix.mulVec_mulVec, hb, ha]
        inv_mem' := by
          intro a ha
          change (ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at ha
          change (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          calc (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v
              = (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ
                  ((ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v) := by rw [ha]
            _ = v := by rw [Matrix.mulVec_mulVec, rep_mul, inv_mul_cancel, rep_one, Matrix.one_mulVec] }
    have hF : IsClosed (F : Set G) :=
      isClosed_eq ((mulVecL ρ.dim v).continuous.comp (rep_continuous ρ)) continuous_const
    have h1 : Subgroup.closure S ≤ F := (Subgroup.closure_le F).2 h
    have h2 := Subgroup.topologicalClosure_minimal _ h1 hF
    intro k hk
    exact h2 hk

end Gen

section Haar2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : UnitaryRep G)
set_option linter.unusedSectionVars false

theorem moment_comm (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
    (h : ∀ g, X * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * X) :
    X * moment μ ρ = moment μ ρ * X := by
  rw [moment_mul_left, moment_mul_right]
  simp_rw [h]

theorem subgroupProjector_commute' (K K' : ClosedSubgroup G)
    (hKK' : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) :
    subgroupProjector K ρ * subgroupProjector K' ρ = subgroupProjector K' ρ * subgroupProjector K ρ := by
  have hc : ∀ a : K, (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * subgroupProjector K' ρ =
      subgroupProjector K' ρ * (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
    intro a
    rw [subgroupProjector_eq]
    exact moment_comm (comap ρ (subtypeHom K') (subtypeHom_continuous K')) _ _
      (fun b => by
        change (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom b.1 = ρ.hom b.1 * ρ.hom a.1
        rw [rep_mul, rep_mul, hKK' a.1 a.2 b.1 b.2])
  rw [subgroupProjector_eq ρ K]
  exact (moment_comm (comap ρ (subtypeHom K) (subtypeHom_continuous K)) _ _
    (fun a => (hc a).symm)).symm

theorem moment_average' {ι : Type} [Fintype ι] (μ : ι → Measure G)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    moment ((Fintype.card ι : ENNReal)⁻¹ • ∑ i, μ i) ρ =
      (Fintype.card ι : ℂ)⁻¹ • ∑ i, moment (μ i) ρ := by
  unfold moment
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => by
    have := hμ i; exact rep_integrable ρ (μ i))]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl

theorem rep_bound : ∃ C, ∀ g : G, ‖(ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (rep_continuous ρ).continuousOn
  exact ⟨C, fun g => hC g (Set.mem_univ g)⟩

theorem moment_mconv [MeasurableMul₂ G] (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    moment (μ.mconv ν) ρ = moment μ ρ * moment ν ρ := by
  unfold Measure.mconv
  have hint : Integrable (fun z : G × G => (ρ.hom z.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
      (ρ.hom z.2 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (μ.prod ν) := by
    obtain ⟨C, hC⟩ := rep_bound ρ
    refine Integrable.of_bound ?_ (C * C) (Filter.Eventually.of_forall fun z => ?_)
    · exact (((rep_continuous ρ).stronglyMeasurable.comp_measurable measurable_fst).mul
        ((rep_continuous ρ).stronglyMeasurable.comp_measurable measurable_snd)).aestronglyMeasurable
    · refine (norm_mul_le _ _).trans ?_
      have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) h0
  calc moment (Measure.map (fun x : G × G => x.1 * x.2) (μ.prod ν)) ρ
      = ∫ z, (ρ.hom (z.1 * z.2) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(μ.prod ν) := by
        unfold moment
        rw [integral_map measurable_mul.aemeasurable (rep_continuous ρ).aestronglyMeasurable]
    _ = ∫ z, (ρ.hom z.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
          (ρ.hom z.2 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(μ.prod ν) := by
        simp_rw [rep_mul]
    _ = ∫ x, ∫ y, (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
          (ρ.hom y : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂ν ∂μ := integral_prod _ hint
    _ = ∫ x, (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * moment ν ρ ∂μ := by
        simp_rw [← moment_mul_left]
    _ = moment μ ρ * moment ν ρ := (moment_mul_right ρ μ _).symm

theorem moment_dirac_one : moment (Measure.dirac (1 : G)) ρ = 1 := by
  unfold moment
  rw [integral_dirac' _ _ (rep_continuous ρ).stronglyMeasurable, rep_one]

theorem moment_foldl [MeasurableMul₂ G] (l : List (Measure G)) (hl : ∀ μ ∈ l, IsFiniteMeasure μ) :
    ∀ (acc : Measure G) [IsFiniteMeasure acc],
      moment (l.foldl Measure.mconv acc) ρ = moment acc ρ * (l.map (fun μ => moment μ ρ)).prod := by
  induction l with
  | nil => intro acc _; simp
  | cons μ l ih =>
    intro acc _
    have : IsFiniteMeasure μ := hl μ (List.mem_cons_self)
    rw [List.foldl_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), moment_mconv,
      List.map_cons, List.prod_cons, mul_assoc]

theorem moment_measureProduct' [MeasurableMul₂ G] (l : List (Measure G))
    (hl : ∀ μ ∈ l, IsProbabilityMeasure μ) :
    moment (measureProduct l) ρ = (l.map (fun μ => moment μ ρ)).prod := by
  unfold measureProduct
  rw [moment_foldl ρ l (fun μ hμ => by have := hl μ hμ; infer_instance), moment_dirac_one, one_mul]

theorem moment_mul_P (ν : Measure G) [IsProbabilityMeasure ν] :
    moment ν ρ * invariantProjector ρ = invariantProjector ρ := by
  rw [moment_mul_right]; simp_rw [mul_P]; simp

theorem P_mul_moment (ν : Measure G) [IsProbabilityMeasure ν] :
    invariantProjector ρ * moment ν ρ = invariantProjector ρ := by
  rw [moment_mul_left]; simp_rw [P_mul]; simp

theorem sub_P_pow (ν : Measure G) [IsProbabilityMeasure ν] (k : ℕ) (hk : 1 ≤ k) :
    (moment ν ρ - invariantProjector ρ) ^ k = moment ν ρ ^ k - invariantProjector ρ := by
  have hMP : ∀ j : ℕ, moment ν ρ ^ j * invariantProjector ρ = invariantProjector ρ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, moment_mul_P, ih]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hMP, P_mul_moment, P_mul_P]
    abel

theorem moment_replicate [MeasurableMul₂ G] (ν : Measure G) [IsProbabilityMeasure ν] (k : ℕ) :
    moment (measureProduct (List.replicate k ν)) ρ = moment ν ρ ^ k := by
  rw [moment_measureProduct' ρ _ (fun μ hμ => by rw [List.eq_of_mem_replicate hμ]; infer_instance),
    List.map_replicate, List.prod_replicate]

theorem opNorm_pow_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : 1 ≤ k) :
    opNorm (A ^ k) ≤ opNorm A ^ k := by
  unfold opNorm
  rw [map_pow]
  exact norm_pow_le' _ hk

theorem moment_convolution' [MeasurableMul₂ G] (ν ν₁ ν₂ : Measure G) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (k : ℕ) (hk : 1 ≤ k) :
    moment (ν₁.mconv ν₂) ρ = moment ν₁ ρ * moment ν₂ ρ ∧
    (moment ν ρ - invariantProjector ρ)^k =
      moment (measureProduct (List.replicate k ν)) ρ - invariantProjector ρ ∧
    essentialNorm (measureProduct (List.replicate k ν)) ρ ≤ essentialNorm ν ρ ^ k := by
  have h2 : (moment ν ρ - invariantProjector ρ)^k =
      moment (measureProduct (List.replicate k ν)) ρ - invariantProjector ρ := by
    rw [moment_replicate, sub_P_pow ρ ν k hk]
  refine ⟨moment_mconv ρ ν₁ ν₂, h2, ?_⟩
  unfold essentialNorm
  rw [← h2]
  exact opNorm_pow_le _ k hk

end Haar2

end ConstGapCircuits.FNDLib

open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.DSC
open Matrix

section Alg
variable {d : ℕ}

def A0 : Matrix (Fin 3) (Fin 3) ℂ := !![2/3, -1/3, -1/3; -1/3, 2/3, -1/3; -1/3, -1/3, 2/3]
def A3 : Matrix (Fin 3) (Fin 3) ℂ := !![1/3, 1/3, 1/3; 1/3, 1/3, 1/3; 1/3, 1/3, 1/3]

lemma A0A0 : A0 * A0 = A0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
lemma A0A3 : A0 * A3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
lemma A3A0 : A3 * A0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
lemma A3A3 : A3 * A3 = A3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

def Phi (u w : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℂ :=
  Matrix.kroneckerMap (· * ·) A0 u + Matrix.kroneckerMap (· * ·) A3 w

lemma Phi_mul (u w u' w' : Matrix (Fin d) (Fin d) ℂ) : Phi u w * Phi u' w' = Phi (u * u') (w * w') := by
  simp only [Phi, add_mul, mul_add]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, A0A0, A0A3, A3A0, A3A3, Matrix.zero_kronecker, Matrix.zero_kronecker,
    add_zero, zero_add]

lemma Phi_sub (u w u' w' : Matrix (Fin d) (Fin d) ℂ) : Phi u w - Phi u' w' = Phi (u - u') (w - w') := by
  ext a b; simp only [Phi, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring

lemma Phi_nsmul (k : ℕ) (u w : Matrix (Fin d) (Fin d) ℂ) : k • Phi u w = Phi (k • u) (k • w) := by
  ext a b
  simp only [Phi, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  simp only [nsmul_eq_mul]; ring

lemma Phi_zero : Phi (0 : Matrix (Fin d) (Fin d) ℂ) 0 = 0 := by simp [Phi]

lemma Phi_pow (u w : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) : Phi u w ^ (k + 1) = Phi (u ^ (k + 1)) (w ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Phi_mul, ← pow_succ, ← pow_succ]

def mq {A : Type} [Ring A] (z : A) : A := 2 • z ^ 4 - 11 • z ^ 3 + 18 • z ^ 2 - 9 • z

lemma Phi_mq (u w : Matrix (Fin d) (Fin d) ℂ) : mq (Phi u w) = Phi (mq u) (mq w) := by
  unfold mq
  have e4 : Phi u w ^ 4 = Phi (u ^ 4) (w ^ 4) := Phi_pow u w 3
  have e3 : Phi u w ^ 3 = Phi (u ^ 3) (w ^ 3) := Phi_pow u w 2
  have e2 : Phi u w ^ 2 = Phi (u ^ 2) (w ^ 2) := Phi_pow u w 1
  rw [e4, e3, e2, Phi_nsmul, Phi_nsmul, Phi_nsmul, Phi_nsmul]
  ext a b
  simp only [Phi, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring

lemma corner_pow (E z : Matrix (Fin d) (Fin d) ℂ) (hE : E * E = E) (hc : Commute E z) (k : ℕ) :
    (E * z) ^ (k + 1) = E * z ^ (k + 1) := by
  rw [hc.mul_pow]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hE]

lemma corner_mq (E z : Matrix (Fin d) (Fin d) ℂ) (hE : E * E = E) (hc : Commute E z) :
    mq (E * z) = E * mq z := by
  unfold mq
  have h4 := corner_pow E z hE hc 3
  have h3 := corner_pow E z hE hc 2
  have h2 := corner_pow E z hE hc 1
  simp only [Nat.reduceAdd] at h4 h3 h2
  rw [h4, h3, h2]
  noncomm_ring

lemma mq_one_sub (T : Matrix (Fin d) (Fin d) ℂ) :
    mq (1 - T) = (T + 2) * (2 • T ^ 3 - T ^ 2 - T) := by
  unfold mq; noncomm_ring

lemma mq_one_add (T : Matrix (Fin d) (Fin d) ℂ) :
    mq (1 + 2 • T) = (4 • (4 • T - 1)) * (2 • T ^ 3 - T ^ 2 - T) := by
  unfold mq; noncomm_ring

def Bm (W : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin 3 × Fin d) ℂ := Matrix.of fun r c => (W c.1 * E) r c.2

lemma Bm_mul_conj (W : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin d) ℂ) :
    Bm W E * (Bm W E)ᴴ = ∑ i, (W i * E) * (W i * E)ᴴ := by
  ext r s
  simp only [Bm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

lemma conj_mul_Bm (W : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin d) ℂ) :
    (Bm W E)ᴴ * Bm W E = Matrix.of fun a b => ((W a.1 * E)ᴴ * (W b.1 * E)) a.2 b.2 := by
  ext a b
  simp only [Bm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

lemma gram_pow {m : Type} [Fintype m] [DecidableEq m] (B : Matrix (Fin d) m ℂ) (k : ℕ) :
    (B * Bᴴ) ^ (k + 1) = B * (Bᴴ * B) ^ k * Bᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

lemma gram_mq {m : Type} [Fintype m] [DecidableEq m] (B : Matrix (Fin d) m ℂ) :
    (B * Bᴴ) * mq (B * Bᴴ) = B * mq (Bᴴ * B) * Bᴴ := by
  unfold mq
  have e : ∀ k : ℕ, (B * Bᴴ) * (B * Bᴴ) ^ k = B * (Bᴴ * B) ^ k * Bᴴ := by
    intro k; rw [← pow_succ', gram_pow]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, e]
  rw [show (B * Bᴴ) * (B * Bᴴ) = B * (Bᴴ * B) * Bᴴ by simp only [Matrix.mul_assoc]]

lemma ofNat_mul_eq_smul (k : ℕ) [k.AtLeastTwo] (A : Matrix (Fin d) (Fin d) ℂ) :
    (OfNat.ofNat k : Matrix (Fin d) (Fin d) ℂ) * A = (OfNat.ofNat k : ℂ) • A := by
  rw [ofNat_smul_eq_nsmul ℂ k A, nsmul_eq_mul, Nat.cast_ofNat]

lemma final_psd (Q : Matrix (Fin d) (Fin d) ℂ) (hQh : Qᴴ = Q) (hm : Q * mq Q = 0) :
    ((3 - Q) ^ 2 - ((3 / 2 : ℝ) : ℂ) • (3 - Q)).PosSemidef := by
  have hM : mq Q = 0 := by
    set M := mq Q with hMdef
    have hMh : Mᴴ = M := by
      simp only [hMdef, mq, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_nsmul,
        Matrix.conjTranspose_pow, hQh]
    have hMM : M * M = 0 := by
      have hfac : M = (2 • Q ^ 3 - 11 • Q ^ 2 + 18 • Q - 9 • 1) * Q := by
        simp only [hMdef, mq, Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, ← pow_succ, ← sq]
      have : M * M = (2 • Q ^ 3 - 11 • Q ^ 2 + 18 • Q - 9 • 1) * (Q * M) := by
        nth_rewrite 1 [hfac]
        rw [Matrix.mul_assoc]
      rw [this, hm, mul_zero]
    have : Mᴴ * M = 0 := by rw [hMh, hMM]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp this
  have hmq' : mq Q = 2 * Q ^ 4 - 11 * Q ^ 3 + 18 * Q ^ 2 - 9 * Q := by
    simp only [mq, nsmul_eq_mul, Nat.cast_ofNat]
  have hp : (36 : Polynomial ℂ) * (3 - Polynomial.X) ^ 2 - 54 * (3 - Polynomial.X) =
      2 * (((Polynomial.X - 1) * (2 * Polynomial.X - 3) * (Polynomial.X - 3)) *
        ((Polynomial.X - 1) * (2 * Polynomial.X - 3) * (Polynomial.X - 3))) +
      9 * ((Polynomial.X * (2 * Polynomial.X - 3) * (Polynomial.X - 3)) *
        (Polynomial.X * (2 * Polynomial.X - 3) * (Polynomial.X - 3))) +
      (85 * Polynomial.X - 22 * Polynomial.X ^ 2 - 54) *
        (2 * Polynomial.X ^ 4 - 11 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 - 9 * Polynomial.X) := by
    ring
  have hpQ := congrArg (Polynomial.aeval Q) hp
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one] at hpQ
  rw [← hmq', hM, mul_zero, add_zero] at hpQ
  set u0 := (Q - 1) * (2 * Q - 3) * (Q - 3) with hu0
  set u1 := Q * (2 * Q - 3) * (Q - 3) with hu1
  have hu0h : u0ᴴ = u0 := by
    have h := congrArg (Polynomial.aeval Q)
      (show ((Polynomial.X : Polynomial ℂ) - 3) * (Polynomial.X * 2 - 3) * (Polynomial.X - 1) =
        (Polynomial.X - 1) * (2 * Polynomial.X - 3) * (Polynomial.X - 3) by ring)
    simp only [map_mul, map_sub, map_ofNat, Polynomial.aeval_X, map_one] at h
    simp only [hu0, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_ofNat, hQh]
    simpa only [Matrix.mul_assoc] using h
  have hu1h : u1ᴴ = u1 := by
    have h := congrArg (Polynomial.aeval Q)
      (show ((Polynomial.X : Polynomial ℂ) - 3) * (Polynomial.X * 2 - 3) * Polynomial.X =
        Polynomial.X * (2 * Polynomial.X - 3) * (Polynomial.X - 3) by ring)
    simp only [map_mul, map_sub, map_ofNat, Polynomial.aeval_X, map_one] at h
    simp only [hu1, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_ofNat, hQh]
    simpa only [Matrix.mul_assoc] using h
  have h54 : (36 : ℂ) * ((3 / 2 : ℝ) : ℂ) = 54 := by push_cast; norm_num
  have key : (36 : ℂ) • ((3 - Q) ^ 2 - ((3 / 2 : ℝ) : ℂ) • (3 - Q)) =
      (2 : ℂ) • (u0ᴴ * u0) + (9 : ℂ) • (u1ᴴ * u1) := by
    rw [smul_sub, smul_smul, h54, ← ofNat_mul_eq_smul, ← ofNat_mul_eq_smul, hpQ, hu0h, hu1h,
      ofNat_mul_eq_smul, ofNat_mul_eq_smul]
  have hY : ((2 : ℂ) • (u0ᴴ * u0) + (9 : ℂ) • (u1ᴴ * u1)).PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self u0).smul (by norm_num)).add
      ((Matrix.posSemidef_conjTranspose_mul_self u1).smul (by norm_num))
  have e3 : ((3 - Q) ^ 2 - ((3 / 2 : ℝ) : ℂ) • (3 - Q)) =
      (36 : ℂ)⁻¹ • ((2 : ℂ) • (u0ᴴ * u0) + (9 : ℂ) • (u1ᴴ * u1)) := by
    rw [← key, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [e3]
  refine hY.smul ?_
  rw [show ((36 : ℂ)⁻¹) = (((36 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.zero_le_real.mpr (by norm_num)

theorem hecke_psd (E V F : Matrix (Fin d) (Fin d) ℂ) (hE : E * E = E) (hEh : Eᴴ = E)
    (hV : Vᴴ * V = 1)
    (hT1 : E * Vᴴ * E = E * V * E) (hT2 : E * (V * V) * E = E * V * E)
    (hTT : (E * V * E) * (E * V * E) = (8 : ℂ)⁻¹ • (4 • (E * V * E) + 2 • E + 2 • F))
    (hTF : (E * V * E) * F = E * V * E) :
    let S := (1 - E) + (1 - V * E * Vᴴ) + (1 - (V * V) * E * (V * V)ᴴ)
    (S ^ 2 - ((3 / 2 : ℝ) : ℂ) • S).PosSemidef := by
  intro S
  set T := E * V * E with hTdef
  have hET : E * T = T := by rw [hTdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE]
  have hTE : T * E = T := by rw [hTdef, Matrix.mul_assoc, hE]
  have hTh : Tᴴ = T := by
    rw [hTdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEh, ← Matrix.mul_assoc, hT1]
  have hcub : 2 • T ^ 3 - T ^ 2 - T = 0 := by
    have h3 : T ^ 3 = T * (T * T) := by rw [pow_succ', pow_two]
    have h3' : T * (T * T) = (8 : ℂ)⁻¹ • (4 • (T * T) + 4 • T) := by
      conv_lhs => rw [hTT]
      simp only [Matrix.mul_smul, Matrix.mul_add, mul_smul_comm, hTE, hTF]
      module
    rw [h3, h3', pow_two]
    module
  let W : Fin 3 → Matrix (Fin d) (Fin d) ℂ := ![1, V, V * V]
  have hW : ∀ i j, (W i * E)ᴴ * (W j * E) = if i = j then E else T := by
    have hVV : (V * V)ᴴ * (V * V) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V V, hV, Matrix.one_mul, hV]
    have hc : ∀ X : Matrix (Fin d) (Fin d) ℂ, Vᴴ * (V * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    have e1 : E * (V * E) = T := by rw [hTdef, Matrix.mul_assoc]
    have e2 : E * (Vᴴ * E) = T := by rw [← Matrix.mul_assoc, hT1]
    have e3 : E * (V * (V * E)) = T := by rw [← Matrix.mul_assoc V V E, ← Matrix.mul_assoc, hT2]
    have e4 : E * (Vᴴ * (Vᴴ * E)) = T := by
      rw [← hTh, ← e3]; simp only [Matrix.conjTranspose_mul, hEh, Matrix.mul_assoc]
    have hEE : ∀ X : Matrix (Fin d) (Fin d) ℂ, E * (E * X) = E * X := fun X => by
      rw [← Matrix.mul_assoc, hE]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.conjTranspose_mul, hEh, Matrix.mul_assoc, hc, e1, e2, e3, e4, hE, hEE]
  let B := Bm W E
  have hQ : B * Bᴴ = E + V * E * Vᴴ + (V * V) * E * (V * V)ᴴ := by
    rw [Bm_mul_conj, Fin.sum_univ_three]
    simp only [W, Matrix.conjTranspose_mul, hEh, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.mul_assoc, hE]
    simp only [← Matrix.mul_assoc, hE]
  have hG : Bᴴ * B = Phi (E - T) (E + 2 • T) := by
    rw [conj_mul_Bm]
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.of_apply, hW]
    simp only [two_nsmul]
    fin_cases i <;> fin_cases j <;>
      simp [Phi, A0, A3, Matrix.kroneckerMap_apply] <;> ring
  have hcomm : Commute E T := hET.trans hTE.symm
  have hx : mq (E - T) = 0 := by
    have : E - T = E * (1 - T) := by rw [Matrix.mul_sub, Matrix.mul_one, hET]
    rw [this, corner_mq E _ hE ((Commute.one_right E).sub_right hcomm), mq_one_sub, hcub,
      Matrix.mul_zero, Matrix.mul_zero]
  have hy : mq (E + 2 • T) = 0 := by
    have : E + 2 • T = E * (1 + 2 • T) := by rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm, hET]
    rw [this, corner_mq E _ hE ((Commute.one_right E).add_right (hcomm.smul_right 2)), mq_one_add, hcub,
      Matrix.mul_zero, Matrix.mul_zero]
  have hQm : (B * Bᴴ) * mq (B * Bᴴ) = 0 := by
    rw [gram_mq, hG, Phi_mq, hx, hy, Phi_zero, Matrix.mul_zero, Matrix.zero_mul]
  rw [hQ] at hQm
  have hS : S = 3 - (E + V * E * Vᴴ + (V * V) * E * (V * V)ᴴ) := by
    simp only [S]
    rw [show (3 : Matrix (Fin d) (Fin d) ℂ) = 1 + 1 + 1 by norm_num]
    abel
  rw [hS]
  apply final_psd _ _ hQm
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hEh,
    Matrix.mul_assoc]

end Alg

end ConstGapCircuits.DSC

end

open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.DSC
open Matrix ConstGapCircuits ConstGapCircuits.CG ConstGapCircuits.PAULib

section Quat
variable {n : ℕ}

def qm (α β γ : Mat n) (x0 x1 x2 x3 : ℂ) : Mat n := x0 • (1 : Mat n) + x1 • α + x2 • β + x3 • γ

lemma qm_mul (α β γ : Mat n) (haa : α * α = -1) (hbb : β * β = -1) (hab : α * β = γ)
    (hba : β * α = -γ) (x0 x1 x2 x3 y0 y1 y2 y3 : ℂ) :
    qm α β γ x0 x1 x2 x3 * qm α β γ y0 y1 y2 y3 =
      qm α β γ (x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3) (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2)
        (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) := by
  have hag : α * γ = -β := by
    rw [← hab, ← Matrix.mul_assoc, haa, Matrix.neg_mul, Matrix.one_mul]
  have hga : γ * α = β := by
    rw [← hab, Matrix.mul_assoc, hba, Matrix.mul_neg, hag, neg_neg]
  have hbg : β * γ = α := by
    rw [← hab, ← Matrix.mul_assoc, hba, Matrix.neg_mul, ← hab, Matrix.mul_assoc, hbb, Matrix.mul_neg,
      Matrix.mul_one, neg_neg]
  have hgb : γ * β = -α := by
    rw [← hab, Matrix.mul_assoc, hbb, Matrix.mul_neg, Matrix.mul_one]
  have hgg : γ * γ = -1 := by
    rw [← hab, Matrix.mul_assoc, ← Matrix.mul_assoc β, hba, Matrix.neg_mul, Matrix.mul_neg, hgb,
      Matrix.mul_neg, neg_neg, haa]
  simp only [qm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, haa, hbb, hab, hba, hag, hga, hbg, hgb, hgg, smul_neg, smul_smul]
  module

lemma qm_congr (α β γ : Mat n) {x0 x1 x2 x3 y0 y1 y2 y3 : ℂ} (h0 : x0 = y0) (h1 : x1 = y1)
    (h2 : x2 = y2) (h3 : x3 = y3) : qm α β γ x0 x1 x2 x3 = qm α β γ y0 y1 y2 y3 := by
  rw [h0, h1, h2, h3]

lemma qm_one (α β γ : Mat n) : qm α β γ 1 0 0 0 = 1 := by simp [qm]

end Quat

section Cl
variable {n : ℕ}

def cv (x : Cl n) : Mat n := ((x : SU n) : Mat n)

lemma cv_mul (x y : Cl n) : cv (x * y) = cv x * cv y := rfl
lemma cv_one : cv (1 : Cl n) = 1 := rfl
lemma cl_ext {x y : Cl n} (h : cv x = cv y) : x = y := Subtype.ext (Subtype.ext h)
lemma cv_pow (x : Cl n) (k : ℕ) : cv (x ^ k) = cv x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, cv_mul, ih, pow_succ]
lemma cv_inv_eq (x : Cl n) (X : Mat n) (h : cv x * X = 1) : cv x⁻¹ = X := by
  calc cv x⁻¹ = cv x⁻¹ * (cv x * X) := by rw [h, Matrix.mul_one]
    _ = X := by rw [← Matrix.mul_assoc, ← cv_mul, inv_mul_cancel, cv_one, Matrix.one_mul]

end Cl

section Rep
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : UnitaryRep G)

def R (x : G) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)

lemma R_mul (x y : G) : R ρ (x * y) = R ρ x * R ρ y := (FNDLib.rep_mul ρ x y).symm
lemma R_one : R ρ 1 = 1 := FNDLib.rep_one ρ
lemma R_conj (x : G) : (R ρ x)ᴴ = R ρ x⁻¹ := by
  rw [← Matrix.star_eq_conjTranspose]; exact FNDLib.rep_star ρ x
lemma R_conj_mul (x : G) : (R ρ x)ᴴ * R ρ x = 1 := by
  rw [R_conj, ← R_mul, inv_mul_cancel, R_one]
lemma R_mul_conj (x : G) : R ρ x * (R ρ x)ᴴ = 1 := by
  rw [R_conj, ← R_mul, mul_inv_cancel, R_one]
lemma R_pow (x : G) (k : ℕ) : R ρ (x ^ k) = R ρ x ^ k := by
  induction k with
  | zero => simp [R_one]
  | succ k ih => rw [pow_succ, R_mul, ih, pow_succ]

end Rep

section Avg
variable {d : ℕ}

def Eavg (u : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (8 : ℂ)⁻¹ • ∑ m ∈ Finset.range 8, u ^ m

lemma mat_ext_mulVec {A B : Matrix (Fin d) (Fin d) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this

lemma Eavg_mul (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) : Eavg u * u = Eavg u := by
  unfold Eavg
  rw [smul_mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [← pow_succ]
  have h := Finset.sum_range_succ' (fun i => u ^ i) 8
  rw [Finset.sum_range_succ, h8, pow_zero] at h
  exact (add_right_cancel h).symm

lemma Eavg_mul_pow (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) (m : ℕ) : Eavg u * u ^ m = Eavg u := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Eavg_mul u h8]

lemma mul_Eavg (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) : u * Eavg u = Eavg u := by
  unfold Eavg
  rw [mul_smul_comm]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [← pow_succ']
  have h := Finset.sum_range_succ' (fun i => u ^ i) 8
  rw [Finset.sum_range_succ, h8, pow_zero] at h
  exact (add_right_cancel h).symm

lemma Eavg_idem (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) : Eavg u * Eavg u = Eavg u := by
  conv_lhs => arg 2; unfold Eavg
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [Eavg_mul_pow u h8, Finset.sum_const, Finset.card_range]
  rw [smul_comm]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

lemma Eavg_herm (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) (hu : u * uᴴ = 1) :
    (Eavg u)ᴴ = Eavg u := by
  have h1 : Eavg u * uᴴ = Eavg u := by
    conv_lhs => rw [← Eavg_mul u h8]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have h2 : ∀ m : ℕ, Eavg u * (uᴴ) ^ m = Eavg u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, h1]
  have h3 : Eavg u * (Eavg u)ᴴ = Eavg u := by
    have : (Eavg u)ᴴ = (8 : ℂ)⁻¹ • ∑ m ∈ Finset.range 8, (uᴴ) ^ m := by
      unfold Eavg
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
      simp only [Matrix.conjTranspose_pow]
      congr 1
      simp
    rw [this, mul_smul_comm, Finset.mul_sum]
    simp only [h2, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  calc (Eavg u)ᴴ = (Eavg u * (Eavg u)ᴴ)ᴴ := by rw [h3]
    _ = Eavg u * (Eavg u)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = Eavg u := h3

lemma Eavg_fix (u : Matrix (Fin d) (Fin d) ℂ) (h8 : u ^ 8 = 1) (v : Fin d → ℂ) :
    Eavg u *ᵥ v = v ↔ u *ᵥ v = v := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, mul_Eavg u h8]
  · intro h
    have hm : ∀ m : ℕ, u ^ m *ᵥ v = v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]
    unfold Eavg
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [hm, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num

lemma Eavg_conj (u V : Matrix (Fin d) (Fin d) ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) :
    V * Eavg u * Vᴴ = Eavg (V * u * Vᴴ) := by
  have hp : ∀ m : ℕ, (V * u * Vᴴ) ^ m = V * u ^ m * Vᴴ := by
    intro m
    induction m with
    | zero => simp [h2]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, h1, Matrix.one_mul]
  unfold Eavg
  simp only [hp, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]

lemma Eavg_comm (u X : Matrix (Fin d) (Fin d) ℂ) (h : Commute X u) : X * Eavg u = Eavg u * X := by
  have : Commute X (Eavg u) := by
    unfold Eavg
    exact (Commute.sum_right _ _ _ fun m _ => h.pow_right m).smul_right _
  exact this.eq

end Avg

end ConstGapCircuits.DSC

end

open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.DSC
open Matrix ConstGapCircuits ConstGapCircuits.CG ConstGapCircuits.PAULib

section Main
variable {n : ℕ}

lemma s_sq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith
  rw [this]; push_cast; ring

lemma rot_pos (x : Fin n → Fin 4) : rotation x (Real.pi / 4) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Mat n) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (Complex.I • pauli x) := by
  simp only [rotation, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_smul]
  rw [mul_comm Complex.I]

lemma rot_neg (x : Fin n → Fin 4) : rotation x (-(Real.pi / 4)) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Mat n) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (Complex.I • pauli x) := by
  simp only [rotation, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast; ring

lemma rot8 (x : Fin n → Fin 4) (a' : Cl n) (h : cv a' = rotation x (Real.pi / 4)) : a' ^ 8 = 1 := by
  apply cl_ext
  rw [cv_pow, h, ← rotation_natmul, cv_one,
    show ((8 : ℕ) : ℝ) * (Real.pi / 4) = 2 * Real.pi by push_cast; ring]
  simp [rotation]

lemma not_anti_zero (q : Fin n → Fin 4) : ¬ anti (0 : Fin n → Fin 4) q := by
  unfold anti
  simp [letterAnti]

lemma pmul_ne_zero' {p q : Fin n → Fin 4} (h : anti p q) : pmul p q ≠ 0 := by
  intro h0
  have hpq : p = q := by
    funext i
    have := congrFun h0 i
    simp only [pmul, Pi.zero_apply] at this
    revert this
    generalize p i = a
    generalize q i = b
    fin_cases a <;> fin_cases b <;> decide
  subst hpq
  unfold anti at h
  have : (Finset.univ.filter fun i => letterAnti (p i) (p i) = true) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    generalize p i = a; fin_cases a <;> decide
  rw [this] at h
  simp at h

end Main

section Elems
variable {n : ℕ}

def sc : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
lemma sc_sq : sc * sc = 1 / 2 := s_sq

def QM (p q : Fin n → Fin 4) (x0 x1 x2 x3 : ℂ) : Mat n :=
  qm (Complex.I • pauli p) (Complex.I • pauli q) ((Complex.I • pauli p) * (Complex.I • pauli q)) x0 x1 x2 x3

lemma QM_mul (p q : Fin n → Fin 4) (hpq : anti p q) (x0 x1 x2 x3 y0 y1 y2 y3 : ℂ) :
    QM p q x0 x1 x2 x3 * QM p q y0 y1 y2 y3 =
      QM p q (x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3) (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2)
        (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) := by
  have hsq : ∀ x : Fin n → Fin 4, (Complex.I • pauli x) * (Complex.I • pauli x) = -1 := by
    intro x
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_sq, Complex.I_mul_I, neg_one_smul]
  apply qm_mul _ _ _ (hsq p) (hsq q) rfl
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauli_anti p q hpq, smul_neg, neg_neg]

lemma QM_congr (p q : Fin n → Fin 4) {x0 x1 x2 x3 y0 y1 y2 y3 : ℂ} (h0 : x0 = y0) (h1 : x1 = y1)
    (h2 : x2 = y2) (h3 : x3 = y3) : QM p q x0 x1 x2 x3 = QM p q y0 y1 y2 y3 := by
  rw [h0, h1, h2, h3]

lemma QM_one (p q : Fin n → Fin 4) : QM p q 1 0 0 0 = 1 := qm_one _ _ _

def ea (p : Fin n → Fin 4) (hp : p ≠ 0) : Cl n := ⟨rotSU p hp (Real.pi / 4), rotSU_mem_clifford p hp⟩

lemma ea_rot (p : Fin n → Fin 4) (hp : p ≠ 0) : cv (ea p hp) = rotation p (Real.pi / 4) := rfl

lemma cv_a (p q : Fin n → Fin 4) (hp : p ≠ 0) : cv (ea p hp) = QM p q sc sc 0 0 := by
  rw [ea_rot, rot_pos]; simp [QM, qm, sc]

lemma cv_b (p q : Fin n → Fin 4) (hq : q ≠ 0) : cv (ea q hq) = QM p q sc 0 sc 0 := by
  rw [ea_rot, rot_pos]; simp [QM, qm, sc]

section W
variable (p q : Fin n → Fin 4) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : anti p q)
include hpq

lemma cv_a2 : cv (ea p hp ^ 2) = QM p q 0 1 0 0 := by
  rw [pow_two, cv_mul, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_a3 : cv (ea p hp ^ 3) = QM p q (-sc) sc 0 0 := by
  rw [pow_succ, cv_mul, cv_a2 p q hp hpq, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_a4 : cv (ea p hp ^ 4) = QM p q (-1) 0 0 0 := by
  rw [pow_succ, cv_mul, cv_a3 p q hp hpq, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_a5 : cv (ea p hp ^ 5) = QM p q (-sc) (-sc) 0 0 := by
  rw [pow_succ, cv_mul, cv_a4 p q hp hpq, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_a6 : cv (ea p hp ^ 6) = QM p q 0 (-1) 0 0 := by
  rw [pow_succ, cv_mul, cv_a5 p q hp hpq, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_a7 : cv (ea p hp ^ 7) = QM p q sc (-sc) 0 0 := by
  rw [pow_succ, cv_mul, cv_a6 p q hp hpq, cv_a p q hp, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_g : cv (ea p hp * ea q hq) = QM p q (1/2) (1/2) (1/2) (1/2) := by
  rw [cv_mul, cv_a p q hp, cv_b p q hq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_j : cv (ea q hq * ea q hq) = QM p q 0 0 1 0 := by
  rw [cv_mul, cv_b p q hq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_ginv : cv (ea p hp * ea q hq)⁻¹ = QM p q (1/2) (-1/2) (-1/2) (-1/2) := by
  apply cv_inv_eq
  rw [cv_g p q hp hq hpq, QM_mul p q hpq, ← QM_one p q]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma cv_c : cv (ea p hp * ea q hq * ea q hq * (ea p hp * ea q hq)⁻¹) = QM p q sc 0 0 sc := by
  rw [cv_mul, cv_mul, cv_g p q hp hq hpq, cv_b p q hq, cv_ginv p q hp hq hpq, QM_mul p q hpq,
    QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)

lemma idI1 : (ea p hp * ea q hq) * ea p hp * (ea p hp * ea q hq)⁻¹ = ea q hq := by
  apply cl_ext
  rw [cv_mul, cv_mul, cv_g p q hp hq hpq, cv_a p q hp, cv_ginv p q hp hq hpq, cv_b p q hq,
    QM_mul p q hpq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idI3 : (ea p hp * ea q hq)⁻¹ = ea p hp * (ea p hp * ea q hq) * ea p hp ^ 5 := by
  apply cl_ext
  rw [cv_mul, cv_mul, cv_g p q hp hq hpq, cv_a p q hp, cv_ginv p q hp hq hpq, cv_a5 p q hp hpq,
    QM_mul p q hpq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT0 : (ea p hp * ea q hq) * (ea p hp * ea q hq) = ea p hp * (ea p hp * ea q hq) * ea p hp := by
  apply cl_ext
  rw [cv_mul _ (ea p hp), cv_mul (ea p hp * ea q hq) (ea p hp * ea q hq), cv_mul (ea p hp) (ea p hp * ea q hq),
    cv_g p q hp hq hpq, cv_a p q hp, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT1 : (ea p hp * ea q hq) * ea p hp * (ea p hp * ea q hq) = ea p hp ^ 3 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp), cv_g p q hp hq hpq, cv_a p q hp,
    cv_a3 p q hp hpq, QM_mul p q hpq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT2 : (ea p hp * ea q hq) * ea p hp ^ 2 * (ea p hp * ea q hq) =
    ea p hp ^ 3 * (ea p hp * ea q hq) * ea p hp ^ 7 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 2), cv_mul _ (ea p hp ^ 7),
    cv_mul (ea p hp ^ 3) (ea p hp * ea q hq), cv_g p q hp hq hpq, cv_a2 p q hp hpq, cv_a3 p q hp hpq,
    cv_a7 p q hp hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT3 : (ea p hp * ea q hq) * ea p hp ^ 3 * (ea p hp * ea q hq) = (ea q hq * ea q hq) * ea p hp ^ 3 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 3), cv_mul (ea q hq * ea q hq),
    cv_g p q hp hq hpq, cv_a3 p q hp hpq, cv_j p q hq hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT4 : (ea p hp * ea q hq) * ea p hp ^ 4 * (ea p hp * ea q hq) =
    ea p hp * (ea p hp * ea q hq) * ea p hp ^ 5 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 4), cv_mul _ (ea p hp ^ 5),
    cv_mul (ea p hp) (ea p hp * ea q hq), cv_g p q hp hq hpq, cv_a4 p q hp hpq, cv_a p q hp,
    cv_a5 p q hp hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT5 : (ea p hp * ea q hq) * ea p hp ^ 5 * (ea p hp * ea q hq) = ea p hp ^ 7 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 5), cv_g p q hp hq hpq,
    cv_a5 p q hp hpq, cv_a7 p q hp hpq, QM_mul p q hpq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT6 : (ea p hp * ea q hq) * ea p hp ^ 6 * (ea p hp * ea q hq) =
    ea p hp ^ 3 * (ea p hp * ea q hq) * ea p hp ^ 3 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 6), cv_mul _ (ea p hp ^ 3),
    cv_mul (ea p hp ^ 3) (ea p hp * ea q hq), cv_g p q hp hq hpq, cv_a6 p q hp hpq, cv_a3 p q hp hpq,
    QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idT7 : (ea p hp * ea q hq) * ea p hp ^ 7 * (ea p hp * ea q hq) = (ea q hq * ea q hq) * ea p hp ^ 7 := by
  apply cl_ext
  rw [cv_mul _ (ea p hp * ea q hq), cv_mul (ea p hp * ea q hq) (ea p hp ^ 7), cv_mul (ea q hq * ea q hq),
    cv_g p q hp hq hpq, cv_a7 p q hp hpq, cv_j p q hq hpq, QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idI7 : (ea p hp * ea q hq) * (ea q hq * ea q hq) = ea p hp ^ 2 * (ea p hp * ea q hq) * ea p hp ^ 2 := by
  apply cl_ext
  rw [cv_mul (ea p hp * ea q hq) (ea q hq * ea q hq), cv_mul _ (ea p hp ^ 2),
    cv_mul (ea p hp ^ 2) (ea p hp * ea q hq), cv_g p q hp hq hpq, cv_j p q hq hpq, cv_a2 p q hp hpq,
    QM_mul p q hpq, QM_mul p q hpq, QM_mul p q hpq]
  apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)
lemma idI8 : ea p hp * (ea q hq * ea q hq) * ea p hp = ea q hq * ea q hq := by
  apply cl_ext
  rw [cv_mul _ (ea p hp), cv_mul (ea p hp) (ea q hq * ea q hq), cv_a p q hp, cv_j p q hq hpq,
    QM_mul p q hpq, QM_mul p q hpq]; apply QM_congr <;> (first | ring1 | linear_combination sc_sq | linear_combination (-1 : ℂ) * sc_sq | linear_combination (2 : ℂ) * sc_sq | linear_combination (-2 : ℂ) * sc_sq | linear_combination (1/2 : ℂ) * sc_sq | linear_combination (-1/2 : ℂ) * sc_sq)

end W
end Elems

section Proj
variable {n : ℕ}

lemma center_comm (U y : Cl n) (hU : (U : SU n) ∈ Subgroup.center (SU n)) : U * y = y * U :=
  Subtype.ext (Subgroup.mem_center_iff.mp hU (y : SU n)).symm

def Zc (n : ℕ) : ClosedSubgroup (Cl n) := closedGenerated {U : Cl n | (U : SU n) ∈ Subgroup.center (SU n)}

lemma R_def {G : Type} [Group G] [TopologicalSpace G] (ρ : UnitaryRep G) (x : G) :
    (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = R ρ x := rfl

lemma PC_fix (ρ : UnitaryRep (Cl n)) (v : Fin ρ.dim → ℂ) :
    subgroupProjector (Zc n) ρ *ᵥ v = v ↔
      ∀ U : Cl n, (U : SU n) ∈ Subgroup.center (SU n) → R ρ U *ᵥ v = v :=
  ((FNDLib.subgroupProjector_spec' ρ (Zc n)).2.2.2 v).trans (closedGenerated_fixed ρ _ v)

lemma PC_sand (ρ : UnitaryRep (Cl n)) (y : Cl n) :
    subgroupProjector (Zc n) ρ * R ρ y * subgroupProjector (Zc n) ρ = R ρ y * subgroupProjector (Zc n) ρ := by
  set PC := subgroupProjector (Zc n) ρ
  have hPCi := (FNDLib.subgroupProjector_spec' ρ (Zc n)).1
  apply mat_ext_mulVec
  intro v
  have hw : PC *ᵥ (PC *ᵥ v) = PC *ᵥ v := by rw [Matrix.mulVec_mulVec, hPCi]
  have hfix : PC *ᵥ (R ρ y *ᵥ (PC *ᵥ v)) = R ρ y *ᵥ (PC *ᵥ v) := by
    rw [PC_fix]
    intro U hU
    rw [Matrix.mulVec_mulVec, ← R_mul, center_comm U y hU, R_mul, ← Matrix.mulVec_mulVec]
    congr 1
    exact (PC_fix ρ _).mp hw U hU
  simp only [← Matrix.mulVec_mulVec]
  exact hfix

lemma PC_comm (ρ : UnitaryRep (Cl n)) (y : Cl n) :
    R ρ y * subgroupProjector (Zc n) ρ = subgroupProjector (Zc n) ρ * R ρ y := by
  have hPCh : (subgroupProjector (Zc n) ρ)ᴴ = subgroupProjector (Zc n) ρ :=
    (FNDLib.subgroupProjector_spec' ρ (Zc n)).2.1
  have h1 := PC_sand ρ y
  have h2 := congrArg Matrix.conjTranspose (PC_sand ρ y⁻¹)
  simp only [Matrix.conjTranspose_mul, hPCh, R_conj, inv_inv] at h2
  rw [← h1, Matrix.mul_assoc, h2]

lemma Pi_eq (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (Cl n)) (x : Fin n → Fin 4) (hx : x ≠ 0) (a' : Cl n)
    (h : cv a' = rotation x (Real.pi / 4) ∨ cv a'⁻¹ = rotation x (Real.pi / 4)) (h8 : a' ^ 8 = 1) :
    subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles x) ρ =
      subgroupProjector (Zc n) ρ * Eavg (R ρ a') := by
  set PC := subgroupProjector (Zc n) ρ
  obtain ⟨hPCi, hPCh, -, -⟩ := FNDLib.subgroupProjector_spec' ρ (Zc n)
  have h8' : R ρ a' ^ 8 = 1 := by rw [← R_pow, h8, R_one]
  have hu : R ρ a' * (R ρ a')ᴴ = 1 := R_mul_conj ρ a'
  have hcomm : PC * Eavg (R ρ a') = Eavg (R ρ a') * PC := Eavg_comm _ _ (PC_comm ρ a').symm
  obtain ⟨hPi, hPh, -, hPf⟩ :=
    FNDLib.subgroupProjector_spec' ρ (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles x)
  have hidem : PC * Eavg (R ρ a') * (PC * Eavg (R ρ a')) = PC * Eavg (R ρ a') := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Eavg (R ρ a')) PC, ← hcomm, Matrix.mul_assoc,
      Eavg_idem _ h8', ← Matrix.mul_assoc, hPCi]
  have hherm : (PC * Eavg (R ρ a')).IsHermitian := by
    show (PC * Eavg (R ρ a'))ᴴ = _
    rw [Matrix.conjTranspose_mul, Eavg_herm _ h8' hu, hPCh.eq, ← hcomm]
  apply FNDLib.proj_eq_of_fixed _ _ ⟨hPi, hPh⟩ ⟨hidem, hherm⟩
  intro v
  rw [hPf v, cliffordTheta_fixed' n hn ⟨x, hx⟩ ρ v]
  simp only [R_def]
  have key : (∀ U : Cl n, (((U : SU n) : Mat n) = rotation x (Real.pi / 4) ∨
      (U : SU n) ∈ Subgroup.center (SU n)) → R ρ U *ᵥ v = v) ↔ (R ρ a' *ᵥ v = v ∧ PC *ᵥ v = v) := by
    constructor
    · intro hU
      refine ⟨?_, (PC_fix ρ v).mpr fun U hc => hU U (Or.inr hc)⟩
      rcases h with h | h
      · exact hU a' (Or.inl h)
      · have h1 := hU a'⁻¹ (Or.inl h)
        calc R ρ a' *ᵥ v = R ρ a' *ᵥ (R ρ a'⁻¹ *ᵥ v) := by rw [h1]
          _ = v := by rw [Matrix.mulVec_mulVec, ← R_mul, mul_inv_cancel, R_one, Matrix.one_mulVec]
    · rintro ⟨h1, h2⟩ U (hU | hU)
      · rcases h with h | h
        · have : U = a' := cl_ext (hU.trans h.symm)
          rw [this]; exact h1
        · have : U = a'⁻¹ := cl_ext (hU.trans h.symm)
          rw [this]
          calc R ρ a'⁻¹ *ᵥ v = R ρ a'⁻¹ *ᵥ (R ρ a' *ᵥ v) := by rw [h1]
            _ = v := by rw [Matrix.mulVec_mulVec, ← R_mul, inv_mul_cancel, R_one, Matrix.one_mulVec]
      · exact (PC_fix ρ v).mp h2 U hU
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Matrix.mulVec_mulVec, (Eavg_fix _ h8' v).mpr h1, h2]
  · intro hv
    have h2 : PC *ᵥ v = v := by
      rw [← hv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPCi]
    have h3 : Eavg (R ρ a') *ᵥ v = v := by
      conv_lhs => rw [← hv]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, Eavg_idem _ h8', hv]
    exact ⟨(Eavg_fix _ h8' v).mp h3, h2⟩

end Proj

section Final
variable {n : ℕ}

lemma c_rot (p q : Fin n → Fin 4) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : anti p q) :
    cv (ea p hp * ea q hq * ea q hq * (ea p hp * ea q hq)⁻¹) = rotation (pmul p q) (Real.pi / 4) ∨
    cv (ea p hp * ea q hq * ea q hq * (ea p hp * ea q hq)⁻¹)⁻¹ = rotation (pmul p q) (Real.pi / 4) := by
  have hc := cv_c p q hp hq hpq
  have hγ : (Complex.I • pauli p) * (Complex.I • pauli q) = -(pauli p * pauli q) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hcexp : cv (ea p hp * ea q hq * ea q hq * (ea p hp * ea q hq)⁻¹) =
      sc • (1 : Mat n) - sc • (pauli p * pauli q) := by
    rw [hc]; simp only [QM, qm, hγ, zero_smul, add_zero, smul_neg, sub_eq_add_neg]
  obtain ⟨k, hk⟩ := pauli_mul_phase p q
  have hherm : ∀ x : Fin n → Fin 4, (pauli x)ᴴ = pauli x := fun x => (pauli_herm x).eq
  have hPQh : (pauli p * pauli q)ᴴ = -(pauli p * pauli q) := by
    rw [Matrix.conjTranspose_mul, hherm, hherm, pauli_anti p q hpq, neg_neg]
  have hne : pauli (pmul p q) ≠ 0 := by
    intro h0
    have := pauli_sq (pmul p q)
    rw [h0, Matrix.zero_mul] at this
    exact zero_ne_one this
  have hreal : ∀ z : ℂ, star z = z → pauli p * pauli q = z • pauli (pmul p q) → False := by
    intro z hz hPQ
    have h1 : (pauli p * pauli q)ᴴ = pauli p * pauli q := by
      rw [hPQ, Matrix.conjTranspose_smul, hherm, hz]
    have h2 : pauli p * pauli q = 0 := by
      have h3 : pauli p * pauli q = -(pauli p * pauli q) := h1.symm.trans hPQh
      have h4 : (2 : ℂ) • (pauli p * pauli q) = 0 := by
        rw [two_smul]; nth_rewrite 2 [h3]; rw [add_neg_cancel]
      exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
    rw [hPQ] at h2
    have hz0 : z ≠ 0 := by
      rintro rfl
      have := pauli_sq p
      have h5 : pauli p * pauli q * (pauli q * pauli p) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauli q), pauli_sq, Matrix.one_mul, pauli_sq]
      rw [hPQ, zero_smul, Matrix.zero_mul] at h5
      exact zero_ne_one h5
    exact hne ((smul_eq_zero.mp h2).resolve_left hz0)
  fin_cases k
  · exfalso; exact hreal 1 (by simp) (by simpa using hk)
  · right
    apply cv_inv_eq
    have hk' : pauli p * pauli q = Complex.I • pauli (pmul p q) := by simpa using hk
    rw [hcexp, hk', show sc • (1 : Mat n) - sc • (Complex.I • pauli (pmul p q)) =
      rotation (pmul p q) (-(Real.pi / 4)) by rw [rot_neg]; rfl, rotation_add, neg_add_cancel, rotation_zero]
  · exfalso; exact hreal (-1) (by simp) (by simpa [pow_two] using hk)
  · left
    have hk' : pauli p * pauli q = (-Complex.I) • pauli (pmul p q) := by
      simpa [pow_succ, pow_two] using hk
    rw [hcexp, hk', rot_pos]
    simp only [sc, smul_neg, neg_smul, sub_neg_eq_add]

lemma sum8 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.range 8, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

set_option maxHeartbeats 1000000 in
theorem dsc_main (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (Cl n)) (p q : Fin n → Fin 4) (hpq : anti p q) :
    let F : (Fin n → Fin 4) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := fun x =>
      1 - subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles x) ρ
    ((F p + F q + F (pmul p q)) ^ 2 - ((3 / 2 : ℝ) : ℂ) • (F p + F q + F (pmul p q))).PosSemidef := by
  intro F
  have hp : p ≠ 0 := by rintro rfl; exact not_anti_zero q hpq
  have hq : q ≠ 0 := by rintro rfl; exact not_anti_zero p (anti_symm p 0 hpq)
  have hr : pmul p q ≠ 0 := pmul_ne_zero' hpq
  have hb8 : ea q hq ^ 8 = 1 := rot8 q _ rfl
  have hc8 : (ea p hp * ea q hq * ea q hq * (ea p hp * ea q hq)⁻¹) ^ 8 = 1 := by
    rw [conj_pow, hb8, mul_one, mul_inv_cancel]
  have hjj : (ea q hq * ea q hq) * ea p hp * (ea q hq * ea q hq)⁻¹ = (ea p hp)⁻¹ := by
    calc (ea q hq * ea q hq) * ea p hp * (ea q hq * ea q hq)⁻¹
        = (ea p hp)⁻¹ * (ea p hp * (ea q hq * ea q hq) * ea p hp) * (ea q hq * ea q hq)⁻¹ := by group
      _ = (ea p hp)⁻¹ := by rw [idI8 p q hp hq hpq]; group
  have hj8 : ((ea q hq * ea q hq) * ea p hp * (ea q hq * ea q hq)⁻¹) ^ 8 = 1 := by
    rw [conj_pow, rot8 p _ rfl, mul_one, mul_inv_cancel]
  have hEp := Pi_eq n hn ρ p hp (ea p hp) (Or.inl rfl) (rot8 p _ rfl)
  have hEj := Pi_eq n hn ρ p hp ((ea q hq * ea q hq) * ea p hp * (ea q hq * ea q hq)⁻¹)
    (Or.inr (by rw [hjj, inv_inv]; rfl)) hj8
  have hEq := Pi_eq n hn ρ q hq (ea q hq) (Or.inl rfl) hb8
  have hEr := Pi_eq n hn ρ (pmul p q) hr _ (c_rot p q hp hq hpq) hc8
  obtain ⟨hEi, hEh, hEk, -⟩ :=
    FNDLib.subgroupProjector_spec' ρ (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p)
  obtain ⟨hPCi, hPCh, -, -⟩ := FNDLib.subgroupProjector_spec' ρ (Zc n)
  generalize hE : subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p) ρ = E
    at hEp hEj hEi hEh hEk
  generalize hPC : subgroupProjector (Zc n) ρ = PC at hEp hEj hEq hEr hPCi hPCh
  have hPCc : ∀ y : Cl n, R ρ y * PC = PC * R ρ y := fun y => hPC ▸ PC_comm ρ y
  have hconjG : ∀ (y x : Cl n), R ρ y * (PC * Eavg (R ρ x)) * (R ρ y)ᴴ = PC * Eavg (R ρ (y * x * y⁻¹)) := by
    intro y x
    rw [R_mul, R_mul, ← R_conj, ← Eavg_conj _ _ (R_conj_mul ρ y) (R_mul_conj ρ y), ← Matrix.mul_assoc _ PC,
      hPCc]
    simp only [Matrix.mul_assoc]
  have hEj' : E = R ρ (ea q hq * ea q hq) * E * (R ρ (ea q hq * ea q hq))ᴴ := by
    conv_lhs => rw [hEj]
    conv_rhs => rw [hEp]
    rw [hconjG]
  have hjE : E * R ρ (ea q hq * ea q hq) = R ρ (ea q hq * ea q hq) * E := by
    conv_lhs => rw [hEj']
    rw [Matrix.mul_assoc, R_conj_mul, Matrix.mul_one]
  generalize hV : R ρ (ea p hp * ea q hq) = V
  have hV1 : Vᴴ * V = 1 := hV ▸ R_conj_mul ρ _
  have hV2 : V * Vᴴ = 1 := hV ▸ R_mul_conj ρ _
  have hVc : ∀ x : Cl n, V * (PC * Eavg (R ρ x)) * Vᴴ =
      PC * Eavg (R ρ ((ea p hp * ea q hq) * x * (ea p hp * ea q hq)⁻¹)) := by
    intro x; rw [← hconjG, hV]
  have haK : ∀ m : ℕ, ea p hp ^ m ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p := by
    intro m
    apply Subgroup.pow_mem
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (Or.inl ⟨Real.pi / 4, pi4_mem_cliffordAngles, rfl⟩))
  have haK1 : ea p hp ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p := by
    simpa using haK 1
  have habsL : ∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p, R ρ k * E = E :=
    fun k hk => hEk k hk
  have habsR : ∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p, E * R ρ k = E := by
    intro k hk
    have h := congrArg Matrix.conjTranspose (hEk _ (Subgroup.inv_mem _ hk))
    rw [Matrix.conjTranspose_mul, hEh.eq, R_def, R_conj, inv_inv] at h
    exact h
  have hsand : ∀ k1 ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p,
      ∀ k2 ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p,
      ∀ h : Cl n, E * R ρ (k1 * h * k2) * E = E * R ρ h * E := by
    intro k1 hk1 k2 hk2 h
    rw [R_mul, R_mul]
    calc E * (R ρ k1 * R ρ h * R ρ k2) * E = (E * R ρ k1) * R ρ h * (R ρ k2 * E) := by
          simp only [Matrix.mul_assoc]
      _ = E * R ρ h * E := by rw [habsR k1 hk1, habsL k2 hk2]
  have hsand1 : ∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p, E * R ρ k * E = E := by
    intro k hk; rw [habsR k hk, hEi]
  have hsandL : ∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p,
      ∀ h : Cl n, E * R ρ (h * k) * E = E * R ρ h * E := by
    intro k hk h
    rw [R_mul, show E * (R ρ h * R ρ k) * E = E * R ρ h * (R ρ k * E) by simp only [Matrix.mul_assoc],
      habsL k hk]
  have hPiq : subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles q) ρ =
      V * E * Vᴴ := by
    rw [hEq, hEp, hVc, idI1 p q hp hq hpq]
  have hPir : subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles (pmul p q)) ρ =
      (V * V) * E * (V * V)ᴴ := by
    rw [hEr, ← hVc, ← hEq, hPiq, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hT1 : E * Vᴴ * E = E * V * E := by
    rw [← hV, R_conj, idI3 p q hp hq hpq, hsand _ haK1 _ (haK 5)]
  have hT2 : E * (V * V) * E = E * V * E := by
    rw [← hV, ← R_mul, idT0 p q hp hq hpq, hsand _ haK1 _ haK1]
  have hEPC : E * PC = E := by
    rw [hEp, Matrix.mul_assoc, ← Eavg_comm _ _ (hPCc _).symm, ← Matrix.mul_assoc, hPCi]
  have hterm : ∀ m : ℕ, E * V * R ρ (ea p hp) ^ m * V * E =
      E * R ρ ((ea p hp * ea q hq) * ea p hp ^ m * (ea p hp * ea q hq)) * E := by
    intro m
    rw [← R_pow, R_mul, R_mul, hV]
    simp only [Matrix.mul_assoc]
  have hTT : (E * V * E) * (E * V * E) =
      (8 : ℂ)⁻¹ • (4 • (E * V * E) + 2 • E + 2 • (E * R ρ (ea q hq * ea q hq) * E)) := by
    have e1 : (E * V * E) * (E * V * E) = E * V * Eavg (R ρ (ea p hp)) * V * E := by
      calc (E * V * E) * (E * V * E) = E * V * (E * E) * V * E := by simp only [Matrix.mul_assoc]
        _ = E * V * (PC * Eavg (R ρ (ea p hp))) * V * E := by rw [hEi, ← hEp]
        _ = E * (V * PC) * Eavg (R ρ (ea p hp)) * V * E := by simp only [Matrix.mul_assoc]
        _ = (E * PC) * V * Eavg (R ρ (ea p hp)) * V * E := by
          rw [← hV, hPCc]; simp only [Matrix.mul_assoc]
        _ = E * V * Eavg (R ρ (ea p hp)) * V * E := by rw [hEPC]
    rw [e1]
    unfold Eavg
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    congr 1
    rw [sum8, hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7, pow_zero, mul_one,
      pow_one]
    rw [idT0 p q hp hq hpq, idT1 p q hp hq hpq, idT2 p q hp hq hpq, idT3 p q hp hq hpq, idT4 p q hp hq hpq,
      idT5 p q hp hq hpq, idT6 p q hp hq hpq, idT7 p q hp hq hpq]
    rw [hsand _ haK1 _ haK1, hsand1 _ (haK 3), hsand _ (haK 3) _ (haK 7), hsandL _ (haK 3),
      hsand _ haK1 _ (haK 5), hsand1 _ (haK 7), hsand _ (haK 3) _ (haK 3), hsandL _ (haK 7), hV]
    abel
  have hTF : (E * V * E) * (E * R ρ (ea q hq * ea q hq) * E) = E * V * E := by
    have s1 : (E * V * E) * (E * R ρ (ea q hq * ea q hq) * E) = E * V * (E * R ρ (ea q hq * ea q hq)) * E := by
      rw [show (E * V * E) * (E * R ρ (ea q hq * ea q hq) * E) =
        E * V * (E * E) * R ρ (ea q hq * ea q hq) * E by simp only [Matrix.mul_assoc], hEi]
      simp only [Matrix.mul_assoc]
    have s2 : E * V * (E * R ρ (ea q hq * ea q hq)) * E = E * V * R ρ (ea q hq * ea q hq) * E := by
      rw [hjE, show E * V * (R ρ (ea q hq * ea q hq) * E) * E =
        E * V * R ρ (ea q hq * ea q hq) * (E * E) by simp only [Matrix.mul_assoc], hEi]
    have s3 : E * V * R ρ (ea q hq * ea q hq) * E = E * R ρ ((ea p hp * ea q hq) * (ea q hq * ea q hq)) * E := by
      rw [R_mul ρ (ea p hp * ea q hq) (ea q hq * ea q hq), hV]
      simp only [Matrix.mul_assoc]
    rw [s1, s2, s3, idI7 p q hp hq hpq, hsand _ (haK 2) _ (haK 2), hV]
  have key := hecke_psd E V (E * R ρ (ea q hq * ea q hq) * E) hEi hEh.eq hV1 hT1 hT2 hTT hTF
  simp only [F]
  rw [hE, hPiq, hPir]
  exact key

end Final

end ConstGapCircuits.DSC

end


open ConstGapCircuits

theorem solution (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (Cl n))
    (p q : Fin n → Fin 4) (hpq : CG.anti p q) :
    let F : (Fin n → Fin 4) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := fun x =>
      1 - subgroupProjector (thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles x) ρ
    ((F p + F q + F (CG.pmul p q)) ^ 2 - ((3 / 2 : ℝ) : ℂ) • (F p + F q + F (CG.pmul p q))).PosSemidef :=
  ConstGapCircuits.DSC.dsc_main n hn ρ p q hpq
