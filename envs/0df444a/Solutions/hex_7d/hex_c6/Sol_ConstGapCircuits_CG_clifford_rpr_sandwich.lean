-- Prove2me | solution 1 for ConstGapCircuits.CG.clifford_rpr_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:45:49.37588+00:00
-- url     : https://prove2.me/submissions/1ec8c70c-aa92-40b8-95df-781d98b9f689

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_55.hex_cd.Thm_ConstGapCircuits_CG_moment_average

open scoped ComplexOrder
namespace ConstGapCircuits.TRNLib
open ConstGapCircuits Matrix

def letterMul (a b : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b
def letterAnti (a b : Fin 4) : Bool := a ≠ 0 && b ≠ 0 && a ≠ b
def anti {n : ℕ} (p q : Fin n → Fin 4) : Prop :=
  Odd (Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card
def pmul {n : ℕ} (p q : Fin n → Fin 4) : Fin n → Fin 4 := fun i => letterMul (p i) (q i)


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

end ConstGapCircuits.TRNLib

namespace ConstGapCircuits.TRNLib
open ConstGapCircuits Matrix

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

end ConstGapCircuits.TRNLib

open scoped ComplexOrder
namespace ConstGapCircuits.TRNLib
open ConstGapCircuits Matrix

theorem letterMul_cancel (a b : Fin 4) : letterMul (letterMul a b) b = a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem letterAnti_mul (a b : Fin 4) : letterAnti (letterMul a b) b = letterAnti a b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem pmul_cancel {n : ℕ} (p q : Fin n → Fin 4) : pmul (pmul p q) q = p :=
  funext fun i => letterMul_cancel _ _

theorem anti_pmul {n : ℕ} (p q : Fin n → Fin 4) : anti (pmul p q) q ↔ anti p q := by
  unfold anti pmul; simp only [letterAnti_mul]

theorem anti_zero {n : ℕ} (q : Fin n → Fin 4) : ¬ anti 0 q := by
  unfold anti
  have : (Finset.univ.filter fun i => letterAnti ((0 : Fin n → Fin 4) i) (q i) = true) = ∅ := by
    ext i; simp [letterAnti]
  rw [this]; simp

theorem anti_of_unique {n : ℕ} (p q : Fin n → Fin 4) (a : Fin n)
    (h : ∀ i, letterAnti (p i) (q i) = true ↔ i = a) : anti p q := by
  unfold anti
  have : (Finset.univ.filter fun i => letterAnti (p i) (q i) = true) = {a} := by
    ext i; simp [h]
  rw [this]; simp

theorem suInv_val {n : ℕ} (V : SU n) : ((V⁻¹ : SU n) : Mat n) = star (V : Mat n) := by
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]

theorem su_mul_inv {n : ℕ} (V : SU n) : (V : Mat n) * ((V⁻¹ : SU n) : Mat n) = 1 := by
  rw [suInv_val]; exact (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

theorem su_inv_mul {n : ℕ} (V : SU n) : ((V⁻¹ : SU n) : Mat n) * (V : Mat n) = 1 := by
  rw [suInv_val]; exact (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

theorem phase_pm {n : ℕ} (k : ℕ) (P : Mat n) (hP : P.IsHermitian) (hP1 : P * P = 1)
    (hH : (Complex.I ^ k • P).IsHermitian) : Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 := by
  have h1 : (star (Complex.I ^ k) - Complex.I ^ k) • P = 0 := by
    have := hH.eq
    rw [Matrix.conjTranspose_smul, hP.eq] at this
    rw [sub_smul, this, sub_self]
  have h2 : (star (Complex.I ^ k) - Complex.I ^ k) • (1 : Mat n) = 0 := by
    rw [← hP1, ← Matrix.smul_mul, h1, zero_mul]
  have h3 : star (Complex.I ^ k) - Complex.I ^ k = 0 := by
    have := congrFun (congrFun h2 (fun _ => 0)) (fun _ => 0)
    simpa using this
  rw [Complex.I_pow_eq_pow_mod] at h3 ⊢
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 4)
  · left; simp
  · exfalso; norm_num [Complex.ext_iff] at h3
  · right; simp [pow_two]
  · exfalso; norm_num [pow_succ, Complex.ext_iff] at h3

def Rel {n : ℕ} (q s : Fin n → Fin 4) : Prop :=
  ∃ V : SU n, V ∈ clifford n ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    (V : Mat n) * pauli q * ((V⁻¹ : SU n) : Mat n) = ε • pauli s

theorem Rel_trans {n : ℕ} {q s t : Fin n → Fin 4} (h1 : Rel q s) (h2 : Rel s t) : Rel q t := by
  obtain ⟨V, hV, ε, hε, hVe⟩ := h1
  obtain ⟨W, hW, δ, hδ, hWe⟩ := h2
  refine ⟨W * V, (clifford n).mul_mem hW hV, ε * δ, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · rw [_root_.mul_inv_rev]
    simp only [Submonoid.coe_mul]
    calc (W : Mat n) * V * pauli q * (((V⁻¹ : SU n) : Mat n) * ((W⁻¹ : SU n) : Mat n))
        = (W : Mat n) * ((V : Mat n) * pauli q * ((V⁻¹ : SU n) : Mat n)) * ((W⁻¹ : SU n) : Mat n) := by
          simp only [mul_assoc]
      _ = ε • ((W : Mat n) * pauli s * ((W⁻¹ : SU n) : Mat n)) := by
          rw [hVe, Matrix.mul_smul, Matrix.smul_mul]
      _ = (ε * δ) • pauli t := by rw [hWe, smul_smul]

theorem Rel_step {n : ℕ} (r q : Fin n → Fin 4) (hr : r ≠ 0) (h : anti r q) : Rel q (pmul r q) := by
  refine ⟨rotSU r hr (Real.pi / 4), rotSU_mem_clifford r hr, ?_⟩
  obtain ⟨k, hk⟩ := pauli_mul_phase r q
  have hcalc : ((rotSU r hr (Real.pi / 4) : SU n) : Mat n) * pauli q *
      (((rotSU r hr (Real.pi / 4))⁻¹ : SU n) : Mat n) = Complex.I ^ (1 + (k : ℕ)) • pauli (pmul r q) := by
    rw [rotSU_val, rotSU_inv, mul_assoc, rotation_anti r q h, neg_neg, ← mul_assoc, rotation_add,
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring]
    have : rotation r (Real.pi / 2) = Complex.I • pauli r := by
      simp [rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [this, Matrix.smul_mul, hk, smul_smul, pow_add, pow_one]
  refine ⟨Complex.I ^ (1 + (k : ℕ)), ?_, hcalc⟩
  apply phase_pm (1 + (k : ℕ)) (pauli (pmul r q)) (pauli_herm _) (pauli_sq _)
  rw [← hcalc]
  set V := rotSU r hr (Real.pi / 4)
  rw [suInv_val]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (pauli_herm q).eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem Rel_anti {n : ℕ} (q p : Fin n → Fin 4) (h : anti q p) : Rel q p := by
  have h' : anti (pmul p q) q := (anti_pmul p q).2 (anti_symm q p h)
  have hr : pmul p q ≠ 0 := by
    intro h0; rw [h0] at h'; exact anti_zero q h'
  have := Rel_step (pmul p q) q hr h'
  rwa [pmul_cancel] at this

theorem Rel_z1 {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Fin 4) (hp : p ≠ 0) :
    Rel (fun i : Fin n => if i.val = 0 then (3 : Fin 4) else 0) p := by
  set z1 : Fin n → Fin 4 := fun i => if i.val = 0 then (3 : Fin 4) else 0 with hz1
  let i0 : Fin n := ⟨0, hn⟩
  by_cases h0 : p i0 = 0
  · obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra h; push Not at h; exact hp (funext h)
    have hj0 : j.val ≠ 0 := by
      intro e; apply hj; have : j = i0 := Fin.ext e; rw [this]; exact h0
    set t : Fin 4 := if p j = 1 then 2 else 1
    let s : Fin n → Fin 4 := fun i => if i.val = 0 then 1 else if i = j then t else 0
    have hzs : anti z1 s := by
      apply anti_of_unique z1 s i0
      intro i
      by_cases hi : i.val = 0
      · have : i = i0 := Fin.ext hi
        simp [z1, s, hi, this, letterAnti, i0]
      · have hij : i ≠ i0 := fun e => hi (by rw [e])
        simp [z1, s, hi, hij, letterAnti]
    have hsp : anti s p := by
      apply anti_of_unique s p j
      intro i
      by_cases hi : i.val = 0
      · have : i = i0 := Fin.ext hi
        have hij : i0 ≠ j := fun e => hj0 (by rw [← e])
        rw [this]
        simp [s, hij, letterAnti, h0, i0]
      · by_cases hij : i = j
        · subst hij
          simp only [s, hi, if_false, if_true, iff_true]
          revert hj; simp only [t]; generalize p i = a; intro hj
          fin_cases a <;> simp_all <;> decide
        · simp [s, hi, hij, letterAnti]
    exact Rel_trans (Rel_anti _ _ hzs) (Rel_anti _ _ hsp)
  · let s : Fin n → Fin 4 := fun i => if i.val = 0 then (if p i0 = 1 then 2 else 1) else 0
    have hzs : anti z1 s := by
      apply anti_of_unique z1 s i0
      intro i
      by_cases hi : i.val = 0
      · have : i = i0 := Fin.ext hi
        subst this
        simp only [z1, s, hi, if_true, iff_true]
        split_ifs <;> decide
      · have hij : i ≠ i0 := fun e => hi (by rw [e])
        simp [z1, s, hi, hij, letterAnti]
    have hsp : anti s p := by
      apply anti_of_unique s p i0
      intro i
      by_cases hi : i.val = 0
      · have : i = i0 := Fin.ext hi
        subst this
        simp only [s, hi, if_true, iff_true]
        revert h0; generalize p i0 = a; intro h0
        fin_cases a <;> simp_all [letterAnti]
      · have hij : i ≠ i0 := fun e => hi (by rw [e])
        simp [s, hi, hij, letterAnti]
    exact Rel_trans (Rel_anti _ _ hzs) (Rel_anti _ _ hsp)

end ConstGapCircuits.TRNLib

open scoped ComplexOrder
namespace ConstGapCircuits.TRNLib
open ConstGapCircuits Matrix

theorem proj_eq_of_fixed {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P ∧ P.IsHermitian)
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

theorem rot_conj {n : ℕ} (q s : Fin n → Fin 4) (V : SU n) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hV : (V : Mat n) * pauli q * ((V⁻¹ : SU n) : Mat n) = ε • pauli s) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ θ : ℝ,
      (V : Mat n) * rotation q θ * ((V⁻¹ : SU n) : Mat n) = rotation s (e * θ) := by
  have base : ∀ θ : ℝ, (V : Mat n) * rotation q θ * ((V⁻¹ : SU n) : Mat n) =
      (Real.cos θ : ℂ) • (1 : Mat n) + (Complex.I * Real.sin θ * ε) • pauli s := by
    intro θ
    unfold rotation
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      su_mul_inv, hV, smul_smul]
  rcases hε with rfl | rfl
  · refine ⟨1, Or.inl rfl, fun θ => ?_⟩
    rw [base, one_mul]; unfold rotation; rw [mul_one]
  · refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
    rw [base]; unfold rotation
    rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; push_cast; congr 1; ring_nf

section Rep
variable {n : ℕ} (ρ : UnitaryRep (SU n))


theorem M_mul (a b : SU n) : (((ρ.hom (a * b) : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = (((ρ.hom a : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom b : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by
  rw [map_mul]; rfl

theorem M_one : (((ρ.hom (1 : SU n) : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = 1 := by
  rw [map_one]; rfl

theorem M_inv (a : SU n) : (((ρ.hom a⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = star (((ρ.hom a : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by
  rw [map_inv]; rfl

theorem M_inv_mul (a : SU n) : (((ρ.hom a⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom a : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = 1 := by
  rw [← M_mul, inv_mul_cancel, M_one]

theorem M_mul_inv (a : SU n) : (((ρ.hom a : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom a⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = 1 := by
  rw [← M_mul, mul_inv_cancel, M_one]

theorem Kfix (p : Fin n → Fin 4) (v : Fin ρ.dim → ℂ) :
    (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p) ρ) *ᵥ v = v ↔
      ∀ U : SU n, (∃ θ : ℝ, (U : Mat n) = rotation p θ) → (((ρ.hom U : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ v = v := by
  rw [(CG.subgroupProjector_spec _ ρ).2.2.2 v]
  unfold thetaSubgroup
  rw [closedGenerated_fixed ρ]
  constructor
  · intro h U ⟨θ, hθ⟩
    exact h U (Or.inl ⟨θ, AddSubgroup.mem_top _, hθ⟩)
  · rintro h U (⟨θ, -, hθ⟩ | ⟨hd, -⟩)
    · exact h U ⟨θ, hθ⟩
    · exact absurd hd circle_not_discrete

theorem conj_fixed (q s : Fin n → Fin 4) (V : SU n) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hV : ∀ θ : ℝ, (V : Mat n) * rotation q θ * ((V⁻¹ : SU n) : Mat n) = rotation s (e * θ))
    (v : Fin ρ.dim → ℂ) :
    (∀ U : SU n, (∃ θ : ℝ, (U : Mat n) = rotation s θ) → (((ρ.hom U : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ v = v) ↔
      (∀ U : SU n, (∃ θ : ℝ, (U : Mat n) = rotation q θ) → (((ρ.hom U : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ ((((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ v) = (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ v) := by
  constructor
  · rintro h U ⟨θ, hθ⟩
    have hU' := h (V * U * V⁻¹) ⟨e * θ, by
      simp only [Submonoid.coe_mul]; rw [hθ, hV]⟩
    have e1 : (((ρ.hom U : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom (V * U * V⁻¹) : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by
      rw [← M_mul, ← M_mul]; congr 1; group
    rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, hU']
  · rintro h U' ⟨θ', hθ'⟩
    have hU := h (V⁻¹ * U' * V) ⟨e * θ', by
      have h2 := hV (e * θ')
      have hee : e * (e * θ') = θ' := by rcases he with rfl | rfl <;> ring
      rw [hee, ← hθ'] at h2
      simp only [Submonoid.coe_mul]
      rw [← h2]
      calc ((V⁻¹ : SU n) : Mat n) * ((V : Mat n) * rotation q (e * θ') * ((V⁻¹ : SU n) : Mat n)) * (V : Mat n)
          = (((V⁻¹ : SU n) : Mat n) * V) * rotation q (e * θ') * (((V⁻¹ : SU n) : Mat n) * V) := by
            simp only [mul_assoc]
        _ = rotation q (e * θ') := by rw [su_inv_mul, one_mul, mul_one]⟩
    have e1 : (((ρ.hom (V⁻¹ * U' * V) : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom U' : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by
      rw [← M_mul, ← M_mul]; congr 1; group
    rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec] at hU
    have := congrArg (fun w => (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ w) hU
    simp only [Matrix.mulVec_mulVec, ← mul_assoc, M_mul_inv, one_mul] at this
    simpa using this

theorem conj_proj (q s : Fin n → Fin 4) (V : SU n) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hV : ∀ θ : ℝ, (V : Mat n) * rotation q θ * ((V⁻¹ : SU n) : Mat n) = rotation s (e * θ)) :
    subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles s) ρ =
      (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by
  set B := subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ
  obtain ⟨hB1, hB2, -, -⟩ := CG.subgroupProjector_spec (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ
  obtain ⟨hS1, hS2, -, -⟩ := CG.subgroupProjector_spec (thetaSubgroup (MonoidHom.id (SU n)) circleAngles s) ρ
  apply proj_eq_of_fixed _ _ ⟨hS1, hS2⟩
  · refine ⟨?_, ?_⟩
    · calc (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * B * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * ((((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * B * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)))
          = (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * B * ((((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ))) * B * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by simp only [mul_assoc]
        _ = (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * B * (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) := by rw [M_inv_mul, mul_one, mul_assoc (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) B B, hB1]
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB2.eq, ← Matrix.star_eq_conjTranspose,
        ← Matrix.star_eq_conjTranspose, ← M_inv ρ V⁻¹, inv_inv, ← M_inv ρ V, mul_assoc]
  · intro v
    rw [Kfix, conj_fixed ρ q s V e he hV v, ← Kfix]
    constructor
    · intro h
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, M_mul_inv,
        Matrix.one_mulVec]
    · intro h
      have := congrArg (fun w => (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) *ᵥ w) h
      simp only [Matrix.mulVec_mulVec, ← mul_assoc, M_inv_mul, one_mul] at this
      simpa only [Matrix.mulVec_mulVec] using this

theorem A_right (k : SU n) (hk : k ∈ clifford n) :
    subgroupProjector (clifford n) ρ * (((ρ.hom k : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) = subgroupProjector (clifford n) ρ := by
  obtain ⟨-, hA2, hA3, -⟩ := CG.subgroupProjector_spec (clifford n) ρ
  have h := hA3 k⁻¹ ((clifford n).inv_mem hk)
  have := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hA2.eq, ← Matrix.star_eq_conjTranspose, M_inv, star_star] at this
  exact this

end Rep

end ConstGapCircuits.TRNLib

open scoped ComplexOrder
open ConstGapCircuits

theorem solution (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n)) :
    let A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := subgroupProjector (clifford n) ρ
    let B : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := subgroupProjector
      (thetaSubgroup (MonoidHom.id (SU n)) circleAngles (fun i : Fin n => if i.val = 0 then (3 : Fin 4) else 0)) ρ
    A * B * A = A * moment (rpr n) ρ * A := by
  intro A B
  set z1 : Fin n → Fin 4 := fun i : Fin n => if i.val = 0 then (3 : Fin 4) else 0 with hz1
  set K : (Fin n → Fin 4) → ClosedSubgroup (SU n) :=
    fun x => thetaSubgroup (MonoidHom.id (SU n)) circleAngles x with hK
  have hmom : moment (rpr n) ρ =
      (Fintype.card (PauliIndex n) : ℂ)⁻¹ • ∑ p : PauliIndex n, subgroupProjector (K p.val) ρ := by
    unfold rpr
    rw [CG.moment_average (fun p : PauliIndex n => haarOn (K p.val)) (fun _ => inferInstance) ρ]
    rfl
  have hA_left : ∀ k : SU n, k ∈ clifford n →
      ((ρ.hom k : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * A = A :=
    fun k hk => (CG.subgroupProjector_spec (clifford n) ρ).2.2.1 k hk
  have hsand : ∀ p : PauliIndex n, A * subgroupProjector (K p.val) ρ * A = A * B * A := by
    intro p
    obtain ⟨V, hVc, ε, hε, hVe⟩ := TRNLib.Rel_z1 hn p.val p.property
    obtain ⟨e, he, hVr⟩ := TRNLib.rot_conj z1 p.val V ε hε hVe
    have hP := TRNLib.conj_proj ρ z1 p.val V e he hVr
    show A * subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p.val) ρ * A = A * B * A
    rw [hP]
    have h1 := TRNLib.A_right ρ V hVc
    have h2 := hA_left V⁻¹ ((clifford n).inv_mem hVc)
    calc A * (((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * B *
          ((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * A
        = (A * ((ρ.hom V : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * B *
          (((ρ.hom V⁻¹ : Matrix.unitaryGroup (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * A) := by
          simp only [mul_assoc]
      _ = A * B * A := by rw [h1, h2]
  have hz : z1 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hn⟩; simp [z1] at this
  have hcard : (Fintype.card (PauliIndex n) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (PauliIndex n) := Fintype.card_pos_iff.mpr ⟨⟨z1, hz⟩⟩
    exact_mod_cast this.ne'
  rw [hmom, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [hsand]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard,
    one_smul]
