-- Prove2me | solution 1 for MFHeisGibbs.finite_temperature_coherent_gap_order
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:31:56.255083+00:00
-- url     : https://prove2.me/submissions/3526d7a8-711f-4d42-9377-e8f034f082f2

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Theorems.hex_4f.hex_31.Thm_MFHeisGibbs_eq_25_29
import Theorems.hex_d7.hex_15.Thm_MFHeisGibbs_proposition_4
import Theorems.hex_4c.hex_3c.Thm_MFHeisGibbs_eq_27
import Theorems.hex_43.hex_69.Thm_MFHeisGibbs_proposition_1
import Theorems.hex_0d.hex_73.Thm_MFHeisGibbs_theorem_2
import Theorems.hex_5f.hex_c7.Thm_MFHeisGibbs_lemma_3
import Theorems.hex_35.hex_e3.Thm_MFHeisGibbs_lemma_20_corollary_5
import Theorems.hex_c4.hex_e9.Thm_DaviesMFHeis_lemma_3_22
noncomputable section
set_option maxHeartbeats 2400000
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
theorem trace_gibbs (β : ℝ) (n : ℕ) : (rhoPow β 1 n).trace = 1 := by
  let W := NormedSpace.exp ((-(β : ℂ)) • Hn n)
  have hW : W.IsHermitian := (Hn_isHermitian n).smul
    (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint]) |>.exp
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  have ht : ((partition β n : ℝ) : ℂ) = W.trace :=
    Complex.conj_eq_iff_re.mp hstar
  simp only [rhoPow, one_mul, Real.rpow_neg_one, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_inv]
  change (partition β n : ℂ)⁻¹ * W.trace = 1
  rw [← ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos n β).ne')]
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]
theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp
private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort
namespace PhaseDiagram.Interchange
variable {n : ℕ}
theorem fixedSpace (X : Op n) : X ∈ Pn n ↔ X ∈ commSn n := by
  change _ ↔ X ∈ ⨅ _, _
  rw [Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, adL, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_eq_zero]
  constructor
  · intro h π
    have all (i j : Fin n) (hne : i ≠ j) : Commute (swapOp i j) X := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact (h i j hlt).symm
      · change permU (Equiv.swap i j) * X = X * permU (Equiv.swap i j)
        simpa [swapOp, Equiv.swap_comm j i] using (h j i hgt).symm
    induction π using Equiv.Perm.swap_induction_on with
    | one =>
      have he : permU (1 : Equiv.Perm (Fin n)) = 1 := by
        ext x y
        simp [permU, Matrix.one_apply, funext_iff]
      simp [he]
    | swap_mul π i j hne ih =>
      rw [← SpinSymmetry.permU_mul]
      exact (all i j hne).mul_left ih
  · intro h i j _
    exact (h (Equiv.swap i j)).symm
end PhaseDiagram.Interchange
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace
namespace PhaseDiagram
theorem centered_coercivity_of_permutation_sectors {n : ℕ} (β : ℝ) (hb : 0 ≤ β) (hn : 2 ≤ n) (L : Module.End ℂ (Op n))
    {a b : ℝ}
    (sym : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y)
    (inv : ∀ X ∈ Pn n, L X ∈ Pn n)
    (hin : ∀ X ∈ Pn n, kmsInner β 1 X = 0 → a * kmsNormSq β X ≤ dirichlet β L X)
    (hout : ∀ X ∈ hsPerp (Pn n), b * kmsNormSq β X ≤ dirichlet β L X)
    (X : Op n) (center : kmsInner β 1 X = 0) :
    min a b * kmsNormSq β X ≤ dirichlet β L X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  let V := commSn n
  obtain ⟨u,v,hx,_⟩ := Submodule.existsUnique_add_of_isCompl V.isCompl_orthogonal X
  let U : Op n := u
  let W : Op n := v
  have hu : U ∈ Pn n := (Interchange.fixedSpace U).mpr u.property
  have orth (Y : Op n) (hy : Y ∈ Pn n) : kmsInner β Y W = 0 :=
    v.property Y ((Interchange.fixedSpace Y).mp hy)
  have hw := ((MFHeisGibbs.lemma_3 β hb n hn).2.2.2.1 W).mp orth
  have h1 : (1 : Op n) ∈ Pn n := by intro i j _; simp
  have hu0 : kmsInner β 1 U = 0 := by
    change inner ℂ (1 : Op n) X = 0 at center
    rw [← hx,inner_add_right] at center
    change _ + kmsInner β 1 W = 0 at center
    rw [orth 1 h1,add_zero] at center
    exact center
  have cross : inner ℂ U W = 0 := orth U hu
  have crossL : inner ℂ (L U) W = 0 := orth _ (inv U hu)
  have cross' : inner ℂ W U = 0 := inner_eq_zero_symm.mp cross
  have crossL' : inner ℂ W (L U) = 0 := inner_eq_zero_symm.mp crossL
  have crossR : inner ℂ U (L W) = 0 := (sym U W).trans crossL
  have hnorm : kmsNormSq β X = kmsNormSq β U + kmsNormSq β W := by
    change (inner ℂ X X).re = _
    rw [← hx]
    change (inner ℂ (U+W) (U+W)).re = _
    simp only [inner_add_left,inner_add_right,cross,cross',zero_add,add_zero,Complex.add_re]
    rfl
  have henergy : dirichlet β L X = dirichlet β L U + dirichlet β L W := by
    change (inner ℂ X (-(L X))).re = _
    rw [← hx]
    change (inner ℂ (U+W) (-(L (U+W)))).re = _
    simp only [map_add,inner_neg_right,inner_add_left,inner_add_right,crossL',crossR,
      add_zero,zero_add,Complex.neg_re,Complex.add_re]
    change _ = (inner ℂ U (-(L U))).re + (inner ℂ W (-(L W))).re
    simp only [inner_neg_right,Complex.neg_re,neg_add]
  rw [hnorm,henergy,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left a b) (C.re_inner_nonneg U)).trans
    (hin U hu hu0)) ((mul_le_mul_of_nonneg_right (min_le_right a b) (C.re_inner_nonneg W)).trans (hout W hw))
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort DaviesPort DaviesMFHeis
open scoped InnerProductSpace
namespace PhaseDiagram
theorem gap_of_centered_coercivity {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (L : Module.End ℂ (Op n))
    (witness : ∃ X : Op n, X ≠ 0 ∧ trace (rhoPow β 1 n * X) = 0) (hone : L 1 = 0) (rayleigh : ScalarKernel L → specGap L = sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧
    trace (rhoPow β 1 n * X) = 0 ∧ r = dirichlet β L X / kmsNormSq β X})
    {r : ℝ} (hr : 0 < r)
    (coercive : ∀ X, kmsInner β 1 X = 0 → r * kmsNormSq β X ≤ dirichlet β L X) :
    ScalarKernel L ∧ r ≤ specGap L := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have hk : ScalarKernel L := by
    intro X
    constructor
    · intro hx
      let m := (rhoPow β 1 n * X).trace
      let Y := X - m • (1 : Op n)
      have hYcenter : kmsInner β 1 Y = 0 := by
        rw [kmsInner_one]
        simp [Y,m,Matrix.mul_sub,trace_gibbs]
      have hLY : L Y = 0 := by simp [Y,hx,hone]
      have hbound := coercive Y hYcenter
      have hE : dirichlet β L Y = 0 := by simp [dirichlet,hLY,kmsInner]
      rw [hE] at hbound
      have hy : Y = 0 := by
        by_contra h
        have hp : 0 < kmsNormSq β Y := (re_inner_self_pos (𝕜:=ℂ)).mpr h
        exact (not_lt_of_ge hbound) (mul_pos hr hp)
      exact ⟨m,sub_eq_zero.mp hy⟩
    · rintro ⟨c,rfl⟩
      simp [hone]
  refine ⟨hk, ?_⟩
  rw [rayleigh hk]
  apply le_csInf
  · obtain ⟨X,hX,htr⟩ := witness
    exact ⟨_,X,hX,htr,rfl⟩
  · rintro _ ⟨X,hX,hcenter,rfl⟩
    apply (le_div_iff₀ ((re_inner_self_pos (𝕜:=ℂ)).mpr hX)).mpr
    exact coercive X (by rw [kmsInner_one]; exact hcenter)
theorem gap_le_centered_trial {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (L : Module.End ℂ (Op n))
    (rayleigh : ScalarKernel L → specGap L = sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧
    trace (rhoPow β 1 n * X) = 0 ∧ r = dirichlet β L X / kmsNormSq β X})
    (hk : ScalarKernel L) (r : ℝ)
    (coercive : ∀ X, kmsInner β 1 X = 0 → r * kmsNormSq β X ≤ dirichlet β L X)
    (X : Op n) (hne : X ≠ 0) (hx : kmsInner β 1 X = 0) :
    specGap L ≤ dirichlet β L X / kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  rw [rayleigh hk]
  apply csInf_le
  · refine ⟨r,?_⟩
    rintro _ ⟨Y,hy,hc,rfl⟩
    apply (le_div_iff₀ ((re_inner_self_pos (𝕜:=ℂ)).mpr hy)).mpr
    exact coercive Y (by rw [kmsInner_one]; exact hc)
  · exact ⟨X,hne,(kmsInner_one β X).symm.trans hx,rfl⟩
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem main_magnetization_norm_floor (β : ℝ) (hβ : 0 ≤ β) :
    ∃ d > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      d * (n:ℝ)^(1 + phase β) ≤ kmsNormSq β (Stot n 2) := by
  have varEq (n : ℕ) (hn : 2 ≤ n) : gibbsVar β (Stot n 2) = kmsNormSq β (Stot n 2) := by
    simp [gibbsVar,MFHeisGibbs.eq_25_29.2.1 β n hβ hn]
  rcases lt_trichotomy β 2 with hot | rfl | cold
  · obtain ⟨d,hd,h⟩ := MFHeisGibbs.eq_25_29.2.2.1 β hβ hot
    exact ⟨d,hd, fun n hn => by simpa [phase, hot, varEq n hn] using h n hn⟩
  · obtain ⟨d,hd,_,_,h⟩ := MFHeisGibbs.proposition_4.2
    refine ⟨d,hd,fun n hn => ?_⟩
    convert (h n hn).1 using 1 <;> norm_num [phase]
  · obtain ⟨d,hd,h⟩ := MFHeisGibbs.eq_25_29.2.2.2 β cold
    refine ⟨d,hd,fun n hn => ?_⟩
    rw [show phase β = 1 by simp [phase,not_lt_of_ge cold.le,cold.ne'],
      show (1:ℝ)+1 = (2:ℕ) by norm_num,Real.rpow_natCast,← varEq n hn]
    exact h n hn
theorem main_trial_scale {n a d v : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hv : d*n^(1+a) ≤ v) : n/v ≤ d⁻¹*n^(-a) := by
  have hp : 0 < d*n^(1+a) := mul_pos hd (Real.rpow_pos_of_pos hn _)
  apply (div_le_iff₀ (hp.trans_le hv)).mpr
  calc
    n = d⁻¹*n^(-a)*(d*n^(1+a)) := by
      rw [Real.rpow_add hn,Real.rpow_one,Real.rpow_neg hn.le]
      field_simp [ne_of_gt hd,ne_of_gt (Real.rpow_pos_of_pos hn a)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
theorem fTilde_norm_reflect {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖fTilde f x‖ = ‖fTilde f (-x)‖ := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  conv_lhs => rw [hf.2 x]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring
theorem mf_ge_filter_floor {f : ℝ → ℂ} (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β / 4) * Real.sqrt (cStar f) ≤ mf β f := by
  apply le_csInf
  · exact ⟨_, ⟨0, ⟨by linarith, hβ⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have negHalf (y : ℝ) (hy : -β ≤ y) (hy0 : y ≤ 0) :
      Real.exp (-β / 4) * Real.sqrt (cStar f) ≤ ‖fTilde f y‖ := by
    have hfloor : cStar f ≤ ‖f y‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy0, rfl⟩
    simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      ((Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hfloor⟩) (Real.sqrt_nonneg _) (Real.exp_pos _).le
  by_cases hx0 : x ≤ 0
  · exact negHalf x hx.1 hx0
  · change _ ≤ ‖fTilde f x‖
    rw [fTilde_norm_reflect hf.1 x]
    exact negHalf (-x) (neg_le_neg hx.2) (by linarith)
theorem mf_pos_of_filter {f : ℝ → ℂ} (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) :
    0 < mf β f :=
  (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hf.2.2)).trans_le (mf_ge_filter_floor hf hβ)
theorem metropolis_KMS : IsKMSFilter fM := by
  have cont : Continuous fM := by
    apply continuous_if_le continuous_id continuous_const continuousOn_const
    · fun_prop
    · intro x hx
      change x = 0 at hx
      simp [hx]
  refine ⟨⟨cont, ?_⟩, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [fM, if_pos hx.le, fM, if_neg (by linarith : ¬ -x ≤ 0)]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show -x / 2 + - -x / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    · simp [fM]
    · simp only [fM, if_neg hx.not_ge, if_pos (neg_nonpos.mpr hx.le), map_one, mul_one]
  · intro x
    by_cases h : x ≤ 0
    · simp [fM,h]
    · rw [fM, if_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
  · have h : ((fun x => ‖fM x‖ ^ 2) '' Iic 0) = ({1} : Set ℝ) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [fM, show x ≤ 0 from hx]
      · rintro (rfl : r = 1)
        exact ⟨0, show (0 : ℝ) ≤ 0 by rfl, by simp [fM]⟩
    simp [cStar, h]
end MFHeisGibbs
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs DaviesMissionPort DaviesPort DaviesMFHeis
open scoped InnerProductSpace
namespace PhaseDiagram
theorem coherent_order_of_sector_bounds (β : ℝ) (hβ : 0 ≤ β) (f : ℝ → ℂ)
    (a g : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hone : ∀ n : ℕ, 2 ≤ n → LC β f n 1 = 0)
    (sym : ∀ n : ℕ, 2 ≤ n → ∀ X Y, kmsInner β X (LC β f n Y) = kmsInner β (LC β f n X) Y)
    (ray : ∀ n : ℕ, 2 ≤ n → ScalarKernel (LC β f n) → specGap (LC β f n) =
      sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧ trace (rhoPow β 1 n * X) = 0 ∧
        r = dirichlet β (LC β f n) X / kmsNormSq β X})
    (inv : ∀ n : ℕ, 2 ≤ n → ∀ X ∈ Pn n, LC β f n X ∈ Pn n)
    (inside : ∀ n : ℕ, 2 ≤ n → ∀ X ∈ Pn n, kmsInner β 1 X = 0 →
      (a*(n:ℝ)^(-phase β))*kmsNormSq β X ≤ dirichlet β (LC β f n) X)
    (outside : ∀ n : ℕ, 2 ≤ n → ∀ X ∈ hsPerp (Pn n),
      g*kmsNormSq β X ≤ dirichlet β (LC β f n) X)
    (trial : ∀ n : ℕ, 2 ≤ n → dirichlet β (LC β f n) (Stot n 2) ≤ 4*n) :
    GapOrder (LC β f) (phase β) := by
  obtain ⟨d,hd,hvar⟩ := main_magnetization_norm_floor β hβ
  refine ⟨min a g,lt_min ha hg,4*d⁻¹,mul_pos (by norm_num) (inv_pos.mpr hd),?_⟩
  intro n hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  let scale := (n:ℝ)^(-phase β)
  have hspos : 0 < scale := Real.rpow_pos_of_pos hnpos _
  have hs1 : scale ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hnR
    unfold phase
    split_ifs <;> norm_num
  let r := min a g * scale
  have hr : 0 < r := mul_pos (lt_min ha hg) hspos
  have hc (X : Op n) (hX : kmsInner β 1 X = 0) :
      r*kmsNormSq β X ≤ dirichlet β (LC β f n) X := by
    have compare : r ≤ min (a*scale) g :=
      le_min (mul_le_mul_of_nonneg_right (min_le_left a g) hspos.le)
        ((mul_le_of_le_one_right (le_of_lt (lt_min ha hg)) hs1).trans (min_le_right a g))
    apply (mul_le_mul_of_nonneg_right compare ((missionKMSCore n β).re_inner_nonneg X)).trans
    exact centered_coercivity_of_permutation_sectors β hβ hn (LC β f n) (sym n hn) (inv n hn)
      (inside n hn) (outside n hn) X hX
  have hZ : Stot n 2 ≠ 0 := by
    intro hz
    have v := hvar n hn
    rw [hz] at v
    have vpos : 0 < d * (n:ℝ) ^ (1 + phase β) := mul_pos hd (Real.rpow_pos_of_pos hnpos _)
    simpa [kmsNormSq,kmsInner] using vpos.trans_le v
  have htr := MFHeisGibbs.eq_25_29.2.1 β n hβ hn
  have hcenter : kmsInner β 1 (Stot n 2) = 0 := (kmsInner_one β _).trans htr
  obtain ⟨hk,hl⟩ := gap_of_centered_coercivity (by omega) β (LC β f n)
    ⟨Stot n 2,hZ,htr⟩ (hone n hn) (ray n hn) hr hc
  refine ⟨hk,hl,?_⟩
  have htrial := gap_le_centered_trial (by omega) β (LC β f n) (ray n hn) hk r hc _ hZ hcenter
  apply htrial.trans
  apply (div_le_div_of_nonneg_right (trial n hn) ((missionKMSCore n β).re_inner_nonneg _)).trans
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (main_trial_scale hnpos hd (hvar n hn)) (by norm_num)
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
theorem sector_energy_of_positive_gap {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Set (Op n)) {r : ℝ} (hr : 0 < r) (hg : r ≤ sectorGap β L V)
    {X : Op n} (hx : X ∈ V) (hv : 0 < gibbsVar β X) :
    r * gibbsVar β X ≤ dirichlet β L X := by
  let S := {q : ℝ | ∃ Y ∈ V, 0 < gibbsVar β Y ∧ q = dirichlet β L Y / gibbsVar β Y}
  change r ≤ sInf S at hg
  have hb : BddBelow S := by
    by_contra h
    rw [Real.sInf_of_not_bddBelow h] at hg
    exact hr.not_ge hg
  exact (le_div_iff₀ hv).mp (hg.trans (csInf_le hb ⟨X,hx,hv,rfl⟩))
theorem sector_centered_energy_of_positive_gap {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Set (Op n)) {r : ℝ} (hr : 0 < r) (hg : r ≤ sectorGap β L V)
    {X : Op n} (hx : X ∈ V) (hc : kmsInner β 1 X = 0) :
    r * kmsNormSq β X ≤ dirichlet β L X := by
  have htr := (kmsInner_one β X).symm.trans hc
  have he : gibbsVar β X = kmsNormSq β X := by simp only [gibbsVar,htr,zero_smul,sub_zero]
  by_cases hX : X = 0
  · subst X
    simp [kmsNormSq,dirichlet,kmsInner]
  have hp : 0 < kmsNormSq β X := by
    let C := missionKMSCore n β
    let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
    let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
    exact (re_inner_self_pos (𝕜:=ℂ)).mpr hX
  rw [← he]
  exact sector_energy_of_positive_gap β L V hr hg hx (he.trans_gt hp)
end PhaseDiagram
#print axioms PhaseDiagram.sector_centered_energy_of_positive_gap
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
theorem squared_filter (x : ℝ) : ‖fM x‖ ^ 2 = min 1 (Real.exp (-x)) := by
  unfold fM
  split_ifs with hx
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (by linarith))]
    simp
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring
theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring
theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
    sig i a ν = (2 : ℂ) • bohrComp (Hn_isHermitian n) (spinAt i a) ν := by
  rw [sig, pauli_eq_twice]
  simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro E' _
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp
noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]
private theorem lindblad_twice_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich ((2 : ℂ) • A)) = (4 : ℂ) • dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, mul_assoc]
  <;> module
theorem LDM_eq_four_smul (β : ℝ) (n : ℕ) : LDM β n = (4 : ℂ) • Lloc β n := by
  classical
  change lindbladLinear n _ = _
  simp only [LD, transD, map_sum, map_smul, sig_twice, lindblad_twice_sandwich,
    squared_filter, Lloc, daviesGen, metropolis, Fintype.sum_prod_type, Finset.smul_sum, bohr]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  exact smul_comm _ _ _
end PhaseDiagram
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
end HeisenbergPort
end
section
namespace DaviesPort.Covariance
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
end DaviesPort.Covariance
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis
open DaviesPort.Covariance DaviesPort.TwirlCovariance
theorem covariant_preserves_commSn (n : ℕ) (L : Module.End ℂ (Op n))
    (cov : ∀ π X, L (Delta 1 π X) = Delta 1 π (L X)) {X : Op n} (hX : X ∈ commSn n) :
    L X ∈ commSn n := by
  rw [commSn, Submodule.mem_iInf] at hX ⊢
  intro π
  let P := permU π
  have hU := permU_unitary π
  have h₁ : Pᴴ * P = 1 := hU.1
  have h₂ : P * Pᴴ = 1 := hU.2
  have hc := hX π
  change P * X - X * P = 0 at hc
  have fixed : P * X * Pᴴ = X := by rw [sub_eq_zero.mp hc, mul_assoc, h₂, mul_one]
  have h := cov π X
  change L ((tensorPow n 1 * P) * X * (tensorPow n 1 * P)ᴴ) =
    (tensorPow n 1 * P) * L X * (tensorPow n 1 * P)ᴴ at h
  rw [tensorPow_one, one_mul, fixed] at h
  change P * L X - L X * P = 0
  apply sub_eq_zero.mpr
  simpa only [mul_assoc, h₁, mul_one] using congrArg (fun Z ↦ Z * P) h.symm
end DaviesPort.SpinSymmetry
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz
end DaviesPort
end
open Matrix MFHeisGibbs DaviesMissionPort DaviesPort DaviesMFHeis PhaseDiagram
theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 ≤ β) :
    GapOrder (LC β f) (phase β) := by
  obtain ⟨c,hc,C,hC,hDM⟩ := MFHeisGibbs.eq_25_29.1 β hβ
  have hm := mf_pos_of_filter hf hβ
  have zero_mem : (0:ℝ) ∈ Set.Icc (-β) β := ⟨by linarith,hβ⟩
  have Npos : 0 < Nf β f := by
    have low : mf β f ≤ ‖fTilde f 0‖ :=
      csInf_le ⟨0,by rintro _ ⟨x,hx,rfl⟩; positivity⟩ ⟨0,zero_mem,rfl⟩
    have up : ‖f 0‖ ≤ Nf β f :=
      le_csSup ⟨1,by rintro _ ⟨x,hx,rfl⟩; exact hf.2.1 x⟩ ⟨0,zero_mem,rfl⟩
    apply (hm.trans_le ?_).trans_le up
    simpa [fTilde] using low
  let g := mf β f ^ 4 / (54 * Nf β f ^ 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have comp (n : ℕ) (hn : 2 ≤ n) := (MFHeisGibbs.proposition_1 f hf β hβ n hn).1
  have bal (n : ℕ) (hn : 2 ≤ n) := MFHeisGibbs.eq_27 f hf 1 (by norm_num) β hβ n hn (LC β f n) (by simp)
  apply coherent_order_of_sector_bounds β hβ f (cStar f*c) g (mul_pos hf.2.2 hc) hg
  · intro n _
    simp [LC,lindbladOf,← two_smul ℂ,smul_smul]
  · exact fun n hn => (bal n hn).2.1
  · exact fun n hn hk => ((bal n hn).2.2.2.2 hk).1
  · intro n hn X hX
    apply (Interchange.fixedSpace _).mpr
    apply SpinSymmetry.covariant_preserves_commSn n (LC β f n) _ ((Interchange.fixedSpace X).mp hX)
    intro π Y
    exact LinearMap.congr_fun (((MFHeisGibbs.lemma_20_corollary_5 f hf.1 1 (by norm_num) β hβ n hn).2.2.2 (LC β f n)
      (by simp) 1 π).1) Y
  · intro n hn X hx hcent
    rcases eq_or_ne X 0 with rfl | hX
    · simp [kmsNormSq,kmsInner,dirichlet]
    obtain ⟨hk,hl,_⟩ := hDM n hn
    have rpos : 0 < c*(n:ℝ)^(-phase β) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _)
    have balM := MFHeisGibbs.eq_27 fM metropolis_KMS 1 (by norm_num) β hβ n hn (LD β fM n) (by simp)
    have hfloor : c*(n:ℝ)^(-phase β) ≤ sectorGap β (LDM β n) Set.univ :=
      hl.trans_eq ((balM.2.2.2.2 hk).2)
    have dineq := sector_centered_energy_of_positive_gap β (LDM β n) Set.univ rpos hfloor
      (Set.mem_univ X) hcent
    have lo := (comp n hn X (permutation_sector_commutes hx)).1
    apply le_trans _ lo
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left dineq hf.2.2.le
  · intro n hn X hx
    have known := MFHeisGibbs.theorem_2 f hf.1 β hβ hm n hn
    exact (mul_le_mul_of_nonneg_right known.2.1 ((missionKMSCore n β).re_inner_nonneg X)).trans (known.1 X hx)
  · intro n hn
    have comm : Stot n 2 ∈ commH n := ((casimir_commutes n 2).smul_left (-(n:ℂ)⁻¹)).symm.eq
    apply (comp n hn (Stot n 2) comm).2.trans
    have e : dirichlet β (LDM β n) (Stot n 2) = 4 * dirichlet β (Lloc β n) (Stot n 2) := by
      rw [LDM_eq_four_smul]
      simp [dirichlet,kmsInner,← smul_neg,Complex.mul_re]
    rw [e]
    linarith only [DaviesMFHeis.lemma_3_22 β hβ n (by omega)]
