-- Prove2me | solution 1 for QPSpinProfile.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:49:46.945301+00:00
-- url     : https://prove2.me/submissions/bcdf6f56-11d9-43ea-8a63-64678e59374d

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_e7.hex_54.Def_QPSpinProfile_PauliString
import Theorems.hex_e9.hex_2f.Thm_GaussianMatrix_gaussian_concentration_vector
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_26.hex_1c.Def_QPSpinProfile_marg
import Definitions.hex_6b.hex_67.Def_HighDimProb_Concentration_SubgaussianNorm_v2
import Definitions.hex_28.hex_74.Def_HighDimProb_Chaining_CoveringNumber
import Definitions.hex_78.hex_6f.Def_HighDimProb_Chaining_ProcessESup
import Theorems.hex_10.hex_12.Thm_HighDimProb_RandomProcesses_gaussian_pi_integration_by_parts

section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace QPSpinProfile.Dev.TN

variable {n : Type} [Fintype n] [DecidableEq n]

/-- spectral functional calculus -/
noncomputable def S (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((f i : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ)

theorem S_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) : A = S A hA hA.eigenvalues := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  simpa [S, Function.comp_def] using hs

theorem S_mul (A : Matrix n n ℂ) (hA : A.IsHermitian) (f g : n → ℝ) :
    S A hA f * S A hA g = S A hA (fun i => f i * g i) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  calc _ = (hA.eigenvectorUnitary : Matrix n n ℂ) * (diagonal (fun i => ((f i : ℝ) : ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)) *
          diagonal (fun i => ((g i : ℝ) : ℂ))) * star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one, diagonal_mul_diagonal]
        simp

theorem S_trace (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) :
    (S A hA f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]
  simp

theorem S_posSemidef (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (S A hA f).PosSemidef := by
  unfold S
  have h := Matrix.PosSemidef.mul_mul_conjTranspose_same
    (A := diagonal (fun i => ((f i : ℝ) : ℂ)))
    (by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hf i) (hA.eigenvectorUnitary : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using h

theorem traceNorm_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold WildeQIT.traceNorm
  have hB : 0 ≤ S A hA (fun i => |hA.eigenvalues i|) :=
    Matrix.nonneg_iff_posSemidef.mpr (S_posSemidef A hA _ (fun i => abs_nonneg _))
  have hAA : Aᴴ * A = S A hA (fun i => |hA.eigenvalues i|) * S A hA (fun i => |hA.eigenvalues i|) := by
    have h1 := S_mul A hA hA.eigenvalues hA.eigenvalues
    rw [← S_eq] at h1
    rw [S_mul, hA.eq, h1]
    congr 2
    funext i
    simp [abs_mul_abs_self]
  have hAA0 : 0 ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  have hsq : CFC.sqrt (Aᴴ * A) = S A hA (fun i => |hA.eigenvalues i|) := by
    rw [CFC.sqrt_eq_iff (Aᴴ * A) _ hAA0 hB]
    exact hAA.symm
  rw [hsq, S_trace]
  simp


end QPSpinProfile.Dev.TN
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Pauli

open Matrix QPSpinProfile

theorem pm_herm (a : Fin 4) (x y : Fin 2) : star (pauliMat a y x) = pauliMat a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauliMat]

theorem pm_sq (a : Fin 4) (x z : Fin 2) :
    ∑ y, pauliMat a x y * pauliMat a y z = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [pauliMat, Fin.sum_univ_two, Matrix.one_apply]

theorem mat_herm {n p : ℕ} (P : PauliString n p) : P.mat.IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, PauliString.mat, of_apply]
  rw [star_prod]
  exact Finset.prod_congr rfl fun i _ => pm_herm _ _ _

theorem mat_sq {n p : ℕ} (P : PauliString n p) : P.mat * P.mat = 1 := by
  ext x z
  simp only [mul_apply, PauliString.mat, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (P.1 i) (x i) b * pauliMat (P.1 i) b (z i))]
  simp only [pm_sq]
  rw [Finset.prod_boole, one_apply]
  simp [funext_iff]

theorem card_supp_eq {n p : ℕ} (I : Finset (Fin n)) :
    (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card ≤ 3 ^ I.card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun P : PauliString n p => P.supp = I))
    (t := (Fintype.piFinset (fun _ : I => (Finset.univ.erase (0 : Fin 4)))))
    (f := fun P i => P.1 i.1) (by
      intro P hP
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      intro i
      have hi : i.1 ∈ P.supp := hP.symm ▸ i.2
      simpa [PauliString.supp] using hi) (by
      intro P hP Q hQ hPQ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact congrFun hPQ ⟨i, hi⟩
      · have h1 : i ∉ P.supp := hP.symm ▸ hi
        have h2 : i ∉ Q.supp := hQ.symm ▸ hi
        simp [PauliString.supp] at h1 h2
        rw [h1, h2])
  refine h.trans ?_
  simp [Fintype.card_piFinset]

theorem supp_card {n p : ℕ} (P : PauliString n p) : P.supp.card = p := P.2

end QPSpinProfile.Dev.Pauli
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Gauss

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {ι : Type} [Fintype ι]

noncomputable abbrev γ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-- the linear Gaussian functional -/
noncomputable def lin (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : ℝ := ∑ i, t i * g i

theorem lin_eq_inner (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : lin t g = ⟪t, WithLp.toLp 2 g⟫ := by
  rw [PiLp.inner_apply]
  unfold lin
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- supremum of the Gaussian functional over a set -/
noncomputable def G (S : Set (EuclideanSpace ℝ ι)) (g : ι → ℝ) : ℝ :=
  sSup ((fun t => lin t g) '' S)

theorem lin_le (t : EuclideanSpace ℝ ι) (x y : ι → ℝ) :
    lin t x - lin t y ≤ ‖t‖ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  have h : lin t x - lin t y = ⟪t, WithLp.toLp 2 (x - y)⟫ := by
    rw [lin_eq_inner, lin_eq_inner, WithLp.toLp_sub, inner_sub_right]
  rw [h]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq (WithLp.toLp 2 (x - y))]
  simp

theorem bdd (S : Set (EuclideanSpace ℝ ι)) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R) (g : ι → ℝ) :
    BddAbove ((fun t => lin t g) '' S) := by
  refine ⟨R * ‖WithLp.toLp 2 g‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [lin_eq_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hS t ht) (norm_nonneg _))

theorem le_G (S : Set (EuclideanSpace ℝ ι)) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R) (g : ι → ℝ)
    (t : EuclideanSpace ℝ ι) (ht : t ∈ S) : lin t g ≤ G S g :=
  le_csSup (bdd S R hS g) ⟨t, ht, rfl⟩

theorem G_lip (S : Set (EuclideanSpace ℝ ι)) (hne : S.Nonempty) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R)
    (x y : ι → ℝ) : |G S x - G S y| ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  have key : ∀ x y : ι → ℝ, G S x - G S y ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := lin_le t x y
    have h2 : ‖t‖ * Real.sqrt (∑ i, (x i - y i) ^ 2) ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) :=
      mul_le_mul_of_nonneg_right (hS t ht) (Real.sqrt_nonneg _)
    have h3 := le_G S R hS y t ht
    dsimp only
    linarith
  rw [abs_sub_le_iff]
  refine ⟨key x y, ?_⟩
  have := key y x
  have e : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rwa [e] at this

theorem G_integrable (S : Set (EuclideanSpace ℝ ι)) (hne : S.Nonempty) (R : ℝ) (hR : 0 < R)
    (hS : ∀ t ∈ S, ‖t‖ ≤ R) : Integrable (G S) (γ ι) :=
  (GaussianMatrix.gaussian_concentration_vector (G S) R hR (G_lip S hne R hS) 0 le_rfl).1

end QPSpinProfile.Dev.Gauss
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Energy

open Matrix MeasureTheory QPSpinProfile
open QPSpinProfile.Dev.Pauli QPSpinProfile.Dev.Gauss
open scoped ComplexOrder

variable (n p : ℕ)

noncomputable def cst : ℝ := (Real.sqrt (n.choose p : ℝ))⁻¹

/-- embed a profile-like function into Euclidean space with the canonical norm -/
noncomputable def emb (f : PauliString n p → ℝ) : EuclideanSpace ℝ (PauliString n p) :=
  WithLp.toLp 2 (fun P => cst n p * f P)

noncomputable def av (ρ : Matrix (Qubits n) (Qubits n) ℂ) : EuclideanSpace ℝ (PauliString n p) :=
  emb n p (profile p ρ)

theorem emb_apply (f : PauliString n p → ℝ) (P : PauliString n p) :
    emb n p f P = cst n p * f P := rfl

theorem cst_sq : cst n p ^ 2 = (n.choose p : ℝ)⁻¹ := by
  unfold cst
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem norm_emb_sq (f : PauliString n p → ℝ) :
    ‖emb n p f‖ ^ 2 = (n.choose p : ℝ)⁻¹ * ∑ P, f P ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [emb_apply, mul_pow, cst_sq]

theorem energy_eq (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    energy ρ g = lin (av n p ρ) g := by
  unfold energy hamiltonian lin av
  rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, emb_apply]
  unfold profile cst
  ring

/-- trace of a product of positive semidefinite matrices is nonnegative -/
theorem trace_mul_nonneg {d : Type} [Fintype d] [DecidableEq d] (M ρ : Matrix d d ℂ)
    (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (trace (M * ρ)).re := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d d ℂ, ρ = Bᴴ * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact (CStarAlgebra.nonneg_iff_eq_star_mul_self).1 hρ.nonneg
  rw [hB, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  exact (Complex.le_def.1 this).1

theorem abs_profile_le (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (P : PauliString n p) : |profile p ρ P| ≤ 1 := by
  have key : ∀ M : Matrix (Qubits n) (Qubits n) ℂ, Mᴴ = M → M * M = 1 → 0 ≤ (trace ((1 - M) * ρ)).re := by
    intro M hh hs
    have h : (1 - M).PosSemidef := by
      have e : (1 - M) = (1/2 : ℝ) • ((1 - M)ᴴ * (1 - M)) := by
        rw [conjTranspose_sub, conjTranspose_one, hh]
        have : (1 - M) * (1 - M) = (1 - M) + (1 - M) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hs, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one]
          abel
        rw [this, ← two_smul ℝ (1 - M), smul_smul]
        norm_num
      rw [e]
      exact (posSemidef_conjTranspose_mul_self (1 - M)).smul (by norm_num : (0:ℝ) ≤ 1/2)
    exact trace_mul_nonneg _ _ h hρ.1
  have h1 := key P.mat (mat_herm P).eq (mat_sq P)
  have h2 := key (-P.mat) (by rw [conjTranspose_neg, (mat_herm P).eq]) (by rw [neg_mul_neg, mat_sq])
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, hρ.2, Complex.sub_re, Complex.one_re] at h1
  rw [sub_neg_eq_add, Matrix.add_mul, trace_add, Matrix.one_mul, hρ.2, Complex.add_re,
    Complex.one_re] at h2
  unfold profile
  rw [abs_le]
  constructor <;> linarith

end QPSpinProfile.Dev.Energy
end

section
set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QPSpinProfile.Dev.L29a

open QPSpinProfile QPSpinProfile.Dev.TN QPSpinProfile.Dev.Pauli

theorem pauli_complete (a b a' b' : Fin 2) :
    ∑ c : Fin 4, pauliMat c a b * star (pauliMat c a' b') =
      (if a = a' then (1:ℂ) else 0) * (if b = b' then 1 else 0) * 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Fin.sum_univ_succ, pauliMat, Matrix.one_apply] <;> norm_num

section Parseval
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def pm (c : ι → Fin 4) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, pauliMat (c i) (x i) (y i)

theorem complete (x y x' y' : ι → Fin 2) :
    ∑ c : ι → Fin 4, pm c x y * star (pm c x' y') =
      if x = x' ∧ y = y' then (2:ℂ) ^ Fintype.card ι else 0 := by
  have e : ∑ c : ι → Fin 4, pm c x y * star (pm c x' y') =
      ∏ i, ∑ c : Fin 4, pauliMat c (x i) (y i) * star (pauliMat c (x' i) (y' i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [pm, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]
  rw [e]
  simp only [pauli_complete, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Fintype.prod_boole, Fintype.prod_boole]
  simp only [← funext_iff]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

theorem parseval (A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    ∑ c : ι → Fin 4, ‖(pm c * A).trace‖ ^ 2 =
      2 ^ Fintype.card ι * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  have key : ∑ c : ι → Fin 4, (pm c * A).trace * star (pm c * A).trace =
      (2:ℂ) ^ Fintype.card ι * ∑ y, ∑ x, A y x * star (A y x) := by
    have e1 : ∀ c : ι → Fin 4, (pm c * A).trace = ∑ p : (ι → Fin 2) × (ι → Fin 2),
        pm c p.1 p.2 * A p.2 p.1 := by
      intro c
      rw [Fintype.sum_prod_type]
      simp [Matrix.trace, Matrix.mul_apply]
    simp only [e1, star_sum, Finset.sum_mul_sum, star_mul']
    rw [Finset.sum_comm]
    have e2 : ∀ p : (ι → Fin 2) × (ι → Fin 2),
        ∑ c : ι → Fin 4, ∑ p' : (ι → Fin 2) × (ι → Fin 2),
          pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1)) =
        (2:ℂ) ^ Fintype.card ι * (A p.2 p.1 * star (A p.2 p.1)) := by
      intro p
      rw [Finset.sum_comm]
      have e3 : ∀ p' : (ι → Fin 2) × (ι → Fin 2),
          ∑ c : ι → Fin 4, pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1)) =
          if p' = p then (2:ℂ) ^ Fintype.card ι * (A p.2 p.1 * star (A p.2 p.1)) else 0 := by
        intro p'
        have : ∑ c : ι → Fin 4, pm c p.1 p.2 * A p.2 p.1 * (star (pm c p'.1 p'.2) * star (A p'.2 p'.1))
            = (∑ c : ι → Fin 4, pm c p.1 p.2 * star (pm c p'.1 p'.2)) *
              (A p.2 p.1 * star (A p'.2 p'.1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this, complete]
        by_cases h : p' = p
        · subst h; simp
        · rw [if_neg, if_neg h, zero_mul]
          rintro ⟨h1, h2⟩
          exact h (Prod.ext h1.symm h2.symm)
      simp only [e3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun p _ => e2 p, ← Finset.mul_sum, Fintype.sum_prod_type_right]
  have h : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj']
    push_cast; ring
  simp only [h] at key
  have := congrArg Complex.re key
  simp only [← Complex.ofReal_sum, Complex.ofReal_re] at this
  rw [this]
  have : ((2:ℂ) ^ Fintype.card ι) = (((2:ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]

end Parseval

theorem hs_le {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (hA : A.IsHermitian) :
    ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ WildeQIT.traceNorm A ^ 2 := by
  have h1 : ∑ x, ∑ y, ‖A x y‖ ^ 2 = ((A * A).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have : A y x = star (A x y) := (hA.apply y x).symm
    rw [this, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h2 : A * A = S A hA (fun i => hA.eigenvalues i * hA.eigenvalues i) := by
    rw [← S_mul, ← S_eq]
  rw [h1, h2, S_trace, traceNorm_hermitian A hA, Complex.ofReal_re]
  have : ∀ i, hA.eigenvalues i * hA.eigenvalues i = |hA.eigenvalues i| ^ 2 := by
    intro i; rw [sq_abs, sq]
  simp only [this]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

section Marg
variable {n : ℕ}

theorem trace_marg (I : Finset (Fin n)) (w : Fin n → Fin 4) (hw : ∀ i, i ∉ I → w i = 0)
    (X : Matrix (Qubits n) (Qubits n) ℂ) :
    ((Matrix.of fun x y : Qubits n => ∏ i, pauliMat (w i) (x i) (y i)) * X).trace =
      (pm (fun i : {i // i ∈ I} => w i.1) * marg (fun i => i ∈ I) X).trace := by
  set e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I) (fun _ => Fin 2)).symm with he
  have ev : ∀ (a : {i // i ∈ I} → Fin 2) (c : {i // i ∉ I} → Fin 2),
      e (a, c) = fun s => if h : s ∈ I then a ⟨s, h⟩ else c ⟨s, h⟩ := by
    intro a c; funext s; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply]
  have fac : ∀ a b c d, (∏ i, pauliMat (w i) (e (a, c) i) (e (b, d) i)) =
      pm (fun i : {i // i ∈ I} => w i.1) a b * (if c = d then 1 else 0) := by
    intro a b c d
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
    congr 1
    · simp only [pm, Matrix.of_apply]
      refine Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
      simp [ev, i.2]
    · have : ∀ i : {i // i ∉ I}, pauliMat (w i.1) (e (a, c) i.1) (e (b, d) i.1) =
          if c i = d i then 1 else 0 := by
        intro i
        rw [hw _ i.2]
        simp [ev, i.2, pauliMat, Matrix.one_apply]
      simp only [this]
      rw [Fintype.prod_boole]
      simp only [← funext_iff]
  have lhs : ((Matrix.of fun x y : Qubits n => ∏ i, pauliMat (w i) (x i) (y i)) * X).trace =
      ∑ a, ∑ c, ∑ b, ∑ d, (∏ i, pauliMat (w i) (e (a, c) i) (e (b, d) i)) * X (e (b, d)) (e (a, c)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [lhs]
  simp only [fac]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marg, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [ev]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

theorem marg_density (I : Finset (Fin n)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    (marg (fun i => i ∈ I) ρ).PosSemidef ∧ (marg (fun i => i ∈ I) ρ).trace = 1 := by
  set e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I) (fun _ => Fin 2)).symm with he
  have ev : ∀ (a : {i // i ∈ I} → Fin 2) (c : {i // i ∉ I} → Fin 2),
      e (a, c) = fun s => if h : s ∈ I then a ⟨s, h⟩ else c ⟨s, h⟩ := by
    intro a c; funext s; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply]
  have hm : marg (fun i => i ∈ I) ρ = ∑ z : ({i // i ∉ I} → Fin 2),
      ρ.submatrix (fun x => e (x, z)) (fun x => e (x, z)) := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [marg, Matrix.of_apply, Matrix.submatrix_apply, ev]
  constructor
  · rw [hm]
    exact posSemidef_sum _ fun z _ => hρ.1.submatrix _
  · rw [← hρ.2, hm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp (fun x => ρ x x), Fintype.sum_prod_type]

theorem supp_zero {p : ℕ} (I : Finset (Fin n)) (P : PauliString n p) (hP : P.supp = I) :
    ∀ i, i ∉ I → P.1 i = 0 := by
  intro i hi
  by_contra h
  apply hi
  rw [← hP]
  simpa [PauliString.supp] using h

/-- Pauli Parseval bound on a fixed support -/
theorem sum_supp_sq {p : ℕ} (I : Finset (Fin n)) (hI : I.card = p)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), profile p ρ P ^ 2
      ≤ 2 ^ p := by
  classical
  set A := marg (fun i => i ∈ I) ρ with hA
  have hAd := marg_density I ρ hρ
  rw [← hA] at hAd
  set g : ({i // i ∈ I} → Fin 4) → ℝ := fun c => ‖(pm c * A).trace‖ ^ 2 with hg
  set res : PauliString n p → ({i // i ∈ I} → Fin 4) := fun P i => P.1 i.1 with hres
  have step1 : ∀ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I),
      profile p ρ P ^ 2 ≤ g (res P) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    have e : profile p ρ P = ((pm (res P) * A).trace).re := by
      unfold profile PauliString.mat
      rw [trace_marg I P.1 (supp_zero I P hP.2) ρ]
    rw [e, hg]
    simp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have inj : Set.InjOn res (Finset.univ.filter (fun P : PauliString n p => P.supp = I) : Set _) := by
    intro P hP Q hQ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · exact congrFun h ⟨i, hi⟩
    · rw [supp_zero I P hP i hi, supp_zero I Q hQ i hi]
  have htn : WildeQIT.traceNorm A = 1 := by
    have hh := hAd.1.isHermitian
    rw [traceNorm_hermitian A hh]
    have h1 : ∑ i, |hh.eigenvalues i| = ∑ i, hh.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => abs_of_nonneg (hAd.1.eigenvalues_nonneg i)
    have h2 := hh.trace_eq_sum_eigenvalues
    rw [hAd.2] at h2
    have h3 := congrArg Complex.re h2
    simp only [Complex.one_re, Complex.re_sum] at h3
    rw [h1]
    exact h3.symm
  calc ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), profile p ρ P ^ 2
      ≤ ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), g (res P) :=
        Finset.sum_le_sum step1
    _ = ∑ c ∈ (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).image res, g c :=
        (Finset.sum_image inj).symm
    _ ≤ ∑ c, g c := Finset.sum_le_univ_sum_of_nonneg fun c => by positivity
    _ = 2 ^ p * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
        rw [hg, parseval]
        have : Fintype.card {i // i ∈ I} = p := by rw [Fintype.card_coe]; exact hI
        rw [this]
    _ ≤ 2 ^ p * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hs_le A hAd.1.isHermitian
        rwa [htn, one_pow] at this
    _ = 2 ^ p := mul_one _

end Marg

/-- fibre over a support has at least `3^p` elements -/
theorem le_card_supp {n p : ℕ} (I : Finset (Fin n)) (hI : I.card = p) :
    3 ^ p ≤ (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card := by
  classical
  have hw : ∀ a : I → Fin 3,
      (Finset.univ.filter (fun i => (if h : i ∈ I then (a ⟨i, h⟩).succ else (0 : Fin 4)) ≠ 0)) = I := by
    intro a
    ext i
    by_cases h : i ∈ I <;> simp [h, Fin.succ_ne_zero]
  let f : (I → Fin 3) → PauliString n p := fun a =>
    ⟨fun i => if h : i ∈ I then (a ⟨i, h⟩).succ else 0, by rw [hw a]; exact hI⟩
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (I → Fin 3)))
    (t := Finset.univ.filter (fun P : PauliString n p => P.supp = I)) (f := f) (by
      intro a _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hw a⟩) (by
      intro a _ b _ hab
      funext i
      have := congrFun (congrArg Subtype.val hab) i.1
      simp only [f, dif_pos i.2] at this
      exact Fin.succ_injective _ this)
  simpa [hI] using h

theorem card_fibre {n p : ℕ} (I : Finset (Fin n)) (hI : I.card = p) :
    (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card = 3 ^ p :=
  le_antisymm (hI ▸ card_supp_eq I) (le_card_supp I hI)

theorem sum_fibre {n p : ℕ} (F : PauliString n p → ℝ) :
    ∑ P : PauliString n p, F P = ∑ I ∈ Finset.univ.powersetCard p,
      ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), F P := by
  refine (Finset.sum_fiberwise_of_maps_to (g := fun P : PauliString n p => P.supp) (fun P _ => ?_) F).symm
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, supp_card P⟩

theorem card_eq (n p : ℕ) : (Fintype.card (PauliString n p) : ℝ) = 3 ^ p * n.choose p := by
  have h := sum_fibre (n := n) (p := p) (fun _ => (1 : ℝ))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  rw [h]
  have : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
      ∑ _P ∈ Finset.univ.filter (fun P : PauliString n p => P.supp = I), (1:ℝ) = 3 ^ p := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fibre I hI.2]
    push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem sum_sq_le {n p : ℕ} (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ∑ P : PauliString n p, profile p ρ P ^ 2 ≤ 2 ^ p * n.choose p := by
  rw [sum_fibre]
  refine (Finset.sum_le_sum (g := fun _ => (2:ℝ) ^ p) fun I hI => ?_).trans (le_of_eq ?_)
  · rw [Finset.mem_powersetCard] at hI
    exact sum_supp_sq I hI.2 ρ hρ
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]

/- ### commutation signs -/

def eps (a b : Fin 4) : ℝ := if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then -1 else 1

theorem pm_conj (a b : Fin 4) (x w : Fin 2) :
    ∑ z, (∑ y, pauliMat a x y * pauliMat b y z) * pauliMat a z w
      = (eps a b : ℂ) * pauliMat b x w := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases w <;>
    simp [eps, pauliMat, Fin.sum_univ_two, Matrix.one_apply]

variable {n p : ℕ}

noncomputable def sg (P Q : PauliString n p) : ℝ := ∏ i, eps (P.1 i) (Q.1 i)

theorem mat_mul_apply (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (x z : Qubits n) :
    ∑ y : Qubits n, (∏ i, A i (x i) (y i)) * (∏ i, B i (y i) (z i))
      = ∏ i, ∑ b, A i (x i) b * B i b (z i) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem conj_mat (P Q : PauliString n p) : P.mat * Q.mat * P.mat = ((sg P Q : ℝ) : ℂ) • Q.mat := by
  have h1 : P.mat * Q.mat = Matrix.of fun x z : Qubits n =>
      ∏ i, (pauliMat (P.1 i) * pauliMat (Q.1 i)) (x i) (z i) := by
    ext x z
    simp only [mul_apply, PauliString.mat, of_apply]
    exact mat_mul_apply (fun i => pauliMat (P.1 i)) (fun i => pauliMat (Q.1 i)) x z
  ext x w
  rw [h1, Matrix.smul_apply, smul_eq_mul, mul_apply]
  simp only [PauliString.mat, of_apply]
  rw [mat_mul_apply (fun i => pauliMat (P.1 i) * pauliMat (Q.1 i)) (fun i => pauliMat (P.1 i)) x w]
  unfold sg
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [mul_apply]
  exact pm_conj _ _ _ _

noncomputable def acnt (Q : PauliString n p) : ℝ := ∑ P : PauliString n p, (1 - sg P Q) / 2

theorem eps_cases (a b : Fin 4) : eps a b = 1 ∨ eps a b = -1 := by
  unfold eps; split <;> simp

theorem sg_cases (P Q : PauliString n p) : sg P Q = 1 ∨ sg P Q = -1 := by
  unfold sg
  refine Finset.prod_induction _ (fun r : ℝ => r = 1 ∨ r = -1) ?_ (Or.inl rfl)
    (fun i _ => eps_cases _ _)
  rintro a b (ha | ha) (hb | hb) <;> simp [ha, hb]

theorem acnt_nonneg (Q : PauliString n p) : 0 ≤ acnt Q := by
  refine Finset.sum_nonneg fun P _ => ?_
  rcases sg_cases P Q with h | h <;> rw [h] <;> norm_num

theorem acnt_const (Q Q' : PauliString n p) : acnt Q = acnt Q' := by
  classical
  have hc : Fintype.card {i // Q'.1 i ≠ 0} = Fintype.card {i // Q.1 i ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Q.2, Q'.2]
  let σ : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq hc).extendSubtype
  have hσ : ∀ i, Q'.1 i ≠ 0 ↔ Q.1 (σ i) ≠ 0 := by
    intro i
    constructor
    · intro h
      exact (Fintype.equivOfCardEq hc).extendSubtype_mem i h
    · intro h h'
      exact (Fintype.equivOfCardEq hc).extendSubtype_not_mem i (not_not.2 h') h
  have hτ : ∀ i, ∃ τ : Equiv.Perm (Fin 4), τ 0 = 0 ∧ τ (Q.1 (σ i)) = Q'.1 i := by
    intro i
    by_cases h : Q'.1 i = 0
    · have h' : Q.1 (σ i) = 0 := by
        by_contra hh
        exact ((hσ i).2 hh) h
      exact ⟨1, rfl, by rw [h', h]; rfl⟩
    · have h' : Q.1 (σ i) ≠ 0 := (hσ i).1 h
      refine ⟨Equiv.swap (Q.1 (σ i)) (Q'.1 i), Equiv.swap_apply_of_ne_of_ne h'.symm (Ne.symm h), ?_⟩
      exact Equiv.swap_apply_left _ _
  choose τ hτ0 hτQ using hτ
  have hz : ∀ i a, τ i a = 0 ↔ a = 0 := by
    intro i a
    constructor
    · intro h
      exact (τ i).injective (h.trans (hτ0 i).symm)
    · rintro rfl; exact hτ0 i
  let Φ : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    (Equiv.arrowCongr σ.symm (Equiv.refl _)).trans (Equiv.piCongrRight τ)
  have hΦ : ∀ w i, Φ w i = τ i (w (σ i)) := by
    intro w i
    simp [Φ, Equiv.arrowCongr]
  have hwt : ∀ w : Fin n → Fin 4, (Finset.univ.filter (fun i => w i ≠ 0)).card = p ↔
      (Finset.univ.filter (fun i => Φ w i ≠ 0)).card = p := by
    intro w
    have : (Finset.univ.filter (fun i => Φ w i ≠ 0)).card
        = (Finset.univ.filter (fun i => w i ≠ 0)).card := by
      refine Finset.card_equiv σ fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΦ]
      exact not_congr (hz _ _)
    rw [this]
  let Ψ : PauliString n p ≃ PauliString n p := Φ.subtypeEquiv hwt
  have hsg : ∀ P, sg (Ψ P) Q' = sg P Q := by
    intro P
    unfold sg
    rw [← Equiv.prod_comp σ (fun i => eps (P.1 i) (Q.1 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : (Ψ P).1 i = τ i (P.1 (σ i)) := hΦ _ _
    rw [e1, ← hτQ i]
    unfold eps
    refine if_congr ?_ rfl rfl
    simp only [ne_eq, hz, (τ i).injective.eq_iff]
  unfold acnt
  rw [← Equiv.sum_comp Ψ (fun P => (1 - sg P Q') / 2)]
  simp only [hsg]

theorem sg_disj (P Q : PauliString n p) (h : Disjoint P.supp Q.supp) : sg P Q = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold eps
  rw [if_neg]
  rintro ⟨h1, h2, _⟩
  exact Finset.disjoint_left.1 h (by simpa [PauliString.supp] using h1)
    (by simpa [PauliString.supp] using h2)

theorem card_mem (i : Fin n) (hp : 1 ≤ p) :
    ((Finset.univ.filter (fun P : PauliString n p => i ∈ P.supp)).card : ℝ)
      ≤ 3 ^ p * (n - 1).choose (p - 1) := by
  classical
  set T := ((Finset.univ : Finset (Fin n)).powersetCard p).filter (fun I => i ∈ I) with hT
  have h1 : Finset.univ.filter (fun P : PauliString n p => i ∈ P.supp)
      ⊆ T.biUnion (fun I => Finset.univ.filter (fun P : PauliString n p => P.supp = I)) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rw [Finset.mem_biUnion]
    refine ⟨P.supp, ?_, by simp⟩
    rw [hT, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, supp_card P⟩, hP.2⟩
  have h2 : T.card ≤ (n - 1).choose (p - 1) := by
    have hc : ((Finset.univ.erase i).powersetCard (p - 1)).card = (n - 1).choose (p - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [← hc]
    refine Finset.card_le_card_of_injOn (fun I => I.erase i) (fun I hI => ?_) (fun I hI J hJ h => ?_)
    · rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_powersetCard] at hI
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
        by rw [Finset.card_erase_of_mem hI.2, hI.1.2]⟩
    · rw [Finset.mem_coe, hT, Finset.mem_filter] at hI hJ
      have h' : I.erase i = J.erase i := h
      rw [← Finset.insert_erase hI.2, ← Finset.insert_erase hJ.2, h']
  have h3 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ (3 ^ p) (by
    intro I hI
    rw [hT, Finset.mem_filter, Finset.mem_powersetCard] at hI
    exact (card_fibre I hI.1.2).le))
  have h4 := h3.trans (Nat.mul_le_mul_right _ h2)
  rw [mul_comm] at h4
  exact_mod_cast h4

theorem acnt_le (Q : PauliString n p) (hp : 1 ≤ p) (hpn : p ≤ n) :
    acnt Q ≤ 3 ^ p * (p:ℝ) ^ 2 * n.choose p / n := by
  classical
  have h1 : acnt Q ≤ ∑ i ∈ Q.supp, ∑ P : PauliString n p, (if i ∈ P.supp then (1:ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases h : Disjoint P.supp Q.supp
    · rw [sg_disj P Q h, sub_self, zero_div]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    · obtain ⟨i, hiP, hiQ⟩ := Finset.not_disjoint_iff.1 h
      have : (1:ℝ) ≤ ∑ i ∈ Q.supp, (if i ∈ P.supp then (1:ℝ) else 0) := by
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => by split <;> norm_num) hiQ)
        rw [if_pos hiP]
      refine le_trans ?_ this
      rcases sg_cases P Q with h' | h' <;> rw [h'] <;> norm_num
  have h2 : ∀ i ∈ Q.supp, ∑ P : PauliString n p, (if i ∈ P.supp then (1:ℝ) else 0)
      ≤ 3 ^ p * (n - 1).choose (p - 1) := by
    intro i _
    rw [Finset.sum_boole]
    exact card_mem i hp
  have h3 := h1.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, supp_card, nsmul_eq_mul] at h3
  refine h3.trans (le_of_eq ?_)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : n * (n - 1).choose (p - 1) = n.choose p * p := by
    have := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hp] at this
  have key' : (n:ℝ) * (n - 1).choose (p - 1) = n.choose p * p := by exact_mod_cast key
  rw [eq_div_iff hn.ne']
  linear_combination ((p:ℝ) * 3 ^ p) * key'

end QPSpinProfile.Dev.L29a
end

section
set_option autoImplicit false

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace QPSpinProfile.Dev.L29b

open QPSpinProfile.Dev.TN
open NormedSpace (exp)

/- ### scalar inequalities -/

theorem h3 (d : ℝ) (hd : 0 ≤ d) : 0 ≤ Real.exp d * (d^2 - 6*d + 12) - d^2 - 6*d - 12 := by
  have mono : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, 0 ≤ x → 0 ≤ f' x) → f 0 = 0 →
      ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f f' hf hf' h0 x hx
    have : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).hasDerivWithinAt) (fun y hy => hf' y ?_)
      rw [interior_Ici] at hy
      exact le_of_lt hy
    have := this Set.self_mem_Ici hx hx
    rwa [h0] at this
  have d2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x * (x^2 - 2*x + 2) - 2 := by
    refine mono _ (fun x => Real.exp x * x^2) (fun x => ?_) (fun x _ => by positivity) (by simp)
    have h := ((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 2)).add_const 2)).sub_const 2
    refine h.congr_deriv ?_
    simp [id]; ring
  have d1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x * (x^2 - 4*x + 6) - 2*x - 6 := by
    refine mono _ (fun x => Real.exp x * (x^2 - 2*x + 2) - 2) (fun x => ?_) d2 (by simp)
    have h := (((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 4)).add_const 6)).sub
        ((hasDerivAt_id x).const_mul 2)).sub_const 6
    refine h.congr_deriv ?_
    simp [id]; ring
  refine mono (fun x => Real.exp x * (x^2 - 6*x + 12) - x^2 - 6*x - 12)
    (fun x => Real.exp x * (x^2 - 4*x + 6) - 2*x - 6) (fun x => ?_) d1 (by simp) d hd
  have h := ((((Real.hasDerivAt_exp x).mul
    (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 6)).add_const 12)).sub
      (hasDerivAt_pow 2 x)).sub ((hasDerivAt_id x).const_mul 6)).sub_const 12
  refine h.congr_deriv ?_
  simp [id]; ring

noncomputable def LM (x y : ℝ) : ℝ := ∫ s in (0:ℝ)..1, Real.exp ((1 - s) * x + s * y)

theorem LM_symm (x y : ℝ) : LM x y = LM y x := by
  unfold LM
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun s => Real.exp ((1 - s) * x + s * y)) 1
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 1; ring

theorem LM_nonneg (x y : ℝ) : 0 ≤ LM x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le

theorem LM_le (x y : ℝ) : LM x y ≤ (Real.exp x + Real.exp y) / 2 := by
  have h : LM x y ≤ ∫ s in (0:ℝ)..1, (Real.exp x + s * (Real.exp y - Real.exp x)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0:ℝ) ≤ 1 - s by linarith [hs.2]) hs.1 (show (1 - s) + s = 1 by ring)
    simp only [smul_eq_mul] at this
    linarith
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, integral_id]
  simp; ring

theorem LM_ge_aux (x y : ℝ) (hxy : x ≤ y) :
    (Real.exp x + Real.exp y) / 2 - (Real.exp x - Real.exp y) * (x - y) / 12 ≤ LM x y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · have : LM x x = Real.exp x := by
      unfold LM
      have : ∀ s : ℝ, (1 - s) * x + s * x = x := fun s => by ring
      simp [this]
    rw [this]; linarith
  · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by ring⟩
    have hd : 0 < d := by linarith
    have hL : LM x (x + d) = Real.exp x * ((Real.exp d - 1) / d) := by
      unfold LM
      have e : ∀ s : ℝ, Real.exp ((1 - s) * x + s * (x + d)) = Real.exp x * Real.exp (d * s) := by
        intro s
        rw [← Real.exp_add]; congr 1; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hd.ne',
        integral_exp]
      simp [div_eq_inv_mul]
    rw [hL, Real.exp_add]
    have key := h3 d hd.le
    have e2 : (Real.exp x + Real.exp x * Real.exp d) / 2
          - (Real.exp x - Real.exp x * Real.exp d) * (x - (x + d)) / 12
        = Real.exp x * ((Real.exp d + 1) / 2 - (Real.exp d - 1) * d / 12) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [le_div_iff₀ hd]
    nlinarith [key]

theorem LM_ge (x y : ℝ) :
    (Real.exp x + Real.exp y) / 2 - (Real.exp x - Real.exp y) * (x - y) / 12 ≤ LM x y := by
  rcases le_total x y with h | h
  · exact LM_ge_aux x y h
  · have := LM_ge_aux y x h
    rw [LM_symm]
    linarith

/- ### derivative of the exponential -/

section deriv

variable {d : Type} [Fintype d] [DecidableEq d]

theorem exp_cont : Continuous (fun X : Matrix d d ℂ => exp X) := by
  letI : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

theorem exp_sub_exp (X Y : Matrix d d ℂ) :
    exp Y - exp X = ∫ s in (0:ℝ)..1, exp (s • Y) * (Y - X) * exp ((1 - s) • X) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • Y) * exp ((1 - s) • X))
      (exp (s • Y) * (Y - X) * exp ((1 - s) • X)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => exp (s • Y)) (exp (s • Y) * Y) s :=
      hasDerivAt_exp_smul_const Y s
    have h2 : HasDerivAt (fun s : ℝ => exp ((1 - s) • X)) (-(X * exp ((1 - s) • X))) s := by
      have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (1 - s)).scomp s
        ((hasDerivAt_id s).const_sub 1)
      simpa [Function.comp_def] using h
    refine (h1.mul h2).congr_deriv ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg]
  have hc : Continuous (fun s : ℝ => exp (s • Y) * (Y - X) * exp ((1 - s) • X)) :=
    ((exp_cont.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_cont.comp ((continuous_const.sub continuous_id).smul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp

noncomputable def trRe (M : Matrix d d ℂ) : Matrix d d ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ((M * X).trace).re
      map_add' := fun X Y => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun c X => by simp [trace_smul] }

theorem trRe_apply (M X : Matrix d d ℂ) : trRe M X = ((M * X).trace).re := rfl

theorem hasDerivAt_tr (M A B : Matrix d d ℂ) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => ((M * exp (A + t • B)).trace).re)
      (∫ s in (0:ℝ)..1,
        ((M * (exp (s • (A + t0 • B)) * B * exp ((1 - s) • (A + t0 • B)))).trace).re) t0 := by
  set X := A + t0 • B with hX
  set F : ℝ → ℝ → ℝ := fun t s =>
    trRe M (exp (s • (A + t • B)) * B * exp ((1 - s) • X)) with hF
  have hc : Continuous (Function.uncurry F) := by
    refine (trRe M).continuous.comp (Continuous.mul (Continuous.mul ?_ continuous_const) ?_)
    · exact exp_cont.comp (continuous_snd.smul
        (continuous_const.add (continuous_fst.smul continuous_const)))
    · exact exp_cont.comp ((continuous_const.sub continuous_snd).smul continuous_const)
  have hI : Continuous (fun t => ∫ s in (0:ℝ)..1, F t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have key : ∀ t, ((M * exp (A + t • B)).trace).re - ((M * exp X).trace).re
      = (t - t0) * ∫ s in (0:ℝ)..1, F t s := by
    intro t
    rw [← trRe_apply, ← trRe_apply, ← map_sub, exp_sub_exp]
    have e : (A + t • B) - X = (t - t0) • B := by
      rw [hX, sub_smul]; abel
    rw [e]
    have hc' : Continuous (fun s : ℝ =>
        exp (s • (A + t • B)) * ((t - t0) • B) * exp ((1 - s) • X)) :=
      ((exp_cont.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
        (exp_cont.comp ((continuous_const.sub continuous_id).smul continuous_const))
    rw [← (trRe M).intervalIntegral_comp_comm (hc'.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hF]
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_eq_mul]
  have goal : HasDerivAt (fun t : ℝ => ((M * exp (A + t • B)).trace).re)
      (∫ s in (0:ℝ)..1, F t0 s) t0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hI.tendsto t0).mono_left nhdsWithin_le_nhds).congr' ?_
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    rw [slope_def_field, ← hX, key t]
    have : t - t0 ≠ 0 := sub_ne_zero.2 ht
    field_simp
  exact goal

end deriv

/- ### spectral formulas -/

section spectral

variable {d : Type} [Fintype d] [DecidableEq d]
variable (H : Matrix d d ℂ) (hH : H.IsHermitian)

include hH

theorem exp_S (f : d → ℝ) : exp (S H hH f) = S H hH (fun i => Real.exp (f i)) := by
  have h := Matrix.exp_units_conj (Unitary.toUnits hH.eigenvectorUnitary)
    (diagonal (fun i => ((f i : ℝ) : ℂ)))
  have e1 : ((Unitary.toUnits hH.eigenvectorUnitary : (Matrix d d ℂ)ˣ) : Matrix d d ℂ)
      = (hH.eigenvectorUnitary : Matrix d d ℂ) := rfl
  have e2 : (((Unitary.toUnits hH.eigenvectorUnitary)⁻¹ : (Matrix d d ℂ)ˣ) : Matrix d d ℂ)
      = star (hH.eigenvectorUnitary : Matrix d d ℂ) := rfl
  rw [e1, e2, Matrix.exp_diagonal] at h
  unfold S
  rw [h]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem smul_S (s : ℝ) : s • H = S H hH (fun i => s * hH.eigenvalues i) := by
  conv_lhs => rw [S_eq H hH]
  unfold S
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3
  funext i
  simp

theorem exp_smul (s : ℝ) : exp (s • H) = S H hH (fun i => Real.exp (s * hH.eigenvalues i)) := by
  rw [smul_S H hH s, exp_S]

noncomputable def Q (P : Matrix d d ℂ) : Matrix d d ℂ :=
  star (hH.eigenvectorUnitary : Matrix d d ℂ) * P * (hH.eigenvectorUnitary : Matrix d d ℂ)

noncomputable def w (P : Matrix d d ℂ) (i j : d) : ℝ := Complex.normSq (Q H hH P i j)

theorem Q_herm (P : Matrix d d ℂ) (hP : P.IsHermitian) : (Q H hH P).IsHermitian := by
  unfold Q
  rw [star_eq_conjTranspose]
  exact isHermitian_conjTranspose_mul_mul _ hP

theorem w_symm (P : Matrix d d ℂ) (hP : P.IsHermitian) (i j : d) : w H hH P i j = w H hH P j i := by
  unfold w
  rw [← (Q_herm H hH P hP).apply i j, Complex.star_def, Complex.normSq_conj]

theorem Q_mul_star (P : Matrix d d ℂ) (hP : P.IsHermitian) (i j : d) :
    Q H hH P i j * Q H hH P j i = ((w H hH P i j : ℝ) : ℂ) := by
  unfold w
  rw [← (Q_herm H hH P hP).apply j i, Complex.star_def, Complex.mul_conj]

theorem w_row (P : Matrix d d ℂ) (hP : P.IsHermitian) (hP2 : P * P = 1) (i : d) :
    ∑ j, w H hH P i j = 1 := by
  have hu : (hH.eigenvectorUnitary : Matrix d d ℂ) * star (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  have hu' : star (hH.eigenvectorUnitary : Matrix d d ℂ) * (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have h : Q H hH P * Q H hH P = 1 := by
    unfold Q
    calc _ = star (hH.eigenvectorUnitary : Matrix d d ℂ) * (P *
          ((hH.eigenvectorUnitary : Matrix d d ℂ) * star (hH.eigenvectorUnitary : Matrix d d ℂ)) * P)
          * (hH.eigenvectorUnitary : Matrix d d ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, Matrix.mul_one, hP2, Matrix.mul_one, hu']
  have h1 := congrFun (congrFun h i) i
  rw [mul_apply, one_apply_eq] at h1
  simp only [Q_mul_star H hH P hP] at h1
  exact_mod_cast h1

theorem trace_PSPS (P : Matrix d d ℂ) (hP : P.IsHermitian) (a b : d → ℝ) :
    ((P * S H hH a * P * S H hH b).trace) = ((∑ i, ∑ j, w H hH P i j * (b i * a j) : ℝ) : ℂ) := by
  set U := (hH.eigenvectorUnitary : Matrix d d ℂ) with hU
  have e : (P * S H hH a * P * S H hH b).trace
      = (Q H hH P * diagonal (fun i => ((a i : ℝ) : ℂ)) * Q H hH P *
          diagonal (fun i => ((b i : ℝ) : ℂ))).trace := by
    unfold S Q
    rw [← hU]
    have : P * (U * diagonal (fun i => ((a i : ℝ) : ℂ)) * star U) * P *
        (U * diagonal (fun i => ((b i : ℝ) : ℂ)) * star U)
        = (P * U * diagonal (fun i => ((a i : ℝ) : ℂ)) * star U * P * U *
            diagonal (fun i => ((b i : ℝ) : ℂ))) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  push_cast
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, ← Q_mul_star H hH P hP]
  ring

noncomputable def Z (β : ℝ) : ℝ := ((exp (β • H)).trace).re

theorem Z_eq (β : ℝ) : Z H β = ∑ i, Real.exp (β * hH.eigenvalues i) := by
  unfold Z
  rw [exp_smul H hH, S_trace, Complex.ofReal_re]

theorem Z_pos [Nonempty d] (β : ℝ) : 0 < Z H β := by
  rw [Z_eq H hH]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbs_density [Nonempty d] (β : ℝ) :
    WildeQIT.IsDensityOperator ((((Z H β)⁻¹ : ℝ) : ℂ) • exp (β • H)) := by
  have hz := Z_pos H hH β
  constructor
  · rw [exp_smul H hH]
    refine (S_posSemidef H hH _ fun _ => (Real.exp_pos _).le).smul ?_
    exact_mod_cast (inv_pos.2 hz).le
  · rw [trace_smul, exp_smul H hH, S_trace, ← Z_eq H hH, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hz.ne', Complex.ofReal_one]

omit hH in
noncomputable def K (β : ℝ) (P : Matrix d d ℂ) : ℝ :=
  ∫ s in (0:ℝ)..1, ((P * (exp (s • (β • H)) * P * exp ((1 - s) • (β • H)))).trace).re

theorem K_eq (β : ℝ) (P : Matrix d d ℂ) (hP : P.IsHermitian) :
    K H β P = ∑ i, ∑ j, w H hH P i j * LM (β * hH.eigenvalues i) (β * hH.eigenvalues j) := by
  unfold K LM
  have e : ∀ s : ℝ, ((P * (exp (s • (β • H)) * P * exp ((1 - s) • (β • H)))).trace).re
      = ∑ i, ∑ j, w H hH P i j *
          Real.exp ((1 - s) * (β * hH.eigenvalues i) + s * (β * hH.eigenvalues j)) := by
    intro s
    rw [smul_smul, smul_smul, exp_smul H hH, exp_smul H hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_PSPS H hH P hP, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    congr 2; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

theorem sum_half (β : ℝ) (P : Matrix d d ℂ) (hP : P.IsHermitian) (hP2 : P * P = 1) :
    ∑ i, ∑ j, w H hH P i j *
      ((Real.exp (β * hH.eigenvalues i) + Real.exp (β * hH.eigenvalues j)) / 2) = Z H β := by
  set e := fun i => Real.exp (β * hH.eigenvalues i) with he
  have h1 : ∑ i, ∑ j, w H hH P i j * e i = ∑ i, e i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, w_row H hH P hP hP2, one_mul]
  have h2 : ∑ i, ∑ j, w H hH P i j * e j = ∑ i, e i := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [w_symm H hH P hP]
  have : ∑ i, ∑ j, w H hH P i j * ((e i + e j) / 2)
      = ((∑ i, ∑ j, w H hH P i j * e i) + ∑ i, ∑ j, w H hH P i j * e j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h1, h2, Z_eq H hH]
  ring

theorem K_nonneg (β : ℝ) (P : Matrix d d ℂ) (hP : P.IsHermitian) : 0 ≤ K H β P := by
  rw [K_eq H hH β P hP]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (Complex.normSq_nonneg _) (LM_nonneg _ _)

theorem K_le (β : ℝ) (P : Matrix d d ℂ) (hP : P.IsHermitian) (hP2 : P * P = 1) :
    K H β P ≤ Z H β := by
  rw [K_eq H hH β P hP, ← sum_half H hH β P hP hP2]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (LM_le _ _) (Complex.normSq_nonneg _)

theorem K_ge (β : ℝ) (P : Matrix d d ℂ) (hP : P.IsHermitian) (hP2 : P * P = 1) :
    Z H β - β / 6 * (((H * exp (β • H)).trace).re - ((P * H * P * exp (β • H)).trace).re)
      ≤ K H β P := by
  set l := hH.eigenvalues with hl
  set e := fun i => Real.exp (β * l i) with he
  have hX1 : ((H * exp (β • H)).trace).re = ∑ i, ∑ j, w H hH P i j * (e i * l i) := by
    have : H * exp (β • H) = S H hH (fun i => l i * e i) := by
      rw [exp_smul H hH]
      conv_lhs => arg 1; rw [S_eq H hH]
      rw [S_mul]
    rw [this, S_trace, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, w_row H hH P hP hP2, one_mul, mul_comm]
  have hX2 : ((P * H * P * exp (β • H)).trace).re = ∑ i, ∑ j, w H hH P i j * (e i * l j) := by
    have : P * H * P * exp (β • H) = P * S H hH l * P * S H hH e := by
      rw [exp_smul H hH, hl, ← S_eq H hH]
    rw [this, trace_PSPS H hH P hP, Complex.ofReal_re]
  set X := ∑ i, ∑ j, w H hH P i j * (e i * (β * l i - β * l j)) with hX
  have hXeq : X = β * (((H * exp (β • H)).trace).re - ((P * H * P * exp (β • H)).trace).re) := by
    rw [hX1, hX2, ← Finset.sum_sub_distrib, Finset.mul_sum, hX]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hswap : ∑ i, ∑ j, w H hH P i j * (e j * (β * l j - β * l i)) = X := by
    rw [Finset.sum_comm, hX]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [w_symm H hH P hP]
  have hsq : ∑ i, ∑ j, w H hH P i j * ((e i - e j) * (β * l i - β * l j)) = 2 * X := by
    rw [two_mul]
    nth_rewrite 2 [← hswap]
    rw [hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlow : ∑ i, ∑ j, (w H hH P i j * ((e i + e j) / 2)
        - w H hH P i j * ((e i - e j) * (β * l i - β * l j)) / 12) ≤ K H β P := by
    rw [K_eq H hH β P hP]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (LM_ge (β * l i) (β * l j))
      (show 0 ≤ w H hH P i j from Complex.normSq_nonneg _)
    refine le_trans (le_of_eq ?_) this
    simp only [he]; ring
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at hlow
  rw [hsq] at hlow
  have hh := sum_half H hH β P hP hP2
  rw [← hl] at hh
  have hh' : ∑ i, ∑ j, w H hH P i j * ((e i + e j) / 2) = Z H β := hh
  rw [hh'] at hlow
  refine le_trans (le_of_eq ?_) hlow
  rw [hXeq]; ring

omit hH in
theorem tr_one_deriv (β : ℝ) (P : Matrix d d ℂ) (hH' : H.IsHermitian) :
    (∫ s in (0:ℝ)..1, (((1 : Matrix d d ℂ) * (exp (s • (β • H)) * P * exp ((1 - s) • (β • H)))).trace).re)
      = ((P * exp (β • H)).trace).re := by
  have e : ∀ s : ℝ, (((1 : Matrix d d ℂ) * (exp (s • (β • H)) * P * exp ((1 - s) • (β • H)))).trace).re
      = ((P * exp (β • H)).trace).re := by
    intro s
    rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have : exp ((1 - s) • (β • H)) * exp (s • (β • H)) = exp (β • H) := by
      rw [smul_smul, smul_smul, exp_smul H hH', exp_smul H hH', exp_smul H hH', S_mul]
      congr 1
      funext i
      rw [← Real.exp_add]
      congr 1; ring
    rw [this]
  simp only [e]
  rw [intervalIntegral.integral_const]
  simp

end spectral

end QPSpinProfile.Dev.L29b
end

section
set_option autoImplicit false

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace QPSpinProfile.Dev.L29

open QPSpinProfile QPSpinProfile.Dev.L29a QPSpinProfile.Dev.L29b QPSpinProfile.Dev.Pauli
open QPSpinProfile.Dev.Gauss QPSpinProfile.Dev.Energy
open NormedSpace (exp)

/-- Gaussian integration by parts for a bounded function on a finite product -/
theorem ibp {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f df : (ι → ℝ) → ℝ)
    (hderiv : ∀ (x : ι → ℝ) (t : ℝ),
      HasDerivAt (fun y => f (Function.update x i y)) (df (Function.update x i t)) t)
    (hfc : Continuous f) (hdfc : Continuous df) (C C' : ℝ) (hf : ∀ x, |f x| ≤ C)
    (hdf : ∀ x, |df x| ≤ C') :
    ∫ x, df x ∂(γ ι) = ∫ x, x i * f x ∂(γ ι) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
      omega⟩
  let e : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hmp : MeasurePreserving φ (Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1) (γ ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have happ : ∀ (x : Fin (k+1) → ℝ) (j : Fin (k+1)), φ x (e j) = x j := fun x j =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e x j
  have hupd : ∀ (x : Fin (k+1) → ℝ) (t : ℝ),
      φ (Function.update x (e.symm i) t) = Function.update (φ x) i t := by
    intro x t
    funext q
    obtain ⟨j, rfl⟩ := e.surjective q
    rw [happ]
    by_cases h : j = e.symm i
    · subst h
      rw [Function.update_self, Equiv.apply_symm_apply, Function.update_self]
    · have h' : e j ≠ i := fun c => h (by rw [← c, Equiv.symm_apply_apply])
      rw [Function.update_of_ne h, Function.update_of_ne h', happ]
  have hint : ∀ (F : (ι → ℝ) → ℝ), Continuous F → ∀ B : ℝ, (∀ x, |F x| ≤ B) →
      Integrable F (γ ι) := by
    intro F hF B hB
    exact Integrable.of_bound hF.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hxf : Integrable (fun x => x i * f x) (γ ι) := by
    have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    have h2 : Integrable (fun x : ι → ℝ => x i) (γ ι) :=
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable h1
    exact h2.mul_bdd (c := C) hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
  have hcomp : ∀ F : (ι → ℝ) → ℝ, Integrable F (γ ι) →
      Integrable (fun x => F (φ x)) (Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1) :=
    fun F hF => (hmp.integrable_comp_emb φ.measurableEmbedding).2 hF
  have h := HighDimProb.RandomProcesses.gaussian_pi_integration_by_parts (n := k) (e.symm i)
    (f := fun x => f (φ x)) (df := fun x => df (φ x))
    (fun x t => by
      simp only [hupd]
      exact hderiv (φ x) t)
    (hcomp f (hint f hfc C hf)) (hcomp df (hint df hdfc C' hdf))
    (by
      refine (hcomp _ hxf).congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have := happ x (e.symm i)
      rw [Equiv.apply_symm_apply] at this
      rw [this])
  rw [← hmp.integral_comp' df, ← hmp.integral_comp' (fun x => x i * f x), h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have := happ x (e.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this]

section main

variable (n p : ℕ)

theorem ham_eq (g : PauliString n p → ℝ) :
    hamiltonian n p g = cst n p • ∑ P : PauliString n p, g P • P.mat := by
  unfold hamiltonian cst
  rw [Complex.coe_smul]
  simp only [Complex.coe_smul]

theorem ham_herm (g : PauliString n p → ℝ) : (hamiltonian n p g).IsHermitian := by
  rw [ham_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum, star_trivial]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [conjTranspose_smul, star_trivial, (mat_herm P).eq]

theorem ham_cont : Continuous (fun g => hamiltonian n p g) := by
  simp only [ham_eq]
  have h : Continuous (fun g : PauliString n p → ℝ => ∑ P : PauliString n p, g P • P.mat) :=
    continuous_finsetSum _ fun P _ => (continuous_apply P).smul continuous_const
  exact h.const_smul (cst n p)

theorem ham_update (g : PauliString n p → ℝ) (Q : PauliString n p) (y : ℝ) :
    hamiltonian n p (Function.update g Q y)
      = hamiltonian n p (Function.update g Q 0) + y • (cst n p • Q.mat) := by
  have e : ∀ P : PauliString n p, Function.update g Q y P • P.mat
      = Function.update g Q 0 P • P.mat + (if P = Q then y • Q.mat else 0) := by
    intro P
    by_cases h : P = Q
    · subst h; simp
    · simp [h]
  rw [ham_eq, ham_eq]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ Q (fun _ => y • Q.mat),
    if_pos (Finset.mem_univ _), smul_add, smul_comm (cst n p) y]

variable (β : ℝ)

noncomputable def z (g : PauliString n p → ℝ) : ℝ := Z (hamiltonian n p g) β

noncomputable def f (P : PauliString n p) (g : PauliString n p → ℝ) : ℝ :=
  ((P.mat * exp (β • hamiltonian n p g)).trace).re / z n p β g

noncomputable def Df (P : PauliString n p) (g : PauliString n p → ℝ) : ℝ :=
  K (hamiltonian n p g) β P.mat / z n p β g

noncomputable def En (g : PauliString n p → ℝ) : ℝ :=
  ((hamiltonian n p g * exp (β • hamiltonian n p g)).trace).re / z n p β g

noncomputable def gib (g : PauliString n p → ℝ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (((z n p β g)⁻¹ : ℝ) : ℂ) • exp (β • hamiltonian n p g)

theorem z_pos (g : PauliString n p → ℝ) : 0 < z n p β g := Z_pos _ (ham_herm n p g) _

theorem gib_density (g : PauliString n p → ℝ) : WildeQIT.IsDensityOperator (gib n p β g) :=
  gibbs_density _ (ham_herm n p g) _

theorem trace_gib (M : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    ((M * gib n p β g).trace).re = ((M * exp (β • hamiltonian n p g)).trace).re / z n p β g := by
  unfold gib
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_eq_div]

theorem f_eq (P : PauliString n p) (g : PauliString n p → ℝ) :
    f n p β P g = profile p (gib n p β g) P := by
  unfold f profile
  rw [trace_gib]

theorem En_eq (g : PauliString n p → ℝ) : En n p β g = energy (gib n p β g) g := by
  unfold En energy
  rw [trace_gib]

theorem En_sum (g : PauliString n p → ℝ) :
    En n p β g = cst n p * ∑ P : PauliString n p, g P * f n p β P g := by
  rw [En_eq, energy_eq]
  unfold lin av
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [emb_apply, f_eq]
  ring

theorem f_bound (P : PauliString n p) (g : PauliString n p → ℝ) : |f n p β P g| ≤ 1 := by
  rw [f_eq]
  exact abs_profile_le n p _ (gib_density n p β g) P

theorem Df_nonneg (P : PauliString n p) (g : PauliString n p → ℝ) : 0 ≤ Df n p β P g :=
  div_nonneg (K_nonneg _ (ham_herm n p g) _ _ (mat_herm P)) (z_pos n p β g).le

theorem Df_le (P : PauliString n p) (g : PauliString n p → ℝ) : Df n p β P g ≤ 1 := by
  unfold Df
  rw [div_le_one (z_pos n p β g)]
  exact K_le _ (ham_herm n p g) _ _ (mat_herm P) (mat_sq P)

theorem Df_ge (P : PauliString n p) (g : PauliString n p → ℝ) :
    1 - β / 6 * (En n p β g -
      ((P.mat * hamiltonian n p g * P.mat * exp (β • hamiltonian n p g)).trace).re / z n p β g)
      ≤ Df n p β P g := by
  have h := K_ge _ (ham_herm n p g) β _ (mat_herm P) (mat_sq P)
  have hz := z_pos n p β g
  unfold Df En
  rw [le_div_iff₀ hz]
  refine le_trans (le_of_eq ?_) h
  change _ = z n p β g - _
  field_simp

theorem exp_ham_cont : Continuous (fun g => exp (β • hamiltonian n p g)) :=
  exp_cont.comp ((ham_cont n p).const_smul β)

theorem tr_cont (M : Matrix (Qubits n) (Qubits n) ℂ) :
    Continuous (fun g => ((M * exp (β • hamiltonian n p g)).trace).re) :=
  (trRe M).continuous.comp (exp_ham_cont n p β)

theorem z_cont : Continuous (z n p β) := by
  have := tr_cont n p β 1
  simp only [Matrix.one_mul] at this
  exact this

theorem f_cont (P : PauliString n p) : Continuous (f n p β P) :=
  (tr_cont n p β _).div (z_cont n p β) fun g => (z_pos n p β g).ne'

theorem Df_cont (P : PauliString n p) : Continuous (Df n p β P) := by
  refine Continuous.div ?_ (z_cont n p β) fun g => (z_pos n p β g).ne'
  unfold K
  have hc : Continuous (Function.uncurry fun (g : PauliString n p → ℝ) (s : ℝ) =>
      trRe P.mat (exp (s • (β • hamiltonian n p g)) * P.mat *
        exp ((1 - s) • (β • hamiltonian n p g)))) := by
    have h1 : Continuous (fun q : (PauliString n p → ℝ) × ℝ => β • hamiltonian n p q.1) :=
      ((ham_cont n p).comp continuous_fst).const_smul β
    refine (trRe P.mat).continuous.comp (Continuous.mul (Continuous.mul ?_ continuous_const) ?_)
    · exact exp_cont.comp (continuous_snd.smul h1)
    · exact exp_cont.comp ((continuous_const.sub continuous_snd).smul h1)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

theorem f_deriv (P : PauliString n p) (x : PauliString n p → ℝ) (t : ℝ) :
    HasDerivAt (fun y => f n p β P (Function.update x P y))
      ((β * cst n p) * (Df n p β P (Function.update x P t)
        - f n p β P (Function.update x P t) ^ 2)) t := by
  set A := β • hamiltonian n p (Function.update x P 0) with hA
  set B := (β * cst n p) • P.mat with hB
  have hAB : ∀ y : ℝ, β • hamiltonian n p (Function.update x P y) = A + y • B := by
    intro y
    rw [ham_update, hA, hB, smul_add, smul_comm β y, smul_smul β]
  have hK : ∀ M : Matrix (Qubits n) (Qubits n) ℂ,
      HasDerivAt (fun y => ((M * exp (β • hamiltonian n p (Function.update x P y))).trace).re)
        ((β * cst n p) * ∫ s in (0:ℝ)..1,
          ((M * (exp (s • (β • hamiltonian n p (Function.update x P t))) * P.mat *
            exp ((1 - s) • (β • hamiltonian n p (Function.update x P t))))).trace).re) t := by
    intro M
    simp only [hAB]
    refine (hasDerivAt_tr M A B t).congr_deriv ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hB]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  have hn := hK P.mat
  have hz := hK 1
  rw [tr_one_deriv _ β _ (ham_herm n p _)] at hz
  simp only [Matrix.one_mul] at hz
  have hz' : HasDerivAt (fun y => z n p β (Function.update x P y))
      ((β * cst n p) * ((P.mat * exp (β • hamiltonian n p (Function.update x P t))).trace).re) t := hz
  have h := hn.div hz' (z_pos n p β _).ne'
  refine h.congr_deriv ?_
  unfold Df f K
  have := (z_pos n p β (Function.update x P t)).ne'
  field_simp

theorem f_ibp (P : PauliString n p) :
    ∫ g, g P * f n p β P g ∂(γ (PauliString n p))
      = (β * cst n p) * ∫ g, (Df n p β P g - f n p β P g ^ 2) ∂(γ (PauliString n p)) := by
  rw [← integral_const_mul]
  refine (ibp P (f n p β P) _ (fun x t => f_deriv n p β P x t) (f_cont n p β P)
    (continuous_const.mul ((Df_cont n p β P).sub ((f_cont n p β P).pow 2))) 1
    (|β * cst n p| * 2) (f_bound n p β P) (fun x => ?_)).symm
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [abs_mul]
  suffices |Df n p β P x - f n p β P x ^ 2| ≤ 2 from
    mul_le_mul_of_nonneg_left this (abs_nonneg (β * cst n p))
  have h1 := Df_nonneg n p β P x
  have h2 := Df_le n p β P x
  have h3 : f n p β P x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (f_bound n p β P x)
  have h4 := sq_nonneg (f n p β P x)
  rw [abs_le]
  constructor <;> linarith

theorem bdd_int (F : (PauliString n p → ℝ) → ℝ) (hF : Continuous F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
    Integrable F (γ (PauliString n p)) :=
  Integrable.of_bound hF.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

theorem coord_int (P : PauliString n p) :
    Integrable (fun g => g P * f n p β P g) (γ (PauliString n p)) := by
  have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have h2 : Integrable (fun x : PauliString n p → ℝ => x P) (γ (PauliString n p)) :=
    (measurePreserving_eval (fun _ : PauliString n p => gaussianReal 0 1) P).integrable_comp_of_integrable h1
  exact h2.mul_bdd (c := 1) (f_cont n p β P).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact f_bound n p β P x)

theorem En_int : Integrable (En n p β) (γ (PauliString n p)) := by
  have e : En n p β = fun g => cst n p * ∑ P : PauliString n p, g P * f n p β P g :=
    funext (En_sum n p β)
  rw [e]
  exact (integrable_finsetSum _ fun P _ => coord_int n p β P).const_mul _

theorem sum_conj (Q0 : PauliString n p) (g : PauliString n p → ℝ) :
    ∑ P : PauliString n p, (hamiltonian n p g - P.mat * hamiltonian n p g * P.mat)
      = (2 * acnt Q0) • hamiltonian n p g := by
  have e1 : ∀ P : PauliString n p, hamiltonian n p g - P.mat * hamiltonian n p g * P.mat
      = cst n p • ∑ Q : PauliString n p, (g Q * (1 - sg P Q)) • Q.mat := by
    intro P
    rw [ham_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_mat, Complex.coe_smul, smul_smul, ← sub_smul]
    congr 1; ring
  simp only [e1]
  rw [← Finset.smul_sum, Finset.sum_comm, ham_eq, smul_comm (2 * acnt Q0) (cst n p)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← Finset.sum_smul, smul_smul, ← Finset.mul_sum, acnt_const Q0 Q]
  congr 1
  unfold acnt
  rw [← Finset.sum_div]
  ring

theorem pointwise (Q0 : PauliString n p) (hβ : 0 ≤ β) (g : PauliString n p → ℝ) :
    (3:ℝ) ^ p * n.choose p - β / 3 * acnt Q0 * En n p β g - 2 ^ p * n.choose p
      ≤ ∑ P : PauliString n p, (Df n p β P g - f n p β P g ^ 2) := by
  have h1 : ∑ P : PauliString n p, f n p β P g ^ 2 ≤ 2 ^ p * n.choose p := by
    simp only [f_eq]
    exact sum_sq_le _ (gib_density n p β g)
  set H := hamiltonian n p g with hH
  set E := exp (β • H) with hE
  have h2 : ∑ P : PauliString n p, (En n p β g - ((P.mat * H * P.mat * E).trace).re / z n p β g)
      = 2 * acnt Q0 * En n p β g := by
    have h := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => ((M * E).trace).re / z n p β g)
      (sum_conj n p Q0 g)
    simp only [← hH] at h
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_div, Matrix.smul_mul, trace_smul,
      Complex.smul_re, smul_eq_mul, mul_div_assoc] at h
    unfold En
    rw [← hH, ← hE, ← h]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_div]
  have h3 : ∑ P : PauliString n p,
      (1 - β / 6 * (En n p β g - ((P.mat * H * P.mat * E).trace).re / z n p β g))
      ≤ ∑ P : PauliString n p, Df n p β P g :=
    Finset.sum_le_sum fun P _ => Df_ge n p β P g
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, card_eq] at h3
  rw [Finset.sum_sub_distrib]
  have : β / 6 * (2 * acnt Q0 * En n p β g) = β / 3 * acnt Q0 * En n p β g := by ring
  rw [this] at h3
  linarith

theorem pow_ineq (hp : 3 ≤ p) : (27:ℝ) * 2 ^ p ≤ 8 * 3 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    have : (0:ℝ) ≤ 2 ^ k := by positivity
    nlinarith

theorem mean_energy (hp : 3 ≤ p) (hpn : p ≤ n) :
    Real.sqrt n * Real.sqrt 3 ^ p / (2 * p)
      ≤ ∫ g, En n p (Real.sqrt n / (p * Real.sqrt 3 ^ p)) g ∂(γ (PauliString n p)) := by
  set β := Real.sqrt n / (p * Real.sqrt 3 ^ p) with hβ
  set u := ∫ g, En n p β g ∂(γ (PauliString n p)) with hu
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpr : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hN : (0:ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
  have h3 : (0:ℝ) < Real.sqrt 3 ^ p := by positivity
  have hβ0 : 0 < β := by
    have := Real.sqrt_pos.2 hn
    positivity
  obtain ⟨Q0⟩ : Nonempty (PauliString n p) := by
    rw [← Fintype.card_pos_iff]
    have h := card_eq n p
    have : (0:ℝ) < 3 ^ p * n.choose p := by positivity
    rw [← h] at this
    exact_mod_cast this
  set a := acnt Q0 with ha
  have hc2 : cst n p ^ 2 = (n.choose p : ℝ)⁻¹ := cst_sq n p
  have hDi : ∀ P : PauliString n p,
      Integrable (fun g => Df n p β P g - f n p β P g ^ 2) (γ (PauliString n p)) := by
    intro P
    refine Integrable.sub (bdd_int n p _ (Df_cont n p β P) 1 fun x => ?_)
      (bdd_int n p _ ((f_cont n p β P).pow 2) 1 fun x => ?_)
    · rw [abs_of_nonneg (Df_nonneg n p β P x)]; exact Df_le n p β P x
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (f_bound n p β P x)
  have hu1 : u = β * (n.choose p : ℝ)⁻¹ *
      ∫ g, ∑ P : PauliString n p, (Df n p β P g - f n p β P g ^ 2) ∂(γ (PauliString n p)) := by
    rw [hu]
    simp only [En_sum]
    rw [integral_const_mul, integral_finsetSum _ fun P _ => coord_int n p β P,
      integral_finsetSum _ fun P _ => hDi P]
    simp only [f_ibp]
    rw [← Finset.mul_sum, ← hc2]
    ring
  have hu2 : (3:ℝ) ^ p * n.choose p - β / 3 * a * u - 2 ^ p * n.choose p
      ≤ ∫ g, ∑ P : PauliString n p, (Df n p β P g - f n p β P g ^ 2) ∂(γ (PauliString n p)) := by
    have hi : Integrable (fun g => (3:ℝ) ^ p * n.choose p - β / 3 * a * En n p β g)
        (γ (PauliString n p)) :=
      (integrable_const _).sub ((En_int n p β).const_mul _)
    have h := integral_mono (hi.sub (integrable_const ((2:ℝ) ^ p * n.choose p)))
      (integrable_finsetSum _ fun P _ => hDi P) (fun g => pointwise n p β Q0 hβ0.le g)
    refine le_trans (le_of_eq ?_) h
    simp only [Pi.sub_apply]
    rw [integral_sub hi (integrable_const _), integral_sub (integrable_const _)
      ((En_int n p β).const_mul _), integral_const_mul, integral_const, integral_const]
    simp [hu, integral_const_mul]
  have hu3 : β * ((3:ℝ) ^ p - 2 ^ p) ≤ u + β ^ 2 * a / (3 * n.choose p) * u := by
    have h := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ β * (n.choose p : ℝ)⁻¹ by positivity)
    rw [← hu1] at h
    have e : β * (n.choose p : ℝ)⁻¹ * ((3:ℝ) ^ p * n.choose p - β / 3 * a * u - 2 ^ p * n.choose p)
        = β * ((3:ℝ) ^ p - 2 ^ p) - β ^ 2 * a / (3 * n.choose p) * u := by
      field_simp
      ring
    rw [e] at h
    linarith
  have ha0 : 0 ≤ a := acnt_nonneg Q0
  have hr : β ^ 2 * a / (3 * n.choose p) ≤ 1 / 3 := by
    have h1 := acnt_le Q0 (by omega) hpn
    rw [← ha] at h1
    have h2 : β ^ 2 * a / (3 * n.choose p)
        ≤ β ^ 2 * (3 ^ p * (p:ℝ) ^ 2 * n.choose p / n) / (3 * n.choose p) := by
      gcongr
    refine h2.trans (le_of_eq ?_)
    have hs : (Real.sqrt 3 ^ p) ^ 2 = 3 ^ p := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hβ, div_pow, mul_pow, Real.sq_sqrt hn.le, hs]
    field_simp
  have hr0 : 0 ≤ β ^ 2 * a / (3 * n.choose p) := by positivity
  have hpw := pow_ineq p hp
  have h32 : (0:ℝ) < 3 ^ p := by positivity
  have hpos : 0 < β * ((3:ℝ) ^ p - 2 ^ p) := mul_pos hβ0 (by linarith)
  have hupos : 0 < u := by
    by_contra h
    push Not at h
    have : u + β ^ 2 * a / (3 * n.choose p) * u ≤ 0 :=
      add_nonpos h (mul_nonpos_of_nonneg_of_nonpos hr0 h)
    linarith
  have hu4 : β * ((3:ℝ) ^ p - 2 ^ p) ≤ 4 / 3 * u := by
    have := mul_le_mul_of_nonneg_right hr hupos.le
    linarith
  have hu5 : β * 3 ^ p / 2 ≤ u := by
    have : β * (19 / 27 * 3 ^ p) ≤ β * ((3:ℝ) ^ p - 2 ^ p) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    have : 0 ≤ β * 3 ^ p := by positivity
    linarith
  refine le_trans (le_of_eq ?_) hu5
  have hs : (3:ℝ) ^ p = Real.sqrt 3 ^ p * Real.sqrt 3 ^ p := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [hβ, hs]
  field_simp

def states : Set (Matrix (Qubits n) (Qubits n) ℂ) := {ρ | WildeQIT.IsDensityOperator ρ}

theorem lmax_eq : lambdaMax n p = G (av n p '' states n) := by
  funext g
  unfold lambdaMax G
  rw [Set.image_image]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_image, states, energy_eq]

theorem norm_av (hpn : p ≤ n) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) : ‖av n p ρ‖ ≤ Real.sqrt 2 ^ p := by
  have hN : (0:ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
  have h : ‖av n p ρ‖ ^ 2 ≤ (2:ℝ) ^ p := by
    unfold av
    rw [norm_emb_sq, inv_mul_le_iff₀ hN, mul_comm]
    exact sum_sq_le ρ hρ
  have e : (2 : ℝ) ^ p = (Real.sqrt 2 ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [e] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

theorem tail (hp : 3 ≤ p) (hpn : p ≤ n) :
    γ (PauliString n p) {g | 1 / 4 * Real.sqrt 3 ^ p / p ≤ lambdaMax n p g / Real.sqrt n}ᶜ
      ≤ ENNReal.ofReal (Real.exp (-(Real.sqrt n *
          (Real.sqrt 3 ^ p / (4 * p * Real.sqrt 2 ^ p))) ^ 2 / 2)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hpr : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set R := Real.sqrt 2 ^ p with hR
  have hR0 : 0 < R := by positivity
  set S := av n p '' states n with hS
  have hSR : ∀ t ∈ S, ‖t‖ ≤ R := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact norm_av n p hpn ρ hρ
  set β := Real.sqrt n / (p * Real.sqrt 3 ^ p) with hβ
  have hmem : ∀ g, av n p (gib n p β g) ∈ S := fun g => ⟨_, gib_density n p β g, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem 0⟩
  have hEG : ∀ g, En n p β g ≤ G S g := by
    intro g
    rw [En_eq, energy_eq]
    exact le_G S R hSR g _ (hmem g)
  have hGi := G_integrable S hne R hR0 hSR
  have hmean : Real.sqrt n * Real.sqrt 3 ^ p / (2 * p) ≤ ∫ g, G S g ∂(γ (PauliString n p)) :=
    (mean_energy n p hp hpn).trans (integral_mono (En_int n p β) hGi hEG)
  set t := Real.sqrt n * (Real.sqrt 3 ^ p / (4 * p * R)) with ht
  have ht0 : 0 ≤ t := by positivity
  have hLip : ∀ x y : PauliString n p → ℝ,
      |(-G S x) - (-G S y)| ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    rw [neg_sub_neg, abs_sub_comm]
    exact G_lip S hne R hSR x y
  have hc := (GaussianMatrix.gaussian_concentration_vector (fun g => -G S g) R hR0 hLip t ht0).2
  refine le_trans (measure_mono fun g hg => ?_) hc
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hg ⊢
  rw [integral_neg]
  rw [lmax_eq, ← hS, div_lt_iff₀ hsn] at hg
  have hRt : R * t = Real.sqrt n * Real.sqrt 3 ^ p / (4 * p) := by
    rw [ht]
    field_simp
  have e1 : 1 / 4 * Real.sqrt 3 ^ p / p * Real.sqrt n = Real.sqrt n * Real.sqrt 3 ^ p / (4 * p) := by
    field_simp
  have e2 : Real.sqrt n * Real.sqrt 3 ^ p / (2 * p)
      = 2 * (Real.sqrt n * Real.sqrt 3 ^ p / (4 * p)) := by
    field_simp
    ring
  rw [e1] at hg
  rw [e2] at hmean
  rw [hRt]
  linarith

end main

end QPSpinProfile.Dev.L29

namespace QPSpinProfile

open MeasureTheory Filter Topology

theorem chk_lemma_2_9 : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ p : ℕ, 3 ≤ p →
      Tendsto (fun n : ℕ => gaussMeasure n p
        {g | c₀ * Real.sqrt 3 ^ p / p ≤ lambdaMax n p g / Real.sqrt n}) atTop (𝓝 1) := by
  refine ⟨1 / 4, by norm_num, fun p hp => ?_⟩
  set k := Real.sqrt 3 ^ p / (4 * p * Real.sqrt 2 ^ p) with hk
  have hpr : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hk0 : 0 < k := by positivity
  set b : ℕ → ENNReal := fun n => ENNReal.ofReal (Real.exp (-(Real.sqrt n * k) ^ 2 / 2)) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) * (k ^ 2 / 2)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun n => ?_
    simp only [hb, Function.comp]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 2; ring
  have hlow : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal)) (f := atTop)) hb0
      (Or.inl ENNReal.one_ne_top)
    rwa [tsub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop p] with n hn
    have h := Dev.L29.tail n p hp hn
    haveI : IsProbabilityMeasure (gaussMeasure n p) := by unfold gaussMeasure; infer_instance
    rw [tsub_le_iff_right]
    set s := {g : PauliString n p → ℝ | 1 / 4 * Real.sqrt 3 ^ p / p ≤ lambdaMax n p g / Real.sqrt n}
    have h1 : (1 : ENNReal) ≤ gaussMeasure n p s + gaussMeasure n p sᶜ := by
      rw [← measure_univ (μ := gaussMeasure n p), ← Set.union_compl_self s]
      exact measure_union_le _ _
    exact h1.trans (by gcongr; exact h)
  · refine Eventually.of_forall fun n => ?_
    haveI : IsProbabilityMeasure (gaussMeasure n p) := by unfold gaussMeasure; infer_instance
    exact prob_le_one

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_9 := @QPSpinProfile.chk_lemma_2_9
