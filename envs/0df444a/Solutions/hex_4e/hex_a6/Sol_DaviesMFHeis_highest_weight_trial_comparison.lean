-- Prove2me | solution 1 for DaviesMFHeis.highest_weight_trial_comparison
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:56:57.214749+00:00
-- url     : https://prove2.me/submissions/ccd81cf7-e49d-45d6-af9a-941d6f1d9fb9

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
noncomputable section
set_option maxHeartbeats 3200000
section
namespace Papers.arxiv_2607_21798
section
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl
end Papers.arxiv_2607_21798
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module
private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]
end HeisenbergPort
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]
theorem daviesGen_eq_daviesLinearMap {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ) (β : ℝ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = daviesLinearMap H hH A β := by
  apply LinearMap.ext
  intro X
  rw [daviesGen_action, bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, bohrComponent_subtype]
theorem Lloc_eq_workingDavies (β : ℝ) (n : ℕ+) :
    DaviesMFHeis.Lloc β n = workingDavies n β := by
  unfold DaviesMFHeis.Lloc
  rw [daviesGen_eq_daviesLinearMap]
  simp_rw [spinAt_eq_siteSpin]
  have congH {H K : MFHeisGibbs.Op n} (h : H = K) (hH : H.IsHermitian)
      (hK : K.IsHermitian) (J : Fin (n : ℕ) × Fin 3 → MFHeisGibbs.Op n) :
      daviesLinearMap H hH J β = daviesLinearMap K hK J β := by subst K; rfl
  rw [congH (Hn_eq_workingHamiltonian n) _ (hamiltonians_isHermitian n).2]
  apply LinearMap.ext
  intro X
  simp only [workingDavies, daviesLinearMap_apply, hamiltonianDavies, sectorDavies,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  rw [Finset.sum_comm]
end HeisenbergPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
end DaviesPort.SpinSymmetry
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
def permutationInvariant (n : ℕ) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    where
  carrier := {X | ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy σ x y := congrArg₂ (· + ·) (hx σ x y) (hy σ x y)
  smul_mem' c _ hX σ x y := congrArg (c * ·) (hX σ x y)
theorem commSn_eq_permutationInvariant (n : ℕ) : commSn n = permutationInvariant n := by
  apply Submodule.ext
  intro X
  simp only [commSn, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ σ, permU σ * X - X * permU σ = 0) ↔
    ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y
  simp only [sub_eq_zero]
  constructor
  · intro h σ x y
    have he := congr_fun₂ (h σ) x (y ∘ σ)
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using he
  · intro h σ
    ext x y
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using
      h σ x (y ∘ σ.symm)
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
private def chain_SpinOrbits_bitPairs {n : ℕ} (x y : Fin n → Bool) (i : Fin n) : Bool × Bool := (x i, y i)
def entryProfile {n : ℕ} (x y : Fin n → Bool) : EntryProfile n :=
  ⟨fun p ↦ Fintype.card {i // chain_SpinOrbits_bitPairs x y i = p}, by
    simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv (chain_SpinOrbits_bitPairs x y)))⟩
theorem entryProfile_apply {n : ℕ} (x y : Fin n → Bool) (p : Bool × Bool) :
    (entryProfile x y).val p = (Finset.univ.filter fun i ↦ (x i, y i) = p).card := by
  change Fintype.card {i : Fin n // chain_SpinOrbits_bitPairs x y i = p} = _
  exact Fintype.card_of_subtype _ (p := fun i ↦ chain_SpinOrbits_bitPairs x y i = p) (by simp [chain_SpinOrbits_bitPairs])
theorem entryProfile_eq_iff {n : ℕ} (x y z w : Fin n → Bool) :
    entryProfile x y = entryProfile z w ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ ∧ y = w ∘ σ := by
  classical
  constructor
  · intro h
    have he (p : Bool × Bool) : {i // chain_SpinOrbits_bitPairs x y i = p} ≃ {i // chain_SpinOrbits_bitPairs z w i = p} :=
      Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h) p)
    exact ⟨Equiv.ofFiberEquiv he, funext (fun i ↦
      congrArg Prod.fst (Equiv.ofFiberEquiv_map he i).symm),
      funext (fun i ↦ congrArg Prod.snd (Equiv.ofFiberEquiv_map he i).symm)⟩
  · rintro ⟨σ, rfl, rfl⟩
    apply Subtype.ext
    funext p
    exact Fintype.card_congr (σ.subtypeEquiv (p := fun i ↦ chain_SpinOrbits_bitPairs (z ∘ σ) (w ∘ σ) i = p)
      (q := fun i ↦ chain_SpinOrbits_bitPairs z w i = p) (fun _ ↦ Iff.rfl))
theorem exists_entryProfile (n : ℕ) (c : EntryProfile n) :
    ∃ x y : Fin n → Bool, entryProfile x y = c := by
  classical
  let e : Fin n ≃ Σ p : Bool × Bool, Fin (c.val p) :=
    Fintype.equivOfCardEq (by simpa using c.property.symm)
  refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, Subtype.ext (funext fun p ↦ ?_)⟩
  change Fintype.card {i : Fin n // (e i).1 = p} = c.val p
  have f : {i : Fin n // (e i).1 = p} ≃ Fin (c.val p) :=
    (e.subtypeEquiv (q := fun v ↦ v.1 = p) (fun _ ↦ Iff.rfl)).trans
      { toFun := fun v ↦ v.property ▸ v.val.2
        invFun := fun j ↦ ⟨⟨p, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨p', j⟩, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr f
noncomputable def invariantProfileEquiv (n : ℕ) :
    (EntryProfile n → ℂ) ≃ₗ[ℂ] permutationInvariant n := by
  classical
  let F : (EntryProfile n → ℂ) →ₗ[ℂ] permutationInvariant n :=
    { toFun := fun f ↦ ⟨fun x y ↦ f (entryProfile x y), fun σ x y ↦
        congrArg f ((entryProfile_eq_iff _ _ _ _).mpr ⟨σ, rfl, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext c
    obtain ⟨x, y, rfl⟩ := exists_entryProfile n c
    exact congr_fun₂ (congrArg Subtype.val h) x y
  · intro X
    choose x y hxy using exists_entryProfile n
    refine ⟨fun c ↦ X.val (x c) (y c), Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    obtain ⟨σ, h, h'⟩ := (entryProfile_eq_iff _ _ _ _).mp (hxy (entryProfile a b))
    change X.val (x (entryProfile a b)) (y (entryProfile a b)) = X.val a b
    rw [h, h']
    exact X.property σ a b
theorem invariantProfileEquiv_apply (n : ℕ) (f : EntryProfile n → ℂ) (x y : Fin n → Bool) :
    (invariantProfileEquiv n f).val x y = f (entryProfile x y) := rfl
def profileWeight {n : ℕ} (c : EntryProfile n) : ℤ :=
  (c.val (false, true) : ℤ) - c.val (true, false)
private theorem chain_SpinOrbits_profile_sum {n : ℕ} (c : EntryProfile n) :
    c.val (false, false) + c.val (false, true) + c.val (true, false) + c.val (true, true) = n := by
  have h := c.property
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  omega
private def chain_SpinOrbits_profileOfFour (a b c d : ℕ) : Bool × Bool → ℕ
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d
private def chain_SpinOrbits_weightProfileEquiv (n q : ℕ) :
    {c : EntryProfile n // profileWeight c = (q : ℤ)} ≃
      Σ r : Fin (n + 1), Fin (n + 1 - (q + 2 * (r : ℕ))) where
  toFun c := by
    let h := chain_SpinOrbits_profile_sum c.val
    have hw := c.property
    dsimp only [profileWeight] at hw
    refine ⟨⟨c.val.val (true, false), by omega⟩, ⟨c.val.val (false, false), ?_⟩⟩
    change c.val.val (false, false) < n + 1 - (q + 2 * c.val.val (true, false))
    omega
  invFun rd := by
    let r := rd.1.val
    let a := rd.2.val
    have ha : a < n + 1 - (q + 2 * r) := rd.2.isLt
    refine ⟨⟨chain_SpinOrbits_profileOfFour a (r + q) r (n - (a + 2 * r + q)), ?_⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, chain_SpinOrbits_profileOfFour]
      omega
    · simp [profileWeight, chain_SpinOrbits_profileOfFour]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have hw := c.property
    dsimp only [profileWeight] at hw
    have hs := chain_SpinOrbits_profile_sum c.val
    obtain ⟨i, j⟩ := p
    cases i <;> cases j <;> dsimp only [chain_SpinOrbits_profileOfFour] <;> omega
  right_inv rd := by cases rd; rfl
theorem card_weight_profiles (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      ∑ r : Fin (n + 1), (n + 1 - (q + 2 * (r : ℕ))) := by
  rw [Nat.card_congr (chain_SpinOrbits_weightProfileEquiv n q), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
theorem card_weight_profiles_succ (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      Nat.card {c : EntryProfile n // profileWeight c = ((q + 1 : ℕ) : ℤ)} +
        (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card := by
  have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card =
      ∑ r : Fin (n + 1), (if q + 2 * (r : ℕ) ≤ n then 1 else 0) := by simp
  rw [card_weight_profiles, card_weight_profiles, hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> omega
end DaviesPort.ScalarSector
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem isStarProjection_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    IsStarProjection (eigenspaceProj A μ) :=
  ⟨eigenspaceProj_mul_self A μ, (isHermitian_eigenspaceProj A μ).isSelfAdjoint⟩
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
namespace SU2
noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]
@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp
@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]
@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]
@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]
theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]
noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)
@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)
noncomputable def torusExp (θ : ℝ) : SU2 := torusHom (Circle.exp θ)
@[simp]
theorem coe_torusExp (θ : ℝ) :
    (torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [torusExp, coe_torusHom, torusMatrix]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_neg]
@[simp]
theorem torusExp_add (θ φ : ℝ) : torusExp (θ + φ) = torusExp θ * torusExp φ := by
  rw [torusExp, torusExp, torusExp, Circle.exp_add, map_mul]
@[simp]
theorem torusExp_zero : torusExp 0 = 1 := by rw [torusExp, Circle.exp_zero, map_one]
@[simp]
theorem torusExp_neg (θ : ℝ) : torusExp (-θ) = (torusExp θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusExp_add, neg_add_cancel, torusExp_zero])
end SU2
end TauCeti
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
end Papers.arxiv_2607_21798
end
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i
lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl
private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
private theorem totalSpin_components (n : ℕ) :
    toEuclideanLin (collectiveSpin n 0) = totalSpinX n ∧
    toEuclideanLin (collectiveSpin n 1) = totalSpinY n ∧
    toEuclideanLin (collectiveSpin n 2) = totalSpinZ n := by
  simp [collectiveSpin, siteSpin, totalSpinX_def, totalSpinY_def, totalSpinZ_def,
    Finset.smul_sum, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
theorem collectiveSpin_commutators (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    X * Y - Y * X = Complex.I • Z ∧
    Y * Z - Z * Y = Complex.I • X ∧
    Z * X - X * Z = Complex.I • Y := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := totalSpin_components n
  refine ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  all_goals simp only [map_sub, map_smul, Matrix.toLpLin_mul_same, hx, hy, hz]
  · exact commutatorOp_totalSpinX_totalSpinY n
  · exact commutatorOp_totalSpinY_totalSpinZ n
  · exact commutatorOp_totalSpinZ_totalSpinX n
private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem totalSpinSquared_commute_collectiveSpin (n : ℕ) (a : Fin 3) :
    Commute (totalSpinSquared n) (collectiveSpin n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  rw [totalSpinSquared, Fin.sum_univ_three]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((collectiveSpin n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((collectiveSpin n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz
theorem workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) :
    Commute (workingHamiltonian n) (collectiveSpin n a) := by
  rw [workingHamiltonian_def]
  exact (totalSpinSquared_commute_collectiveSpin _ a).smul_left _
theorem cfc_workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) (f : ℝ → ℝ) :
    Commute (cfc f (workingHamiltonian n)) (collectiveSpin n a) :=
  (workingHamiltonian_commute_collectiveSpin n a).cfc_real f
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega
end SpinHalfTensor
open TauCeti.SU2
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega
end Sl2StarRep
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
noncomputable def spinBasis (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : QubitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_flip {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2)
    (h : finTwoEquiv c = !(finTwoEquiv (σ i))) :
    spinBits (Function.update σ i c) = bitFlip i (spinBits σ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [spinBits, bitFlip] using h
  · simp [spinBits, bitFlip, hj]
private theorem cartesian_apply {n : ℕ} (a : Fin 3) (v : QubitSpace n) (b : Fin n → Bool) :
    (toEuclideanLin (collectiveSpin n a) v).ofLp b =
      ∑ i : Fin n, (1 / 2 : ℂ) * (toEuclideanLin (sitePauli a i) v).ofLp b := by
  simp [collectiveSpin, siteSpin, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
private theorem cartesian_z {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, cartesian_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [sitePauli_z, toEuclideanLin_pauliSiteZ, pauliZOp_apply, spinBasis_apply, spinBits, h,
      bitSpin, finTwoEquiv]
private theorem cartesian_raise {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v +
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hf := update_flip σ i 1 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
private theorem cartesian_lower {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v -
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
  · have hf := update_flip σ i 0 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : QubitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    totalSpinSquared n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  change (∑ a : Fin 3, collectiveSpin n a ^ 2) = _
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (collectiveSpin n 0 + Complex.I • collectiveSpin n 1) = spinHalfTensorSp n := by
  apply inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (cartesian_raise (n := n))
theorem inSpinBasis_totalSpinSquared (n : ℕ) :
    inSpinBasis n (totalSpinSquared n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (collectiveSpin n 2) = spinHalfTensorSz n := inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (collectiveSpin n 0 - Complex.I • collectiveSpin n 1) =
      spinHalfTensorSm n := by
    apply inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (cartesian_lower (n := n))
  rw [Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (QubitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (totalSpinSquared n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_totalSpinSquared, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_totalSpinSquared]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def doubledSpins (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ Even (n - j)
theorem mem_doubledSpins {n j : ℕ} : j ∈ doubledSpins n ↔ j ≤ n ∧ Even (n - j) := by
  simp [doubledSpins]
noncomputable def spinProjector (n j : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  PaperLib.Matrix.eigenspaceProj (totalSpinSquared n) ((j / 2 : ℝ) * (j / 2 + 1))
theorem spinProjector_isStarProjection (n j : ℕ) : IsStarProjection (spinProjector n j) :=
  PaperLib.Matrix.isStarProjection_eigenspaceProj _ _
theorem spinProjector_toEuclideanLin (n j : ℕ) :
    toEuclideanLin (spinProjector n j) = (physicalSpinSector n j).starProjection := by
  rw [spinProjector, PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj
    (totalSpinSquared_isHermitian n)]
  simp [physicalSpinSector, casimirEigenvalue_def]
theorem spinProjector_on_spinSector {n j k : ℕ} {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n k) :
    toEuclideanLin (spinProjector n j) v = if j = k then v else 0 := by
  rw [spinProjector_toEuclideanLin]
  by_cases hj : j = k
  · subst k
    simpa using (Submodule.starProjection_eq_self_iff.mpr hv)
  · rw [if_neg hj]
    apply (physicalSpinSector n j).starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalSpinSquared_isHermitian n)
    exact h.orthogonalFamily_eigenspaces (casimirEigenvalue_inj.ne hj) ⟨w, hw⟩ ⟨v, hv⟩
private theorem ext_spinSectors {n : ℕ} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ j (v : QubitSpace n), v ∈ physicalSpinSector n j →
      toEuclideanLin A v = toEuclideanLin B v) : A = B := by
  apply Matrix.toEuclideanLin.injective
  have hker : ⊤ ≤ LinearMap.ker (toEuclideanLin A - toEuclideanLin B) := by
    rw [← iSup_physicalSpinSector n]
    exact iSup_le fun j v hv ↦ sub_eq_zero.mpr (h j v hv)
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (hker (Submodule.mem_top (x := v)))
private theorem zero_in_missing_sector {n k : ℕ} (hk : k ∉ doubledSpins n)
    {v : QubitSpace n} (hv : v ∈ physicalSpinSector n k) : v = 0 := by
  have hdim : Module.finrank ℂ (physicalSpinSector n k) = 0 := by
    rw [finrank_physicalSpinSector, if_neg (fun h ↦ hk (mem_doubledSpins.mpr h)), mul_zero]
  simpa [Submodule.finrank_eq_zero.mp hdim] using hv
theorem sum_spinProjectors (n : ℕ) : ∑ j ∈ doubledSpins n, spinProjector n j = 1 := by
  apply ext_spinSectors
  intro k v hv
  rw [map_sum, LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  simp_rw [spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [hk]
  · simp [zero_in_missing_sector hk hv]
theorem workingHamiltonian_on_spinSector (n : ℕ+) (j : ℕ) {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n j) :
    toEuclideanLin (workingHamiltonian n) v = (workingEnergy n (j / 2) : ℂ) • v := by
  have he := Module.End.mem_eigenspace_iff.mp hv
  rw [workingHamiltonian_def, map_smul, LinearMap.smul_apply, he, smul_smul, workingEnergy_def,
    casimirEigenvalue_def]
  push_cast
  congr 1
  ring
theorem workingHamiltonian_cfc_resolution (n : ℕ+) (f : ℝ → ℝ) :
    cfc f (workingHamiltonian n) =
      ∑ j ∈ doubledSpins n, (f (workingEnergy n (j / 2)) : ℂ) • spinProjector n j := by
  apply ext_spinSectors
  intro k v hv
  rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (hamiltonians_isHermitian n).2 f (μ := workingEnergy n (k / 2))
    (workingHamiltonian_on_spinSector n k hv), map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [smul_ite, hk]
  · simp [zero_in_missing_sector hk hv]
theorem trace_spinProjector (n j : ℕ) :
    (spinProjector n j).trace = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) := by
  have h : LinearMap.IsProj (physicalSpinSector n j)
      (toEuclideanLin (spinProjector n j)) := by
    rw [spinProjector_toEuclideanLin]
    exact ⟨(physicalSpinSector n j).starProjection_apply_mem,
      fun _ hv ↦ Submodule.starProjection_eq_self_iff.mpr hv⟩
  rw [← h.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem spinProjector_mul_casimir (n j : ℕ) :
    spinProjector n j * totalSpinSquared n =
      (((j / 2 : ℝ) * (j / 2 + 1) : ℝ) : ℂ) • spinProjector n j :=
  PaperLib.Matrix.IsHermitian.eigenspaceProj_mul (totalSpinSquared_isHermitian n) _
theorem spinProjector_mul (n j k : ℕ) :
    spinProjector n j * spinProjector n k = if j = k then spinProjector n j else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  · rw [if_neg h]
    apply PaperLib.Matrix.spectral_projectors_orthogonal
    intro he
    apply h
    apply Sl2StarRep.casimirEigenvalue_inj
    simpa [Sl2StarRep.casimirEigenvalue_def] using congrArg Complex.ofReal he
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem sum_doubledSpins_eq_sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℕ → M) :
    ∑ j ∈ doubledSpins n, f j = ∑ u : SpinLevel n, f (twiceSectorSpin n u) := by
  symm
  apply Finset.sum_bij (fun u _ ↦ twiceSectorSpin n u)
  · intro u _
    have hu := twiceSectorSpin_add n u
    exact mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  · intro a _ b _ hab
    have ha := twiceSectorSpin_add n a
    have hb := twiceSectorSpin_add n b
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_doubledSpins.mp hj
    let u : SpinLevel n := ⟨k, by omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    have hu := twiceSectorSpin_add n u
    change 2 * k + twiceSectorSpin n u = _ at hu
    omega
  · intro _ _
    rfl
theorem trace_spinProjector_level (n : ℕ+) (u : SpinLevel n) :
    (spinProjector n (twiceSectorSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [trace_spinProjector]
  congr 1
  exact (congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
noncomputable def rotationalRankSpace (n l : ℕ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Module.End.eigenspace (observableCasimir n) ((l : ℂ) * (l + 1))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep QuantumInformation
open scoped InnerProductSpace ComplexConjugate ComplexOrder
private theorem adjoint_commutator {d : Type*} [Fintype d]
    (A B : Matrix d d ℂ) :
    spinAdjoint A ∘ₗ spinAdjoint B - spinAdjoint B ∘ₗ spinAdjoint A =
      spinAdjoint (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, spinAdjoint_apply]
  noncomm_ring
private theorem adjoint_smul {d : Type*} [Fintype d] (c : ℂ) (A : Matrix d d ℂ) :
    spinAdjoint (c • A) = c • spinAdjoint A := by
  ext1 X
  simp only [LinearMap.smul_apply, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
private theorem Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ b i = true).card
private theorem site_z_diagonal {n : ℕ} (i : Fin n) :
    siteSpin 2 i = diagonal (fun b ↦ (1 / 2 : ℂ) * (bitSpin (b i) : ℂ)) := by
  apply Matrix.toEuclideanLin.injective
  ext1 v
  ext b
  rw [siteSpin, map_smul, LinearMap.smul_apply, sitePauli_z, toEuclideanLin_pauliSiteZ]
  change (1 / 2 : ℂ) * ((pauliZOp i v).ofLp b) = (_ *ᵥ v.ofLp) b
  rw [pauliZOp_apply, Matrix.mulVec_diagonal]
  ring
theorem magnetization_diagonal (n : ℕ) :
    collectiveSpin n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  classical
  have hs (b : Fin n → Bool) (i : Fin n) :
      (1 / 2 : ℂ) * (bitSpin (b i) : ℂ) = 1 / 2 - (if b i = true then 1 else 0) := by
    cases b i <;> norm_num [bitSpin]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [collectiveSpin, Matrix.sum_apply, site_z_diagonal, diagonal_apply_eq, hs,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_boole, downCount]
    ring
  · simp [collectiveSpin, Matrix.sum_apply, site_z_diagonal, he, diagonal_apply_ne]
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := spinAdjoint (collectiveSpin n a)
noncomputable def raisingSpin (n : ℕ) :=
  collectiveSpin n 0 + Complex.I • collectiveSpin n 1
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ spinAdjoint (collectiveSpin n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (spinAdjoint (collectiveSpin n a) A)ᴴ).trace =
      (spinAdjoint (collectiveSpin n a) B * 1 * Aᴴ).trace
    simp only [spinAdjoint_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (collectiveSpin_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  exact cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [adjoint_commutator, hxy, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hyz, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hzx, adjoint_smul])
theorem adjoint_ladder_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = observableCasimir n := by
  rw [Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir, observableCasimir, Fin.sum_univ_three]
end Papers.arxiv_2607_21798
end
end
section
section
open scoped Kronecker
namespace Matrix
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix
end
end
section
section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder
namespace Matrix
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))
namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator
section EntrySeries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)
end EntrySeries
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
end Matrix
end
end
section
section
noncomputable section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl
@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.1 := by rfl
@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl
@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]
@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm
@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl
private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := by
  intro X Y h
  ext x y
  simpa only [sitePerm_apply, Equiv.symm_apply_apply] using
    congrFun (congrFun h (piSplitRight i α x)) (piSplitRight i α y)
theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm
end SiteSplit
section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]
private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero
private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X
end SiteSplitAnalysis
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl
@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.1) = (fun j : {j : ι // j ≠ i} ↦ τ j.1)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]
@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp
@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]
@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]
end SubsystemLift
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)
@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl
@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm
@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]
theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.1) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.2, piSplitRight_symm_apply_ne j.2]
private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
end PiKronecker
section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl
private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.2] using h j.1 (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.2 (U j.1)).symm).symm
end MultiKroneckerSum
section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]
end ExpLog
end MultiKronecker
end Matrix
end
end
end
section
section
namespace QuantumInformation
open scoped Matrix
section SubsystemLiftAndBond
theorem subsystemLift_eq_piKronecker_update {ι R : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)] [CommMonoidWithZero R]
    (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext x y
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hji
      rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at hxy
    obtain ⟨j, hji, hne⟩ := hxy
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]
def subsystemLiftAlgHom {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι) :
    Matrix (α i) (α i) R →ₐ[R] Matrix (∀ j, α j) (∀ j, α j) R where
  toFun := Matrix.subsystemLift i
  map_one' := Matrix.subsystemLift_one i
  map_mul' := Matrix.subsystemLift_mul i
  map_zero' := Matrix.subsystemLift_zero i
  map_add' := Matrix.subsystemLift_add i
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]
@[simp]
theorem subsystemLiftAlgHom_apply {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    subsystemLiftAlgHom i A = Matrix.subsystemLift i A := by rfl
end SubsystemLiftAndBond
end QuantumInformation
end
end
section
section
namespace Matrix
theorem mem_orthogonalGroup_iff_dotProduct_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} :
    A ∈ orthogonalGroup n R ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_iff']
  refine ⟨fun h x y => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  · have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_dotProduct, one_mul] at hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [dotProduct, Pi.single_apply, eq_comm] using hij
end Matrix
end
end
section
section
open Matrix Complex
open scoped ComplexConjugate
namespace TauCeti
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 1 0).re, (A 1 0).im, (A 0 0).re]
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp
theorem pauliCoord_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoord A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re] :=
  (rfl)
theorem isHermitian_pauli (x : Fin 3 → ℝ) : (pauli x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, Complex.ext_iff]
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]
theorem pauli_pauliCoord {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : pauli (pauliCoord A) = A := by
  have h01 : A 0 1 = conj (A 1 0) := by simpa using (congrFun₂ hA 0 1).symm
  have h00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  have h11 : A 1 1 = -A 0 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, pauliCoord_apply, Complex.ext_iff, h01, h11, h00]
theorem pauli_mul_pauli (x y : Fin 3 → ℝ) :
    pauli x * pauli y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauli (x ⨯₃ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
theorem trace_pauli_mul_pauli (x y : Fin 3 → ℝ) :
    (pauli x * pauli y).trace = 2 * ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [pauli_mul_pauli, trace_add, trace_smul, trace_smul, trace_pauli, trace_one]
  simp [mul_comm]
end TauCeti
end
end
section
open scoped ComplexConjugate
section
open Matrix Complex
namespace TauCeti
variable (U V : Matrix.unitaryGroup (Fin 2) ℂ)
private theorem isHermitian_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_pauli x)
private theorem trace_mul_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = A.trace := by
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp U.2, one_mul]
private theorem trace_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  rw [trace_mul_mul_star, trace_pauli]
noncomputable def pauliRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (pauliCoord ∘ₗ LinearMap.mulLeft ℝ (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ (star (U : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ pauli)
theorem pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauliRotation U *ᵥ x = pauliCoord
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [pauliRotation, LinearMap.toMatrix'_mulVec]
  simp [mul_assoc]
theorem pauli_pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauli (pauliRotation U *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliRotation_mulVec]
  exact pauli_pauliCoord (isHermitian_mul_pauli_mul_star U x) (trace_mul_pauli_mul_star U x)
private theorem mul_mul_mul_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simpa using map_mul (Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℂ) U) A B
theorem dotProduct_pauliRotation_mulVec (x y : Fin 3 → ℝ) :
    (pauliRotation U *ᵥ x) ⬝ᵥ (pauliRotation U *ᵥ y) = x ⬝ᵥ y := by
  have h := trace_pauli_mul_pauli (pauliRotation U *ᵥ x) (pauliRotation U *ᵥ y)
  rw [pauli_pauliRotation_mulVec, pauli_pauliRotation_mulVec, ← mul_mul_mul_star,
    trace_mul_mul_star, trace_pauli_mul_pauli] at h
  simpa using h.symm
theorem pauliRotation_mem_orthogonalGroup : pauliRotation U ∈ orthogonalGroup (Fin 3) ℝ :=
  mem_orthogonalGroup_iff_dotProduct_mulVec.mpr (dotProduct_pauliRotation_mulVec U)
end TauCeti
end
end
section
section
namespace Matrix
def reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R] [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl
@[simp] theorem coe_reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R]
    [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    ⇑(reindexStarAlgEquiv R A e) = reindex e e := rfl
end Matrix
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
abbrev qubitBitMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv A
noncomputable def qubitSiteEmbedding {n : ℕ} (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (subsystemLiftAlgHom (α := fun _ : Fin n ↦ Bool) i).comp
    (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toAlgHom
private theorem siteEmbedding_bitPauli {n : ℕ} (i : Fin n) (x z : Bool) :
    qubitSiteEmbedding i (pauliBitMat x z) =
      pauliNMat 0 (Function.update (fun _ ↦ false) i x)
        (Function.update (fun _ ↦ false) i z) := by
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i
    (qubitBitMatrix (pauliBitMat x z)) = _
  rw [subsystemLift_eq_piKronecker_update]
  ext u v
  rw [Matrix.piKronecker_apply, pauliNMat_def, pauliPhase_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne h, pauliBitMat_false_false, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
theorem sitePauli_eq_embedding {n : ℕ} (i : Fin n) (a : Fin 3) :
    sitePauli a i = qubitSiteEmbedding i (TauCeti.pauli (Pi.single a 1)) := by
  have hz : Function.update (fun _ : Fin n ↦ false) i false = (fun _ ↦ false) := by
    exact Function.update_eq_self i _
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · have e : TauCeti.pauli (Pi.single (0 : Fin 3) 1) = pauliBitMat true false := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliXMat] <;> decide
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
  · have e : TauCeti.pauli (Pi.single (1 : Fin 3) 1) = pauliBitMat true true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliYMat] <;> decide
    rw [e, siteEmbedding_bitPauli]
    rfl
  · have e : TauCeti.pauli (Pi.single (2 : Fin 3) 1) = pauliBitMat false true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliZMat, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide]
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
noncomputable def collectiveUnitary (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have e : qubitBitMatrix U.val * (qubitBitMatrix U.val)ᴴ = 1 := by
      change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
      rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
    simpa only [e] using
      (Matrix.piKronecker_one (α := fun _ : Fin n ↦ Bool) (R := ℂ))⟩
theorem collectiveUnitary_conj_embedding {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (qubitSiteEmbedding i A) =
      qubitSiteEmbedding i (U.val * A * U.valᴴ) := by
  simp only [Unitary.conjStarAlgAut_apply, collectiveUnitary, qubitSiteEmbedding, AlgHom.comp_apply,
    subsystemLiftAlgHom_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) *
    Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix A) *
    (Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val))ᴴ =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (U.val * A * U.valᴴ))
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    change _ * _ * star _ = (Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) (_ * _ * star _)
    rw [map_mul, map_mul, map_star]
  · simp only [Function.update_of_ne h, mul_one]
    change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
private theorem pauli_eq_sum (v : Fin 3 → ℝ) :
    TauCeti.pauli v = ∑ b, (v b : ℂ) • TauCeti.pauli (Pi.single b 1) := by
  have h : v = ∑ b, v b • Pi.single b (1 : ℝ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, Complex.coe_smul]
theorem collectiveUnitary_conj_siteSpin {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (a : Fin 3) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (siteSpin a i) =
      ∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • siteSpin b i := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, collectiveUnitary_conj_embedding]
  rw [← Matrix.star_eq_conjTranspose, ← TauCeti.pauli_pauliRotation_mulVec U (Pi.single a 1),
    Matrix.mulVec_single_one,
    pauli_eq_sum ((TauCeti.pauliRotation U).col a), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, smul_comm]
  rfl
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := by
  have hp : Commute (sitePauli a i) (sitePauli b j) := by
    change _ * _ = _ * _
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · simp only [sitePauli_x, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp i j)
    · simp only [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
    · simp only [sitePauli_x, sitePauli_z, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteZ]
      exact (sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, sitePauli_x, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteX]
      exact (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp i j)
    · simp only [sitePauli_y, sitePauli_z, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_x, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_y, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteY]
      exact (sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
    · simp only [sitePauli_z, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp i j)
  change _ * _ = _ * _
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp.eq]
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have hp : sitePauli a i * sitePauli (a + 1) i = Complex.I • sitePauli (a + 2) i := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_smul]
    fin_cases a
    · exact (toEuclideanLin_pauliSiteX i) ▸ (toEuclideanLin_pauliSiteY i) ▸
        (toEuclideanLin_pauliSiteZ i) ▸ pauliXOp_comp_pauliYOp_same i
    · exact (toEuclideanLin_pauliSiteY i) ▸ (toEuclideanLin_pauliSiteZ i) ▸
        (toEuclideanLin_pauliSiteX i) ▸ pauliYOp_comp_pauliZOp_same i
    · exact (toEuclideanLin_pauliSiteZ i) ▸ (toEuclideanLin_pauliSiteX i) ▸
        (toEuclideanLin_pauliSiteY i) ▸ pauliZOp_comp_pauliXOp_same i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]
private theorem siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module
private theorem siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]
private theorem siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]
private noncomputable def otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a ^ 2
private noncomputable def siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a * siteSpin a i
private theorem site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (site_other_commute i a b).pow_right 2
private theorem other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (otherSpin i a * siteSpin a i) := by
    rw [← other_add_site i a, pow_two, add_mul, mul_add, mul_add, (site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (siteCoupling i) = (-1 / 4 : ℂ) • siteCoupling i := by
  unfold siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [siteTwirl_pull_left i _ _ (fun b ↦ site_other_commute i b a), siteTwirl_local,
      Matrix.mul_smul]
private theorem siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := siteTwirl_pull_left i _ _ h
    _ = _ := by rw [siteTwirl_one, Matrix.mul_smul, mul_one]
private theorem siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • siteCoupling i := by
  rw [casimir_split i]
  simp only [map_add, map_smul, siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i),
    siteTwirl_one, siteTwirl_coupling]
  module
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a * otherSpin i (a + 1) - otherSpin i (a + 1) * otherSpin i a =
      Complex.I • otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem coupling_square {n : ℕ} (i : Fin n) :
    siteCoupling i ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • siteCoupling i := by
  let r := otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((otherSpin i a * otherSpin i (a + 1) -
          otherSpin i (a + 1) * otherSpin i a) * _) = _
        rw [otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = siteCoupling i := by
    simp only [siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := siteCoupling i
  let Q := otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, site_otherCasimir_commute i, ?_, ?_⟩
  · rw [casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
private theorem siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * siteCoupling i + siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • siteCoupling i := by
  let A := otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    siteTwirl_pull_left i A K ha, siteTwirl_pull_right i K A ha, hk, map_sub,
    siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i)]
  simp only [K, siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
  module
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem rotation_contract {d : Type*} [Fintype d] (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (A B : Fin 3 → Matrix d d ℂ) :
    ∑ a, (∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • A b) *
      (∑ c, ((TauCeti.pauliRotation U c a : ℝ) : ℂ) • B c) = ∑ b, A b * B b := by
  classical
  let R := TauCeti.pauliRotation U
  have h (b c : Fin 3) :
      ∑ a, (R b a : ℂ) * (R c a : ℂ) = if b = c then 1 else 0 := by
    have hh := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (TauCeti.pauliRotation_mem_orthogonalGroup U)) b) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hh
    split_ifs at hh ⊢ with he <;> exact_mod_cast hh
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  change ∑ c, ∑ a, ((R b a : ℂ) * (R c a : ℂ)) • (A c * B b) = _
  simp [← Finset.sum_smul, h, ite_smul]
theorem collectiveUnitary_conj_siteTwirl {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (∑ a, (siteSpin a i)ᴴ * X * siteSpin a i) =
      ∑ a, (siteSpin a i)ᴴ * φ X * siteSpin a i := by
  intro φ
  simp only [(siteSpin_isHermitian _ _).eq, map_sum, map_mul, φ,
    collectiveUnitary_conj_siteSpin, Finset.sum_mul, Matrix.smul_mul]
  simpa only [Finset.sum_mul, Matrix.smul_mul] using
    rotation_contract U (fun a ↦ siteSpin a i * φ X) (fun a ↦ siteSpin a i)
theorem collectiveUnitary_conj_spinTwirl (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (spinTwirl n X) = spinTwirl n (φ X) := by
  intro φ
  rw [spinTwirl_apply, spinTwirl_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ collectiveUnitary_conj_siteTwirl U i X
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
noncomputable def sitePermutationUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  ⟨τ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩
theorem sitePermutation_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) X x y = X (x ∘ σ) (y ∘ σ) := by
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  change (τ.permMatrix ℂ * X * (τ.permMatrix ℂ)ᴴ) x y = _
  rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  rfl
theorem sitePermutation_conj_embedding {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (qubitSiteEmbedding i A) =
      qubitSiteEmbedding (σ i) A := by
  ext x y
  rw [sitePermutation_conj_apply]
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.subsystemLift_apply, Function.comp_apply]
  have h : (∀ j, j ≠ i → x (σ j) = y (σ j)) ↔
      ∀ k, k ≠ σ i → x k = y k := by
    constructor
    · intro h k hk
      obtain ⟨j, rfl⟩ := σ.surjective k
      exact h j (fun hj ↦ hk (hj ▸ rfl))
    · intro h j hj
      exact h _ (σ.injective.ne hj)
  by_cases e : ∀ j, j ≠ i → x (σ j) = y (σ j)
  · rw [if_pos e, if_pos (h.mp e)]
  · rw [if_neg e, if_neg (fun hk ↦ e (h.mpr hk))]
theorem sitePermutation_conj_siteSpin {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin 3) (i : Fin n) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (siteSpin a i) = siteSpin a (σ i) := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, sitePermutation_conj_embedding]
theorem sitePermutation_conj_spinTwirl {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ)
    φ (spinTwirl n X) = spinTwirl n (φ X) := by
  intro φ
  simp only [spinTwirl_apply, map_sum, map_mul, (siteSpin_isHermitian _ _).eq, φ,
    sitePermutation_conj_siteSpin]
  exact Equiv.sum_comp σ (fun i ↦ ∑ a, siteSpin a i * φ X * siteSpin a i)
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
def permutationInvariant (n : ℕ) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    where
  carrier := {X | ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy σ x y := congrArg₂ (· + ·) (hx σ x y) (hy σ x y)
  smul_mem' c _ hX σ x y := congrArg (c * ·) (hX σ x y)
theorem mem_permutationInvariant_iff (n : ℕ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    X ∈ permutationInvariant n ↔ ∀ σ : Equiv.Perm (Fin n),
      Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) X = X := by
  constructor
  · intro h σ
    ext x y
    rw [sitePermutation_conj_apply]
    exact h σ x y
  · intro h σ x y
    exact (sitePermutation_conj_apply σ X x y).symm.trans (congr_fun₂ (h σ) x y)
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
private def Papers_arxiv_2607_21798_PermutationOrbits_bitPairs {n : ℕ} (x y : Fin n → Bool) (i : Fin n) : Bool × Bool := (x i, y i)
def entryProfile {n : ℕ} (x y : Fin n → Bool) : EntryProfile n :=
  ⟨fun p ↦ Fintype.card {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p}, by
    simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv (Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y)))⟩
theorem entryProfile_apply {n : ℕ} (x y : Fin n → Bool) (p : Bool × Bool) :
    (entryProfile x y).val p = (Finset.univ.filter fun i ↦ (x i, y i) = p).card := by
  change Fintype.card {i : Fin n // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p} = _
  exact Fintype.card_of_subtype _ (p := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p) (by simp [Papers_arxiv_2607_21798_PermutationOrbits_bitPairs])
theorem entryProfile_eq_iff {n : ℕ} (x y z w : Fin n → Bool) :
    entryProfile x y = entryProfile z w ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ ∧ y = w ∘ σ := by
  classical
  constructor
  · intro h
    have he (p : Bool × Bool) : {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p} ≃ {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs z w i = p} :=
      Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h) p)
    exact ⟨Equiv.ofFiberEquiv he, funext (fun i ↦
      congrArg Prod.fst (Equiv.ofFiberEquiv_map he i).symm),
      funext (fun i ↦ congrArg Prod.snd (Equiv.ofFiberEquiv_map he i).symm)⟩
  · rintro ⟨σ, rfl, rfl⟩
    apply Subtype.ext
    funext p
    exact Fintype.card_congr (σ.subtypeEquiv (p := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs (z ∘ σ) (w ∘ σ) i = p)
      (q := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs z w i = p) (fun _ ↦ Iff.rfl))
theorem exists_entryProfile (n : ℕ) (c : EntryProfile n) :
    ∃ x y : Fin n → Bool, entryProfile x y = c := by
  classical
  let e : Fin n ≃ Σ p : Bool × Bool, Fin (c.val p) :=
    Fintype.equivOfCardEq (by simpa using c.property.symm)
  refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, Subtype.ext (funext fun p ↦ ?_)⟩
  change Fintype.card {i : Fin n // (e i).1 = p} = c.val p
  have f : {i : Fin n // (e i).1 = p} ≃ Fin (c.val p) :=
    (e.subtypeEquiv (q := fun v ↦ v.1 = p) (fun _ ↦ Iff.rfl)).trans
      { toFun := fun v ↦ v.property ▸ v.val.2
        invFun := fun j ↦ ⟨⟨p, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨p', j⟩, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr f
noncomputable def invariantProfileEquiv (n : ℕ) :
    (EntryProfile n → ℂ) ≃ₗ[ℂ] permutationInvariant n := by
  classical
  let F : (EntryProfile n → ℂ) →ₗ[ℂ] permutationInvariant n :=
    { toFun := fun f ↦ ⟨fun x y ↦ f (entryProfile x y), fun σ x y ↦
        congrArg f ((entryProfile_eq_iff _ _ _ _).mpr ⟨σ, rfl, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext c
    obtain ⟨x, y, rfl⟩ := exists_entryProfile n c
    exact congr_fun₂ (congrArg Subtype.val h) x y
  · intro X
    choose x y hxy using exists_entryProfile n
    refine ⟨fun c ↦ X.val (x c) (y c), Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    obtain ⟨σ, h, h'⟩ := (entryProfile_eq_iff _ _ _ _).mp (hxy (entryProfile a b))
    change X.val (x (entryProfile a b)) (y (entryProfile a b)) = X.val a b
    rw [h, h']
    exact X.property σ a b
theorem invariantProfileEquiv_apply (n : ℕ) (f : EntryProfile n → ℂ) (x y : Fin n → Bool) :
    (invariantProfileEquiv n f).val x y = f (entryProfile x y) := rfl
def profileWeight {n : ℕ} (c : EntryProfile n) : ℤ :=
  (c.val (false, true) : ℤ) - c.val (true, false)
private theorem Papers_arxiv_2607_21798_PermutationOrbits_profile_sum {n : ℕ} (c : EntryProfile n) :
    c.val (false, false) + c.val (false, true) + c.val (true, false) + c.val (true, true) = n := by
  have h := c.property
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  omega
private def Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour (a b c d : ℕ) : Bool × Bool → ℕ
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d
private def Papers_arxiv_2607_21798_PermutationOrbits_weightProfileEquiv (n q : ℕ) :
    {c : EntryProfile n // profileWeight c = (q : ℤ)} ≃
      Σ r : Fin (n + 1), Fin (n + 1 - (q + 2 * (r : ℕ))) where
  toFun c := by
    let h := Papers_arxiv_2607_21798_PermutationOrbits_profile_sum c.val
    have hw := c.property
    dsimp only [profileWeight] at hw
    refine ⟨⟨c.val.val (true, false), by omega⟩, ⟨c.val.val (false, false), ?_⟩⟩
    change c.val.val (false, false) < n + 1 - (q + 2 * c.val.val (true, false))
    omega
  invFun rd := by
    let r := rd.1.val
    let a := rd.2.val
    have ha : a < n + 1 - (q + 2 * r) := rd.2.isLt
    refine ⟨⟨Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour a (r + q) r (n - (a + 2 * r + q)), ?_⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour]
      omega
    · simp [profileWeight, Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have hw := c.property
    dsimp only [profileWeight] at hw
    have hs := Papers_arxiv_2607_21798_PermutationOrbits_profile_sum c.val
    obtain ⟨i, j⟩ := p
    cases i <;> cases j <;> dsimp only [Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour] <;> omega
  right_inv rd := by cases rd; rfl
theorem card_weight_profiles (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      ∑ r : Fin (n + 1), (n + 1 - (q + 2 * (r : ℕ))) := by
  rw [Nat.card_congr (Papers_arxiv_2607_21798_PermutationOrbits_weightProfileEquiv n q), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
theorem card_weight_profiles_succ (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      Nat.card {c : EntryProfile n // profileWeight c = ((q + 1 : ℕ) : ℤ)} +
        (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card := by
  have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card =
      ∑ r : Fin (n + 1), (if q + 2 * (r : ℕ) ≤ n then 1 else 0) := by simp
  rw [card_weight_profiles, card_weight_profiles, hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> omega
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
theorem collectiveSpin_mem_permutationInvariant (n : ℕ) (a : Fin 3) :
    collectiveSpin n a ∈ permutationInvariant n := by
  rw [mem_permutationInvariant_iff]
  intro σ
  simp only [collectiveSpin, map_sum, sitePermutation_conj_siteSpin, Equiv.sum_comp σ]
theorem adjoint_preserves_permutations (n : ℕ) (a : Fin 3)
    {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : X ∈ permutationInvariant n) :
    adjointAxis n a X ∈ permutationInvariant n := by
  have hJ := collectiveSpin_mem_permutationInvariant n a
  rw [mem_permutationInvariant_iff] at hJ h ⊢
  intro σ
  simp only [adjointAxis, spinAdjoint_apply, map_sub, map_mul, h, hJ]
noncomputable def invariantAxis (n : ℕ) (a : Fin 3) :
    Module.End ℂ (permutationInvariant n) :=
  (adjointAxis n a).restrict (fun _ h ↦ adjoint_preserves_permutations n a h)
theorem invariantSl2StarRep (n : ℕ) :
    IsSl2StarRep (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
      (invariantAxis n 0 - Complex.I • invariantAxis n 1) := by
  let h := observableSl2StarRep n
  refine ⟨fun v w ↦ h.sz_isSymmetric v.val w.val, fun v w ↦ h.sp_adjoint_sm v.val w.val,
    ?_, ?_, ?_⟩
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sp_sm v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sp v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sm v.val)
private theorem count_down_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (downCount x : ℤ) = ∑ i, if x i = true then (1 : ℤ) else 0 := by
  simp [downCount]
private theorem profile_weight_entry {n : ℕ} (x y : Fin n → Bool) :
    profileWeight (entryProfile x y) = (downCount y : ℤ) - downCount x := by
  have h (p : Bool × Bool) : ((entryProfile x y).val p : ℤ) =
      ∑ i, if (x i, y i) = p then (1 : ℤ) else 0 := by simp [entryProfile_apply]
  rw [profileWeight, h, h, count_down_eq_sum, count_down_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp
theorem invariantAxis_z_apply (n : ℕ) (X : permutationInvariant n) (x y : Fin n → Bool) :
    (invariantAxis n 2 X).val x y = (profileWeight (entryProfile x y) : ℂ) * X.val x y := by
  change (spinAdjoint (collectiveSpin n 2) X.val) x y = _
  rw [spinAdjoint_apply, magnetization_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    profile_weight_entry]
  push_cast
  ring
noncomputable abbrev invariantMagneticSpace (n : ℕ) (q : ℤ) :=
  Module.End.eigenspace ((2 : ℂ) • invariantAxis n 2) (2 * (q : ℂ))
private theorem magnetic_mem_iff {n : ℕ} {q : ℤ} (X : permutationInvariant n) :
    X ∈ invariantMagneticSpace n q ↔
      ∀ x y, profileWeight (entryProfile x y) ≠ q → X.val x y = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro he x y hne
    have hh := congr_fun₂ (congrArg Subtype.val he) x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y at hh
    rw [invariantAxis_z_apply] at hh
    have h : ((profileWeight (entryProfile x y) : ℂ) - q) * X.val x y = 0 := by
      linear_combination hh / 2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  · intro h
    apply Subtype.ext
    ext x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y
    rw [invariantAxis_z_apply]
    by_cases he : profileWeight (entryProfile x y) = q
    · rw [he, mul_assoc]
    · simp [h x y he]
private noncomputable def weightOrbitMap (n : ℕ) (q : ℤ) :
    ({c : EntryProfile n // profileWeight c = q} → ℂ) →ₗ[ℂ] invariantMagneticSpace n q where
  toFun f := by
    classical
    let F (c : EntryProfile n) := if h : profileWeight c = q then f ⟨c, h⟩ else 0
    refine ⟨invariantProfileEquiv n F, (magnetic_mem_iff _).mpr ?_⟩
    intro x y h
    simp [invariantProfileEquiv_apply, F, h]
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (f + g) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (c • f) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
theorem finrank_invariantMagneticSpace (n : ℕ) (q : ℤ) :
    Module.finrank ℂ (invariantMagneticSpace n q) =
      Nat.card {c : EntryProfile n // profileWeight c = q} := by
  classical
  let W := {c : EntryProfile n // profileWeight c = q}
  let : Fintype W := Fintype.ofFinite W
  have hb : Function.Bijective (weightOrbitMap n q) := by
    constructor
    · intro f g he
      funext c
      obtain ⟨x, y, hxy⟩ := exists_entryProfile n c.val
      have h := congr_fun₂ (congrArg (fun v : invariantMagneticSpace n q ↦ v.val.val) he) x y
      change (if hh : profileWeight (entryProfile x y) = q then f ⟨_, hh⟩ else 0) =
        (if hh : profileWeight (entryProfile x y) = q then g ⟨_, hh⟩ else 0) at h
      simpa [hxy, c.property] using h
    · intro X
      let f := (invariantProfileEquiv n).symm X.val
      refine ⟨fun c ↦ f c.val, Subtype.ext (Subtype.ext (Matrix.ext fun x y ↦ ?_))⟩
      have he : f (entryProfile x y) = X.val.val x y := by
        exact (invariantProfileEquiv_apply n f x y).symm.trans
          (congr_fun₂ (congrArg Subtype.val ((invariantProfileEquiv n).apply_symm_apply X.val)) x y)
      change (if h : profileWeight (entryProfile x y) = q then f (entryProfile x y) else 0) = _
      by_cases hh : profileWeight (entryProfile x y) = q
      · simpa [hh] using he
      · simp [hh, (magnetic_mem_iff X.val).mp X.property x y hh]
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  change Module.finrank ℂ (W → ℂ) = Nat.card W
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
noncomputable abbrev invariantTensorSector (n l : ℕ) (q : ℤ) :=
  sector (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
    (invariantAxis n 0 - Complex.I • invariantAxis n 1) (2 * l) (2 * q)
private theorem count_rank_support (n : ℕ+) (l : ℕ) :
    (Finset.univ.filter fun r : Fin ((n : ℕ) + 1) ↦ l + 2 * (r : ℕ) ≤ n).card =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  let e : {r : Fin ((n : ℕ) + 1) // l + 2 * (r : ℕ) ≤ n} ≃
      {u : SpinLevel n // l ≤ twiceSectorSpin n u} :=
    { toFun := fun r ↦ ⟨⟨r.val.val, by have h := r.property; omega⟩, by
        have h := r.property
        have he := twiceSectorSpin_add n ⟨r.val.val, by omega⟩
        dsimp only at he
        omega⟩
      invFun := fun u ↦ ⟨⟨u.val.val, by have h := u.val.isLt; omega⟩, by
        change l + 2 * u.val.val ≤ (n : ℕ)
        have h := twiceSectorSpin_add n u.val
        have hl := u.property
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)
theorem finrank_invariantTensorSector_top (n : ℕ+) (l : ℕ) :
    Module.finrank ℂ (invariantTensorSector n l l) =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  have h := (invariantSl2StarRep n).finrank_sector_top_add_finrank_eigenspace (2 * l)
  have hp : (((2 * l : ℕ) : ℂ) + 2) = 2 * (((l + 1 : ℕ) : ℤ) : ℂ) := by push_cast; ring
  have hq : ((2 * l : ℕ) : ℂ) = 2 * ((l : ℤ) : ℂ) := by push_cast; rfl
  rw [hp, hq, finrank_invariantMagneticSpace, finrank_invariantMagneticSpace] at h
  have hd := card_weight_profiles_succ n l
  rw [count_rank_support] at hd
  dsimp only [invariantTensorSector]
  push_cast at h hd ⊢
  omega
theorem finrank_invariantTensorSector (n : ℕ+) (l : ℕ) (q : ℤ)
    (hq : -(l : ℤ) ≤ q) (hq' : q ≤ l) :
    Module.finrank ℂ (invariantTensorSector n l q) =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  have e := (invariantSl2StarRep n).ladderIsometry (2 * l) (2 * q) (2 * (l : ℤ))
    (by push_cast; omega) (by push_cast; omega) (by exact ⟨(l : ℤ) - q, by push_cast; ring⟩)
    (by push_cast; omega) (by push_cast; omega) (by exact ⟨0, by push_cast; ring⟩)
  exact e.toLinearEquiv.finrank_eq.trans (finrank_invariantTensorSector_top n l)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
open Set
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] using spinProjector_mul_casimir n j
  have hr : C * R = s • R := by
    have h := congrArg Matrix.conjTranspose (spinProjector_mul_casimir n k)
    have hs : (spinProjector n k)ᴴ = spinProjector n k :=
      (spinProjector_isStarProjection n k).isSelfAdjoint
    simpa [Matrix.conjTranspose_mul, (totalSpinSquared_isHermitian n).eq, hs] using h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
theorem spinProjector_mul_twirl_eq_zero_of_nonadjacent (n j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * spinTwirl n (spinProjector n k) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc,
    siteSpin_block_eq_zero_of_nonadjacent _ _ j k h₀ hup hdown, zero_mul, Finset.sum_const_zero]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem spinProjector_casimir' (n j : ℕ) :
    spinProjector n j * totalSpinSquared n = casimirEigenvalue j • spinProjector n j := by
  simpa [casimirEigenvalue_def] using spinProjector_mul_casimir n j
private theorem spinProjector_casimir_sq (n j : ℕ) :
    spinProjector n j * totalSpinSquared n ^ 2 = casimirEigenvalue j ^ 2 • spinProjector n j := by
  rw [sq, ← mul_assoc, spinProjector_casimir', Matrix.smul_mul, spinProjector_casimir',
    smul_smul, sq]
private theorem radial_interpolation (n j k : ℕ) (hk : k ∈ doubledSpins n) (x y : ℂ)
    (hz : ∀ m, m ∈ doubledSpins n → m ≠ k → (j = m ∨ j + 2 = m ∨ m + 2 = j) →
      casimirEigenvalue m = x ∨ casimirEigenvalue m = y) :
    ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
      (spinProjector n j * spinTwirl n (spinProjector n k)) =
    (3 * n + (5 * n - 6) * casimirEigenvalue j +
      (3 * n / 4 - 4) * casimirEigenvalue j ^ 2 -
      (x + y) * (3 * n / 2 + (3 * n / 4 - 2) * casimirEigenvalue j) +
      x * y * (3 * n / 4)) • spinProjector n j := by
  let F : BitObs[n] := totalSpinSquared n ^ 2 - (x + y) • totalSpinSquared n + (x * y) • 1
  have hf : F = ∑ m ∈ doubledSpins n,
      ((casimirEigenvalue m - x) * (casimirEigenvalue m - y)) • spinProjector n m := by
    calc
      F = (∑ m ∈ doubledSpins n, spinProjector n m) * F := by rw [sum_spinProjectors, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [F, mul_add, mul_sub, Matrix.mul_smul, mul_one,
          spinProjector_casimir', spinProjector_casimir_sq]
        module
  have hrow : spinProjector n j * spinTwirl n F =
      ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
        (spinProjector n j * spinTwirl n (spinProjector n k)) := by
    rw [hf, map_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k hk, map_smul, Matrix.mul_smul]
    intro m hm hmk
    rw [map_smul, Matrix.mul_smul]
    by_cases h : j = m ∨ j + 2 = m ∨ m + 2 = j
    · rcases hz m hm hmk h with h | h <;> simp [h]
    · push Not at h
      rw [spinProjector_mul_twirl_eq_zero_of_nonadjacent n j m h.1 h.2.1 h.2.2, smul_zero]
  rw [← hrow]
  simp only [F, map_add, map_sub, map_smul, spinTwirl_one, spinTwirl_casimir,
    spinTwirl_casimir_sq, mul_add, mul_sub, Matrix.mul_smul, mul_one,
    spinProjector_casimir', spinProjector_casimir_sq]
  module
theorem spinProjector_mul_twirl_from_succ (n j : ℕ) (hk : j + 2 ∈ doubledSpins n) :
    spinProjector n j * spinTwirl n (spinProjector n (j + 2)) =
      (((j : ℂ) + 3) * (n - j) / (4 * (j + 1))) • spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue j
  have h := radial_interpolation n j (j + 2) hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hm rfl).elim
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue (j + 2) - x) * (casimirEigenvalue (j + 2) - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_from_pred (n j : ℕ) (hk : j ∈ doubledSpins n) :
    spinProjector n (j + 2) * spinTwirl n (spinProjector n j) =
      (((j : ℂ) + 1) * (n + j + 4) / (4 * (j + 3))) • spinProjector n (j + 2) := by
  let x := casimirEigenvalue (j + 2)
  let y := casimirEigenvalue (j + 2 + 2)
  have h := radial_interpolation n (j + 2) j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega)
  have hd : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 3 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_self_pos (n j : ℕ) (hk : j ∈ doubledSpins n) (hj : 0 < j) :
    spinProjector n j * spinTwirl n (spinProjector n j) = (((n : ℂ) + 2) / 4) •
      spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue (j + 2)
  have h := radial_interpolation n j j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact Or.inr rfl
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero hd h₂) using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  ring
theorem spinProjector_mul_twirl_self_zero (n : ℕ) (hk : 0 ∈ doubledSpins n) :
    spinProjector n 0 * spinTwirl n (spinProjector n 0) = 0 := by
  have h := radial_interpolation n 0 0 hk 2 2 (by
    intro m _ hm hh
    have : m = 2 := by omega
    subst m
    norm_num [casimirEigenvalue_def])
  norm_num [casimirEigenvalue_def] at h
  have hz : (3 : ℂ) * n - 4 * (3 * n / 2) + 4 * (3 * n / 4) = 0 := by ring
  rw [hz, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
private theorem component_loss_right (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (k : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * B * P k = ∑ v, if E v - E k = ω then P k * (Jᴴ * P v * J) * P k else 0 := by
  classical
  intro B
  have hB : Bᴴ * B = ∑ v, Bᴴ * P v * B := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  rw [hB, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [show Bᴴ * P v * B = _ from component_gain E hinj P hstar hP J ω v, Finset.sum_mul,
    Finset.sum_eq_single k]
  · simp only [ite_mul, zero_mul, mul_assoc, hP, if_true]
  · intro b _ hbk
    simp only [ite_mul, zero_mul, mul_assoc, hP, if_neg hbk, mul_zero, ite_self]
  · simp
private theorem component_loss_left (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (k : ι) :
    let B := sectorComponent E P J ω
    P k * (Bᴴ * B) = ∑ v, if E v - E k = ω then P k * (Jᴴ * P v * J) * P k else 0 := by
  classical
  have h := congrArg Matrix.conjTranspose (component_loss_right E hinj P hsum hstar hP J ω k)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sum, apply_ite Matrix.conjTranspose,
    hstar, mul_assoc] using h
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
theorem sectorDavies_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : a → Matrix d d ℂ) (β : ℝ) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (c : ι → ℝ)
    (hc : ∀ v, P k * (∑ q, (J q)ᴴ * P v * J q) * P k = c v • P k) :
    let w := fun ω ↦ min 1 (Real.exp (-β * ω))
    sectorDavies E P J β X =
      (∑ u, w (E k - E u) • (P u * (∑ q, (J q)ᴴ * X * J q) * P u)) -
        (∑ v, w (E v - E k) * c v) • X := by
  classical
  intro w
  let g := fun (q : a) (u : ι) ↦ P u * ((J q)ᴴ * X * J q) * P u
  let b := fun (q : a) (v : ι) ↦ P k * ((J q)ᴴ * P v * J q) * P k
  let d := fun (q : a) (v : ι) ↦ (1 / 2 : ℂ) • (b q v * X + X * b q v)
  have hb (ω : ℝ) (q : a) :
      let B := sectorComponent E P (J q) ω
      Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) =
        (∑ u, if E k - E u = ω then g q u else 0) -
          ∑ v, if E v - E k = ω then d q v else 0 := by
    intro B
    have hleft : Bᴴ * B * X = (Bᴴ * B * P k) * X := by rw [mul_assoc _ (P k), hL]
    have hright : X * (Bᴴ * B) = X * (P k * (Bᴴ * B)) := by rw [← mul_assoc X (P k), hR]
    rw [component_gain_block E hinj P hstar hP k X hL hR, hleft, hright,
      component_loss_right E hinj P hsum hstar hP, component_loss_left E hinj P hsum hstar hP]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp [d, b, *]
  have hbs (v) : ∑ q, b q v = c v • P k := by
    simpa only [Finset.mul_sum, Finset.sum_mul, b] using hc v
  have hds (v) : ∑ q, d q v = c v • X := by
    simp only [d, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hbs, Matrix.smul_mul, Matrix.mul_smul, hL, hR]
    module
  have hf (u v : ι) : E u - E v ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  change (∑ ω ∈ sectorFrequencies E, w ω • _) = _
  simp only [hb, Finset.sum_sub_distrib, smul_sub]
  rw [frequency_sum E (fun u ↦ E k - E u) (hf k) w g,
    frequency_sum E (fun v ↦ E v - E k) (fun v ↦ hf v k) w d]
  simp only [hds, smul_smul, Finset.sum_smul, g, Finset.mul_sum, Finset.sum_mul]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def spinLevelEnergy (n : ℕ+) (u : SpinLevel n) : ℝ :=
  workingEnergy n (twiceSectorSpin n u / 2)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  let s : ℝ := twiceSectorSpin n u / 2
  let t : ℝ := twiceSectorSpin n v / 2
  change -(s * (s + 1)) / (n : ℕ) = -(t * (t + 1)) / (n : ℕ) at h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he := (div_left_inj' hn).mp h
  have hst : 0 < s + t + 1 := by dsimp [s, t]; positivity
  have hz : (s - t) * (s + t + 1) = 0 := by nlinarith only [he]
  have hsame := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hst.ne')
  have hj : twiceSectorSpin n u = twiceSectorSpin n v := by
    exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hsame
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  apply Fin.ext
  omega
private theorem projector_resolution_at (n : ℕ+) (μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) μ =
      ∑ u : SpinLevel n, if spinLevelEnergy n u = μ then spinProjector n (twiceSectorSpin n u)
        else 0 := by
  classical
  rw [PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_cfc_resolution,
    sum_doubledSpins_eq_sum_levels]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : spinLevelEnergy n u = μ
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
theorem workingHamiltonian_eigenspaceProj_level (n : ℕ+) (u : SpinLevel n) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) (spinLevelEnergy n u) =
      spinProjector n (twiceSectorSpin n u) := by
  rw [projector_resolution_at]
  simp [(spinLevelEnergy_injective n).eq_iff]
theorem working_energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 ↔
      ∃ u, spinLevelEnergy n u = μ := by
  let H := workingHamiltonian n
  have hH : H.IsHermitian := (hamiltonians_isHermitian n).2
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz := projector_resolution_at n μ
    simp only [hnone, ite_false, Finset.sum_const_zero] at hz
    change PaperLib.Matrix.eigenspaceProj H μ = 0 at hz
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hμ
    have hz := PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hμ
    change PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) _ = 0 at hz
    rw [workingHamiltonian_eigenspaceProj_level] at hz
    have htrace := trace_spinProjector_level n u
    rw [hz, Matrix.trace_zero] at htrace
    have hpos := spinSectorDimension_pos u (twiceSectorSpin n u)
    exact (Nat.cast_ne_zero.mpr hpos.ne' : (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0)
      htrace.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) :
    SpinLevel n ≃ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 :=
  Equiv.ofBijective
    (fun u ↦ ⟨spinLevelEnergy n u, (working_energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (working_energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
private theorem relabel_sectorDavies {ι κ d a : Type*} [Fintype ι] [Fintype κ] [Fintype d]
    [Fintype a] (e : ι ≃ κ) (E : κ → ℝ) (P : κ → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies E P J β X = sectorDavies (E ∘ e) (P ∘ e) J β X := by
  classical
  have hf : sectorFrequencies E = sectorFrequencies (E ∘ e) := by
    ext ω
    simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(e.symm x, e.symm y), by simp⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(e x, e y), rfl⟩
  have hc (ω : ℝ) (k : a) : sectorComponent E P (J k) ω =
      sectorComponent (E ∘ e) (P ∘ e) (J k) ω := by
    symm
    apply Fintype.sum_equiv (e.prodCongr e)
    intro p
    rfl
  simp only [sectorDavies, hf, hc]
theorem workingDavies_spin_resolution (n : ℕ+) (β : ℝ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    workingDavies n β X = sectorDavies (spinLevelEnergy n)
      (fun u ↦ spinProjector n (twiceSectorSpin n u))
      (fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2) β X := by
  rw [workingDavies, daviesLinearMap_apply, hamiltonianDavies, relabel_sectorDavies
    (spinLevelEnergyEquiv n)]
  congr 1
  funext u
  exact workingHamiltonian_eigenspaceProj_level n u
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinLevelProjector (n : ℕ+) (u : SpinLevel n) :
    Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ :=
  spinProjector n (twiceSectorSpin n u)
theorem sum_spinLevelProjector (n : ℕ+) : ∑ u, spinLevelProjector n u = 1 := by
  rw [← sum_spinProjectors (n : ℕ), sum_doubledSpins_eq_sum_levels]
  rfl
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have he : twiceSectorSpin n u = twiceSectorSpin n v ↔ u = v := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [spinLevelProjector, spinProjector_mul, he]
private theorem doubled_mem (n : ℕ+) (v : SpinLevel n) :
    twiceSectorSpin n v ∈ doubledSpins n := by
  have h := twiceSectorSpin_add n v
  exact mem_doubledSpins.mpr ⟨by omega, ⟨v.val, by omega⟩⟩
theorem spinLevel_twirl_offdiag (n : ℕ+) {u v : SpinLevel n} (hne : v ≠ u) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      (if u.val = v.val + 1 then spinUpProposal u (twiceSectorSpin n u)
       else if v.val = u.val + 1 then spinDownProposal u (twiceSectorSpin n u) else 0) •
        spinLevelProjector n u := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have hmem := doubled_mem n v
  have hsum : (n : ℕ) = 2 * u.val + twiceSectorSpin n u := hu.symm
  have hsum' : ((n : ℕ) : ℂ) = 2 * (u.val : ℂ) + (twiceSectorSpin n u : ℂ) := by
    exact_mod_cast hsum
  unfold spinLevelProjector
  by_cases hup : u.val = v.val + 1
  · have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
    rw [if_pos hup, hj, spinProjector_mul_twirl_from_succ _ _ (hj ▸ hmem),
      ← Complex.coe_smul]
    congr 1
    simp only [spinUpProposal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hsum']
    field_simp
    ring
  rw [if_neg hup]
  by_cases hdown : v.val = u.val + 1
  · have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
    rw [if_pos hdown, hj, spinProjector_mul_twirl_from_pred _ _ hmem, ← Complex.coe_smul]
    congr 1
    simp only [spinDownProposal, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast, hsum', hj]
    field_simp
    ring
  have hvu : v.val ≠ u.val := fun h ↦ hne (Fin.ext h)
  rw [if_neg hdown, zero_smul]
  apply spinProjector_mul_twirl_eq_zero_of_nonadjacent <;> omega
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Matrix Finset
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
section
namespace Matrix
variable {R : Type*} [CommRing R]
end Matrix
end
end
section
section
namespace Matrix.specialUnitaryGroup
variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]
end Matrix.specialUnitaryGroup
end
end
section
section
namespace SU2
open Matrix Complex TauCeti TauCeti.SU2
open scoped Matrix.Norms.Operator
private lemma pauli_zero_eq : pauli (Pi.single 0 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_one_eq : pauli (Pi.single 1 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_two_eq : pauli (Pi.single 2 1) =
    Matrix.of fun | 0, 0 => (1 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma exp_mul_I_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h := Complex.exp_mul_I (x : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  linear_combination h
private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
noncomputable def rotZ (θ : ℝ) : SU2 := torusExp (-(θ / 2))
theorem rotZ_def (θ : ℝ) : rotZ θ = torusExp (-(θ / 2)) := (rfl)
@[simp, grind =]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-((θ : ℂ) * Complex.I / 2)),
        Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [rotZ_def, coe_torusExp]; congr 1; ext i; fin_cases i <;> simp <;> ring_nf
theorem coe_rotZ_eq_pauli (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 2 1) := by
  have h0 : Complex.exp (-((θ : ℂ) * Complex.I / 2)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (θ : ℂ) * Complex.I / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal]
  rw [coe_rotZ, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
private lemma coe_rotZ_eq_of (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [coe_rotZ_eq_pauli, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, neg_neg, ← torusExp_neg, neg_neg]
private noncomputable def rotXMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
  | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotXMat_mem (θ : ℝ) : rotXMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      first | linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq | ring
  · rw [Matrix.det_fin_two]; simp only [rotXMat, Matrix.of_apply]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
noncomputable def rotX (θ : ℝ) : SU2 := ⟨rotXMat θ, rotXMat_mem θ⟩
@[simp, grind =]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
      | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
private noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
  | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotYMat_mem (θ : ℝ) : rotYMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotYMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | linear_combination hcs | ring
  · rw [Matrix.det_fin_two]; simp only [rotYMat, Matrix.of_apply]; linear_combination hcs
noncomputable def rotY (θ : ℝ) : SU2 := ⟨rotYMat θ, rotYMat_mem θ⟩
@[simp, grind =]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
      | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring
@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotY_add, neg_add_cancel, rotY_zero])
private lemma coe_rotY_pi_div_two :
    (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 1) := by
  rw [coe_rotY, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotY_neg_pi_div_two :
    (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1) := by
  rw [coe_rotY, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotZ_pi_div_two :
    (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 - Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 + Complex.I) := by
  rw [coe_rotZ_eq_of, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma coe_rotZ_neg_pi_div_two :
    (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 - Complex.I) := by
  rw [coe_rotZ_eq_of, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma su2_isUnit_coe (g : SU2) : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]⟩, rfl⟩
private lemma su2_coe_inv_eq (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one])
theorem rotY_pi_div_two_conj_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ * (rotY (Real.pi / 2))⁻¹ = rotX θ := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotZ_eq_of, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring
theorem rotZ_pi_div_two_conj_rotX (θ : ℝ) :
    rotZ (Real.pi / 2) * rotX θ * (rotZ (Real.pi / 2))⁻¹ = rotY θ := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two,
    coe_rotX, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring
theorem coe_rotZ_eq_exp (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1)) := by
  have hsmul : (-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1) =
      Matrix.diagonal ![-((θ : ℂ) * Complex.I / 2), (θ : ℂ) * Complex.I / 2] := by
    rw [pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal, coe_rotZ]
  congr 1; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
theorem coe_rotX_eq_exp (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 0 1)) := by
  let y := (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 0 1) = y * pauli (Pi.single 2 1) * y⁻¹ := by
    rw [show y⁻¹ = (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotY _), ← rotY_neg], show y = (rotY (Real.pi / 2) : _) from rfl,
      coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two, pauli_zero_eq, pauli_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] <;>
      first | linear_combination sqrt_two_sq_c / 2 | linear_combination -(sqrt_two_sq_c / 2) | ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotZ_eq_exp, su2_coe_inv_eq]
  simpa [y] using (congrArg Subtype.val (rotY_pi_div_two_conj_rotZ θ)).symm
theorem coe_rotY_eq_exp (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 1 1)) := by
  let z := (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 1 1) = z * pauli (Pi.single 0 1) * z⁻¹ := by
    rw [show z⁻¹ = (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotZ _), ← rotZ_neg], show z = (rotZ (Real.pi / 2) : _) from rfl,
      coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two, pauli_one_eq, pauli_zero_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;>
      ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotX_eq_exp, su2_coe_inv_eq]
  simpa [z] using (congrArg Subtype.val (rotZ_pi_div_two_conj_rotX θ)).symm
end SU2
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace QuantumInformation
noncomputable def collectiveSU2 (n : ℕ) (U : TauCeti.SU2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  collectiveUnitary n ⟨U.val, Matrix.specialUnitaryGroup_le_unitaryGroup U.property⟩
open scoped Matrix.Norms.Operator in
private theorem collective_exp (n : ℕ) (U : TauCeti.SU2) (t : ℝ) (a : Fin 3)
    (h : U.val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1))) :
    (collectiveSU2 n U).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  let P := TauCeti.pauli (Pi.single a 1)
  let c : ℂ := -((t : ℂ) * Complex.I / 2)
  have hmap : qubitBitMatrix (exp (c • P)) = exp (qubitBitMatrix (c • P)) := by
    apply NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv)
    exact (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) = _
  rw [h]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix (exp (c • P))) = _
  simp_rw [hmap]
  rw [← Matrix.exp_multiKroneckerSum]
  congr 1
  rw [Matrix.multiKroneckerSum_def, collectiveSpin, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsite : qubitSiteEmbedding i (c • P) =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (c • P)) := by
    simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
      AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
    rfl
  rw [← hsite]
  rw [map_smul, siteSpin, sitePauli_eq_embedding, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  dsimp [c]
  ring
noncomputable def axisRotation (a : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  match a with
  | 0 => SU2.rotX t
  | 1 => SU2.rotY t
  | 2 => SU2.rotZ t
open scoped Matrix.Norms.Operator in
theorem axisRotation_exp (a : Fin 3) (t : ℝ) :
    (axisRotation a t).val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1)) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact SU2.coe_rotX_eq_exp t
  · exact SU2.coe_rotY_eq_exp t
  · exact SU2.coe_rotZ_eq_exp t
theorem collective_axis (n : ℕ) (a : Fin 3) (t : ℝ) :
    (collectiveSU2 n (axisRotation a t)).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  exact collective_exp n _ t a (axisRotation_exp a t)
open scoped Matrix.Norms.Operator in
private theorem commute_of_commute_exp {d : Type*} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (h : ∀ t : ℝ, Commute (exp (t • A)) X) : Commute A X := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at hd
    exact hd
  have hfun : (fun t : ℝ ↦ exp (t • A) * X) = fun t : ℝ ↦ X * exp (t • A) :=
    funext fun t ↦ (h t).eq
  have hl := he.mul_const X
  rw [hfun] at hl
  exact hl.unique (he.const_mul X)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem spinLevelProjector_cfc (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u =
      cfc (Set.indicator {spinLevelEnergy n u} 1) (workingHamiltonian n) := by
  rw [← PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_eigenspaceProj_level]
  rfl
theorem thermalWeight_spinLevelProjector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    thermalWeight (workingHamiltonian n) β * spinLevelProjector n u =
      (Real.exp (-β * spinLevelEnergy n u) : ℂ) • spinLevelProjector n u := by
  rw [thermalWeight, workingHamiltonian_cfc_resolution, sum_doubledSpins_eq_sum_levels]
  change (∑ v : SpinLevel n, (Real.exp (-β * spinLevelEnergy n v) : ℂ) •
    spinLevelProjector n v) * spinLevelProjector n u = _
  simp only [Finset.sum_mul, Matrix.smul_mul, spinLevelProjector_mul, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
private theorem conj_eq_iff_commute {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    Unitary.conjStarAlgAut ℂ _ U X = X ↔ Commute U.val X := by
  change U.val * X * star U.val = X ↔ _
  constructor
  · intro h
    have he := congrArg (· * U.val) h
    change U.val * X = X * U.val
    simpa only [mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.property, mul_one] using he
  · intro h
    rw [h.eq, mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.property, mul_one]
theorem spinLevelProjector_commute_axis (n : ℕ+) (u : SpinLevel n) (a : Fin 3) :
    Commute (spinLevelProjector n u) (collectiveSpin n a) := by
  rw [spinLevelProjector_cfc]
  exact cfc_workingHamiltonian_commute_collectiveSpin n a _
theorem spinLevelProjector_mem_permutationInvariant (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u ∈ permutationInvariant n := by
  rw [mem_permutationInvariant_iff]
  intro σ
  let U := sitePermutationUnitary σ
  have hh : Unitary.conjStarAlgAut ℂ _ U (workingHamiltonian n) = workingHamiltonian n := by
    simp only [workingHamiltonian_def, totalSpinSquared, map_smul, map_sum, map_pow, U,
      collectiveSpin, sitePermutation_conj_siteSpin, Equiv.sum_comp σ]
  rw [conj_eq_iff_commute, spinLevelProjector_cfc, ← PaperLib.Matrix.eigenspaceProj_def]
  exact (PaperLib.Matrix.commute_eigenspaceProj_of_commute
    ((conj_eq_iff_commute U _).mp hh).symm _).symm
theorem mem_invariantTensorSector_iff {n l : ℕ} {q : ℤ} (X : permutationInvariant n) :
    X ∈ invariantTensorSector n l q ↔
      observableCasimir n X.val = ((l : ℂ) * (l + 1)) • X.val ∧
        adjointAxis n 2 X.val = (q : ℂ) • X.val := by
  rw [mem_sector_iff, casimirEigenvalue_def, szEigenvalue_def]
  have hc : (((2 * l : ℕ) : ℂ) / 2) = (l : ℂ) := by push_cast; ring
  have hm : ((2 * q : ℤ) : ℂ) / 2 = (q : ℂ) := by push_cast; ring
  rw [hc, hm, ← adjoint_ladder_casimir, casimirOp_apply, casimirOp_apply]
  exact and_congr Subtype.ext_iff Subtype.ext_iff
noncomputable def physicalTensorSector (n l : ℕ) (q : ℤ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  (invariantTensorSector n l q).map (permutationInvariant n).subtype
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort.TensorCoordinates
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
theorem commutant_eq (n : ℕ) : commSn n = permutationInvariant n := by
  rw [ScalarSector.commSn_eq_permutationInvariant]
  rfl
theorem casimir_eq (n : ℕ) : (-2 : ℂ) • Lsu2 n = observableCasimir n := by
  simp only [Lsu2, observableCasimir, Finset.smul_sum, smul_smul,
    Stot_eq_collectiveSpin, adL, spinAdjoint, pow_two]
  norm_num
  rfl
theorem rank_mem {n l : ℕ} (X : Op n) : X ∈ Asec n l ↔
    X ∈ permutationInvariant n ∧ X ∈ rotationalRankSpace n l := by
  change (X ∈ commSn n ∧
    (((-2 : ℂ) • Lsu2 n - ((l * (l + 1) : ℕ) : ℂ) • (LinearMap.id : Module.End ℂ (Op n)) : Module.End ℂ (Op n)) X = 0)) ↔ _
  rw [commutant_eq, casimir_eq, LinearMap.sub_apply, sub_eq_zero]
  simp [rotationalRankSpace, Module.End.mem_eigenspace_iff]
theorem sector_eq (n l : ℕ) (q : ℤ) : Asec2 n l q = physicalTensorSector n l q := by
  ext X
  change (X ∈ Asec n l ∧ ((adL (Stot n 2) - (q : ℂ) • (LinearMap.id : Module.End ℂ (Op n)) : Module.End ℂ (Op n)) X = 0)) ↔ _
  rw [rank_mem, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨hp, hc⟩, hz⟩
    let v : permutationInvariant n := ⟨X, hp⟩
    refine ⟨v, (mem_invariantTensorSector_iff v).2 ⟨Module.End.mem_eigenspace_iff.mp hc, ?_⟩, rfl⟩
    simpa [v, adL, adjointAxis, spinAdjoint, Stot_eq_collectiveSpin] using hz
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc, hz⟩ := (mem_invariantTensorSector_iff v).1 hv
    refine ⟨⟨v.property, Module.End.mem_eigenspace_iff.mpr hc⟩, ?_⟩
    simpa [adL, adjointAxis, spinAdjoint, Stot_eq_collectiveSpin] using hz
end DaviesPort.TensorCoordinates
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
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]
end DaviesMissionPort
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
abbrev TensorSupport (n : ℕ+) (l : ℕ) := {u : SpinLevel n // l ≤ twiceSectorSpin n u}
theorem spinSupported_linearIndependent (n : ℕ+) (l : ℕ)
    (B : TensorSupport n l → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hB : ∀ u, spinLevelProjector n u.val * B u ≠ 0) :
    LinearIndependent ℂ (fun u ↦ spinLevelProjector n u.val * B u) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc u ↦ ?_
  have h := congrArg (fun X ↦ spinLevelProjector n u.val * X) hc
  simp only [Finset.mul_sum, Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul,
    Subtype.coe_inj, ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_zero] at h
  exact (smul_eq_zero.mp h).resolve_right (hB u)
theorem spinSupported_span (n : ℕ+) (l : ℕ) (q : ℤ) (hq : -(l : ℤ) ≤ q) (hq' : q ≤ l)
    (B : TensorSupport n l → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hB : ∀ u, spinLevelProjector n u.val * B u ≠ 0)
    (hmem : ∀ u, spinLevelProjector n u.val * B u ∈ physicalTensorSector n l q) :
    Submodule.span ℂ (Set.range fun u ↦ spinLevelProjector n u.val * B u) =
      physicalTensorSector n l q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  · rw [finrank_span_eq_card (spinSupported_linearIndependent n l B hB), physicalTensorSector,
      Submodule.finrank_map_subtype_eq, finrank_invariantTensorSector n l q hq hq']
theorem adjoint_mul_projector (n : ℕ+) (u : SpinLevel n) (a : Fin 3)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    adjointAxis n a (spinLevelProjector n u * X) = spinLevelProjector n u * adjointAxis n a X := by
  rw [adjointAxis, spinAdjoint_apply, spinAdjoint_apply, ← mul_assoc,
    (spinLevelProjector_commute_axis n u a).symm.eq]
  simp only [Matrix.mul_sub, mul_assoc]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
private theorem raise_pow_nonzero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z P M : Module.End ℂ E} (h : IsSl2StarRep Z P M) (j : ℕ) (l : ℕ) (m : ℤ)
    (hlo : -(j : ℤ) ≤ m) (hhi : m + 2 * l ≤ j) {v : E}
    (hv : v ∈ sector Z P M j m) (hne : v ≠ 0) :
    (P ^ l) v ∈ sector Z P M j (m + 2 * l) ∧ (P ^ l) v ≠ 0 := by
  induction l with
  | zero => simpa using And.intro hv hne
  | succ l ih =>
    obtain ⟨hw, hwne⟩ := ih (by push_cast at hhi; omega)
    have he : m + 2 * ((l + 1 : ℕ) : ℤ) = (m + 2 * l) + 2 := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, he]
    refine ⟨h.sp_mem_sector hw, ?_⟩
    have hnorm := h.norm_sq_sp_of_mem_sector hw
    have hr := raiseCoeff_pos (twoS := j) (twoM := m + 2 * l) (by omega)
      (by push_cast at hhi; omega)
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm
    exact (mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hwne))).ne hnorm
theorem projected_raising_ne_zero (n : ℕ+) (l : ℕ) (u : TensorSupport n l) :
    spinLevelProjector n u.val * raisingSpin n ^ l ≠ 0 := by
  let j := twiceSectorSpin n u.val
  let h := spinHalfTensorStarRep (n : ℕ)
  let Z := spinHalfTensorSz (n : ℕ)
  let P := spinHalfTensorSp (n : ℕ)
  let M := spinHalfTensorSm (n : ℕ)
  have hdim : 0 < Module.finrank ℂ (casimirSector Z P M j) := by
    have he := ((spinBasis n).toLinearEquiv.ofSubmodules _ _
      (map_physicalSpinSector n j)).finrank_eq
    rw [← he]
    have ht := trace_spinProjector_level n u.val
    rw [trace_spinProjector] at ht
    exact (show Module.finrank ℂ (physicalSpinSector n j) = spinSectorDimension u.val j by
      exact_mod_cast ht).symm ▸ spinSectorDimension_pos _ _
  have htop : 0 < Module.finrank ℂ (sector Z P M j j) := by
    by_contra! ht
    rw [h.finrank_casimirSector_eq, Nat.eq_zero_of_le_zero ht, mul_zero] at hdim
    omega
  let m : ℤ := j - 2 * (l : ℤ)
  have hlow : -(j : ℤ) ≤ m := by dsimp [m]; have := u.property; change l ≤ j at this; omega
  have hhi : m ≤ j := by dsimp [m]; omega
  let e := h.ladderIsometry j m j hlow hhi ⟨l, by dsimp [m]; ring⟩
    (by omega) le_rfl ⟨0, by ring⟩
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp htop
  let v := e.symm w
  have hv : v.val ≠ 0 := by
    intro hz
    apply hw
    apply e.symm.injective
    simpa [v] using (Subtype.ext hz : v = 0)
  obtain ⟨hpow, hn⟩ := raise_pow_nonzero h j l m hlow (by dsimp [m]; omega) v.property hv
  have hfix (y) (hy : y ∈ casimirSector Z P M j) :
      inSpinBasis n (spinLevelProjector n u.val) y = y := by
    rw [← map_physicalSpinSector] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change inSpinBasis n (spinProjector n j) (spinBasis n x) = spinBasis n x
    rw [inSpinBasis_apply, spinProjector_on_spinSector hx, if_pos rfl]
  intro hzero
  have hh := congrArg (fun A ↦ inSpinBasis n A v.val) hzero
  rw [map_mul, map_pow, raisingSpin, inSpinBasis_raise, Module.End.mul_apply, map_zero,
    LinearMap.zero_apply] at hh
  exact hn ((hfix _ (mem_casimirSector_iff.mpr (mem_sector_iff.mp hpow).1)).symm.trans hh)
theorem raising_comm_z (n : ℕ) :
    adjointAxis n 2 (raisingSpin n) = raisingSpin n := by
  obtain ⟨_, hyz, hzx⟩ := collectiveSpin_commutators n
  have hzy : collectiveSpin n 2 * collectiveSpin n 1 - collectiveSpin n 1 * collectiveSpin n 2 =
      -Complex.I • collectiveSpin n 0 := by rw [neg_smul, ← hyz, neg_sub]
  simp only [adjointAxis, raisingSpin, spinAdjoint_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := (match_scalars <;> ring_nf; simp)) hzx + Complex.I • hzy
private theorem adjoint_mul {d : Type*} [Fintype d] (A B C : Matrix d d ℂ) :
    spinAdjoint A (B * C) = spinAdjoint A B * C + B * spinAdjoint A C := by
  simp only [spinAdjoint_apply, Matrix.sub_mul, Matrix.mul_sub, mul_assoc]
  abel
theorem raising_pow_comm_z (n l : ℕ) :
    adjointAxis n 2 (raisingSpin n ^ l) = (l : ℂ) • raisingSpin n ^ l := by
  induction l with
  | zero => simp [adjointAxis]
  | succ l ih =>
    rw [pow_succ, adjoint_mul (collectiveSpin n 2)]
    change adjointAxis n 2 (raisingSpin n ^ l) * raisingSpin n +
      raisingSpin n ^ l * adjointAxis n 2 (raisingSpin n) = _
    rw [ih, raising_comm_z, Matrix.smul_mul, Nat.cast_succ, add_smul, one_smul]
private theorem projected_raising_mem (n : ℕ+) (l : ℕ) (u : SpinLevel n) :
    spinLevelProjector n u * raisingSpin n ^ l ∈ physicalTensorSector n l l := by
  let P := spinLevelProjector n u
  let R := raisingSpin n
  let X := P * R ^ l
  have hp := (mem_permutationInvariant_iff _ _).mp (spinLevelProjector_mem_permutationInvariant n u)
  have hJ a := (mem_permutationInvariant_iff _ _).mp (collectiveSpin_mem_permutationInvariant n a)
  have hx : X ∈ permutationInvariant n := (mem_permutationInvariant_iff _ _).mpr (fun σ ↦ by
    simp only [X, P, R, raisingSpin, map_mul, map_pow, map_add, map_smul, hp σ, hJ 0 σ, hJ 1 σ])
  let v : permutationInvariant n := ⟨X, hx⟩
  refine ⟨v, ?_, rfl⟩
  have htop := (invariantSl2StarRep n).mem_sector_top_iff_sp_eq_zero (twoS := 2 * l) (v := v)
  have hcast : 2 * (l : ℤ) = ((2 * l : ℕ) : ℤ) := by push_cast; rfl
  rw [invariantTensorSector, hcast]
  apply htop.mpr
  constructor
  · apply Subtype.ext
    have hPR : Commute P R := (spinLevelProjector_commute_axis n u 0).add_right
      ((spinLevelProjector_commute_axis n u 1).smul_right Complex.I)
    have hRX : Commute R X := hPR.symm.mul_right ((Commute.refl R).pow_right l)
    change spinAdjoint (collectiveSpin n 0) X + Complex.I • spinAdjoint (collectiveSpin n 1) X = 0
    have he := sub_eq_zero.mpr hRX.eq
    simp only [R, raisingSpin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul] at he
    simp only [spinAdjoint_apply]
    linear_combination (norm := module) he
  · apply Subtype.ext
    change (2 : ℂ) • adjointAxis n 2 (spinLevelProjector n u * raisingSpin n ^ l) =
      ((2 * l : ℕ) : ℂ) • X
    rw [adjoint_mul_projector, raising_pow_comm_z, Matrix.mul_smul, smul_smul]
    push_cast
    rfl
theorem physicalTensorSector_highest (n : ℕ+) (l : ℕ) :
    physicalTensorSector n l l = Submodule.span ℂ (Set.range fun u : TensorSupport n l ↦
      spinLevelProjector n u.val * raisingSpin n ^ l) :=
  (spinSupported_span n l l (by omega) le_rfl (fun _ ↦ raisingSpin n ^ l)
    (projected_raising_ne_zero n l) (fun u ↦ projected_raising_mem n l u.val)).symm
theorem highestTensor_block_scalar (n : ℕ+) (l : ℕ) (u : TensorSupport n l)
    {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hX : X ∈ physicalTensorSector n l l) :
    ∃ c : ℂ, spinLevelProjector n u.val * X =
      c • (spinLevelProjector n u.val * raisingSpin n ^ l) := by
  classical
  rw [physicalTensorSector_highest, ← Fintype.range_linearCombination] at hX
  obtain ⟨f, rfl⟩ := hX
  refine ⟨f u, ?_⟩
  simp only [Fintype.linearCombination_apply, Finset.mul_sum, Matrix.mul_smul, ← mul_assoc,
    spinLevelProjector_mul, Subtype.coe_inj, ite_mul, zero_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem lowering_eq (n : ℕ) :
    (raisingSpin n)ᴴ = collectiveSpin n 0 - Complex.I • collectiveSpin n 1 := by
  simp [raisingSpin, Matrix.conjTranspose_smul, (collectiveSpin_isHermitian n 0).eq,
    (collectiveSpin_isHermitian n 1).eq, sub_eq_add_neg, Complex.conj_I]
theorem lowering_mul_raising (n : ℕ) :
    (raisingSpin n)ᴴ * raisingSpin n =
      totalSpinSquared n - collectiveSpin n 2 ^ 2 - collectiveSpin n 2 := by
  obtain ⟨h, _, _⟩ := collectiveSpin_commutators n
  rw [lowering_eq, raisingSpin, totalSpinSquared, Fin.sum_univ_three]
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, pow_two]
  linear_combination (norm := match_scalars <;> ring_nf) Complex.I • h
  norm_num
theorem lowering_comm_raising (n : ℕ) :
    spinAdjoint (raisingSpin n)ᴴ (raisingSpin n) = (-2 : ℂ) • collectiveSpin n 2 := by
  obtain ⟨h, _, _⟩ := collectiveSpin_commutators n
  rw [spinAdjoint_apply, lowering_eq, raisingSpin]
  simp only [sub_mul, mul_add, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := match_scalars <;> ring_nf) (2 * Complex.I) • h
  norm_num
private theorem raising_slide (n : ℕ) :
    collectiveSpin n 2 * raisingSpin n = raisingSpin n * collectiveSpin n 2 + raisingSpin n := by
  exact sub_eq_iff_eq_add'.mp (raising_comm_z n)
theorem lowering_comm_raising_pow (n l : ℕ) :
    spinAdjoint (raisingSpin n)ᴴ (raisingSpin n ^ (l + 1)) =
      (-(l+1) : ℂ) • ((2 : ℂ) • (raisingSpin n ^ l * collectiveSpin n 2) +
        (l : ℂ) • raisingSpin n ^ l) := by
  let R := raisingSpin n
  let Z := collectiveSpin n 2
  induction l with
  | zero => simpa using lowering_comm_raising n
  | succ l ih =>
    have deriv : spinAdjoint Rᴴ (R ^ (l+1) * R) =
        spinAdjoint Rᴴ (R ^ (l+1)) * R + R ^ (l+1) * spinAdjoint Rᴴ R := by
      simp only [spinAdjoint_apply]
      noncomm_ring
    have slide : R ^ l * Z * R = R ^ (l+1) * Z + R ^ (l+1) := by
      rw [mul_assoc, raising_slide n, mul_add, ← mul_assoc, ← pow_succ]
    change spinAdjoint Rᴴ (R ^ (l+1+1)) = _
    rw [pow_succ (a := R) (n := l+1), deriv, ih, lowering_comm_raising]
    change _ = (-(↑(l+1 : ℕ)+1) : ℂ) • ((2 : ℂ) • (R ^ (l+1) * Z) +
      (↑(l+1 : ℕ) : ℂ) • R ^ (l+1))
    change _ * R + R ^ (l+1) * ((-2 : ℂ) • Z) = _
    simp only [Matrix.smul_mul, add_mul, Matrix.mul_smul, R, Z] at slide ⊢
    rw [slide, ← pow_succ]
    push_cast
    module
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped ComplexOrder
private abbrev hs {d : Type*} [Fintype d] (A B : Matrix d d ℂ) := (Aᴴ * B).trace
section
variable {d : Type*} [Fintype d]
private theorem hs_comm (L A B : Matrix d d ℂ) :
    hs (spinAdjoint L A) B = hs A (spinAdjoint Lᴴ B) := by
  simp only [hs, spinAdjoint_apply, conjTranspose_sub, conjTranspose_mul, sub_mul, mul_sub,
    trace_sub, mul_assoc]
  rw [← Matrix.trace_mul_cycle' Aᴴ B Lᴴ]
private theorem hs_left (L A B : Matrix d d ℂ) : hs (L * A) B = hs A (Lᴴ * B) := by
  simp [hs, mul_assoc]
private theorem hs_right (Z A : Matrix d d ℂ) (hZ : Z.IsHermitian) :
    hs (A * Z) A = hs A (A * Z) := by
  simp only [hs, conjTranspose_mul, hZ.eq, mul_assoc]
  rw [← Matrix.trace_mul_cycle' Aᴴ A Z]
private theorem adj_mul (L A B : Matrix d d ℂ) :
    spinAdjoint L (A * B) = spinAdjoint L A * B + A * spinAdjoint L B := by
  simp only [spinAdjoint_apply]
  noncomm_ring
private theorem hs_coefficients (l : ℕ) (c : ℂ) (Z R T B : Matrix d d ℂ)
    (hZ : Z.IsHermitian) (hRT : R * T = B) (hcomm : spinAdjoint R T = 0)
    (hU : spinAdjoint Rᴴ B =
      (-(l + 1) : ℂ) • ((2 : ℂ) • (T * Z) + (l : ℂ) • T))
    (hUU : spinAdjoint R (spinAdjoint Rᴴ B) = ((2 : ℂ) * (l + 1)) • B)
    (hZT : Z * T = T * Z + (l : ℂ) • T)
    (hCas : Rᴴ * R * T = c • T - Z * (Z * T) - Z * T) :
    (2 * l + 3 : ℂ) * hs B B =
      ((l + 1) : ℂ) * (c - (l : ℂ) * (l + 2)/4) * 2 * hs T T := by
  have first := hs_comm Rᴴ B T
  rw [conjTranspose_conjTranspose, hcomm, hU] at first
  have second := hs_comm Rᴴ B (spinAdjoint Rᴴ B)
  rw [conjTranspose_conjTranspose, hUU, hU] at second
  have third : hs B B = hs T (c • T - Z * (Z * T) - Z * T) := by
    rw [← hCas, ← hRT, hs_left, mul_assoc]
  have hr := hs_right Z T hZ
  have hz2 : hs T (Z * (Z * T)) = hs (Z * T) (Z * T) := by
    rw [hs_left, hZ.eq]
  simp only [hs, neg_add_rev, smul_add, conjTranspose_add, conjTranspose_smul, star_add, star_neg,
    star_one, star_natCast, star_ofNat, conjTranspose_mul, add_mul, smul_mul, trace_add, trace_smul,
    smul_eq_mul, neg_mul,
    one_mul, mul_zero, trace_zero, mul_add, Matrix.mul_smul, mul_neg, neg_neg, mul_one]
    at first second
  simp only [hs, mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul] at third
  change (Tᴴ * (Z * (Z * T))).trace = _ at hz2
  rw [hz2] at third
  simp only [hZT, hs, conjTranspose_add, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, trace_add, trace_smul, star_natCast, smul_eq_mul] at third
  simp only [hs] at hr ⊢
  rw [hr] at third
  simp only [conjTranspose_mul] at third hr
  rw [hr] at first second
  have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  apply mul_left_cancel₀ hl
  linear_combination (norm := ring) ((l : ℂ)+1)^2 * 2 * third - second / 2 + ((l : ℂ)+1)^2 * first
end
noncomputable def highestTowerNormSq (n : ℕ+) (u : SpinLevel n) (l : ℕ) : ℝ :=
  let T := spinLevelProjector n u * raisingSpin n ^ l
  (Tᴴ * T).trace.re
theorem highestTowerNormSq_succ (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    let j := (twiceSectorSpin n u : ℝ)
    (2 * l + 3) * highestTowerNormSq n u (l + 1) =
      (l + 1) * (j-l) * (j+l+2) / 2 * highestTowerNormSq n u l := by
  let P := spinLevelProjector n u
  let Z := collectiveSpin n 2
  let R := raisingSpin n
  let T (k : ℕ) := P * R ^ k
  let c := (((twiceSectorSpin n u / 2 : ℝ) * (twiceSectorSpin n u / 2 + 1) : ℝ) : ℂ)
  have hP (a : Fin 3) := spinLevelProjector_commute_axis n u a
  have hPR : Commute P R := by
    change _ * (_ + _ • _) = (_ + _ • _) * _
    simp only [P, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, (hP 0).eq, (hP 1).eq]
  have herm : Pᴴ = P := (spinProjector_isStarProjection n _).isSelfAdjoint
  have hPL : Rᴴ * P = P * Rᴴ := by
    simpa only [conjTranspose_mul, herm] using congrArg Matrix.conjTranspose hPR.eq
  have hsucc (k) : R * T k = T (k+1) := by
    dsimp [T]
    rw [← mul_assoc, ← hPR.eq, mul_assoc, ← pow_succ']
  have hRT (k) : spinAdjoint R (T k) = 0 := by
    rw [spinAdjoint_apply, hsucc]
    simp [T, pow_succ, mul_assoc]
  have hZ (k) : spinAdjoint Z (T k) = (k : ℂ) • T k := by
    dsimp only [T]
    have hzP : spinAdjoint Z P = 0 := sub_eq_zero.mpr (hP 2).symm.eq
    rw [adj_mul, hzP,
      zero_mul, zero_add, show spinAdjoint Z (R ^ k) = _ from raising_pow_comm_z n k,
      Matrix.mul_smul]
  have hU : spinAdjoint Rᴴ (T (l + 1)) = (-(l + 1) : ℂ) •
      ((2 : ℂ) • (T l * Z) + (l : ℂ) • T l) := by
    dsimp only [T]
    have hlP : spinAdjoint Rᴴ P = 0 := sub_eq_zero.mpr hPL
    rw [adj_mul, hlP, zero_mul, zero_add,
      show spinAdjoint Rᴴ (R ^ (l + 1)) = _ from lowering_comm_raising_pow n l]
    simp [R, Z, mul_add, mul_assoc]
  have hUU : spinAdjoint R (spinAdjoint Rᴴ (T (l + 1))) = (2 * ((l : ℂ)+1)) • T (l + 1) := by
    have jac : spinAdjoint R (spinAdjoint Rᴴ (T (l + 1))) =
        spinAdjoint (spinAdjoint R Rᴴ) (T (l + 1)) +
          spinAdjoint Rᴴ (spinAdjoint R (T (l + 1))) := by
      simp only [spinAdjoint_apply]
      noncomm_ring
    have hrl : spinAdjoint R Rᴴ = (2 : ℂ) • Z := by
      have hh := lowering_comm_raising n
      change spinAdjoint Rᴴ R = (-2 : ℂ) • Z at hh
      rw [spinAdjoint_apply] at hh ⊢
      rw [← neg_sub (Rᴴ * R), hh, neg_smul, neg_neg]
    rw [jac, hRT, map_zero, add_zero, hrl, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_sub, ← spinAdjoint_apply, hZ, smul_smul, Nat.cast_succ]
  have hC : totalSpinSquared n * P = c • P := by
    have hC' : P * totalSpinSquared n = c • P := spinProjector_mul_casimir n _
    have hh := congrArg Matrix.conjTranspose hC'
    simpa [Matrix.conjTranspose_smul, herm, (totalSpinSquared_isHermitian n).eq, c] using hh
  have hCas : Rᴴ * R * T l = c • T l - Z * (Z * T l) - Z * T l := by
    rw [show Rᴴ * R = _ from lowering_mul_raising n]
    simp only [Z, T, sub_mul, pow_two, ← mul_assoc, hC, Matrix.smul_mul]
  have eq := hs_coefficients l c Z R (T l) (T (l + 1)) (collectiveSpin_isHermitian n 2)
    (hsucc l) (hRT l) hU hUU (sub_eq_iff_eq_add'.mp (hZ l)) hCas
  have realEq := congrArg Complex.re eq
  change _ * (hs (T (l + 1)) (T (l + 1))).re = _ * (hs (T l) (T l)).re
  simp [c, Complex.mul_re, Complex.mul_im] at realEq
  linear_combination realEq
theorem highestTowerNormSq_eq_zero_iff (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    highestTowerNormSq n u l = 0 ↔ spinLevelProjector n u * raisingSpin n ^ l = 0 := by
  let T := spinLevelProjector n u * raisingSpin n ^ l
  have hp := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg
  change (Tᴴ * T).trace.re = 0 ↔ T = 0
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := T)]
  exact ⟨fun h ↦ Complex.ext h hp.2.symm, fun h ↦ congrArg Complex.re h⟩
theorem projected_raising_eq_zero (n : ℕ+) (u : SpinLevel n) {l : ℕ}
    (hl : twiceSectorSpin n u < l) : spinLevelProjector n u * raisingSpin n ^ l = 0 := by
  let j := twiceSectorSpin n u
  have eq := highestTowerNormSq_succ n u j
  change (2 * (j : ℝ) + 3) * highestTowerNormSq n u (j+1) =
    ((j : ℝ)+1) * ((j : ℝ)-j) * ((j : ℝ)+j+2) / 2 * highestTowerNormSq n u j at eq
  have hz := (highestTowerNormSq_eq_zero_iff n u (j+1)).mp
    ((mul_eq_zero.mp (by simpa only [sub_self, mul_zero, zero_mul, zero_div] using eq)).resolve_left
      (by positivity : (2 * (j : ℝ) + 3) ≠ 0))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ l from hl)
  rw [hk, pow_add, ← mul_assoc, hz, zero_mul]
theorem highestTowerNormSq_zero (n : ℕ+) (u : SpinLevel n) :
    highestTowerNormSq n u 0 = spinSectorDimension u.val (twiceSectorSpin n u) := by
  simp only [highestTowerNormSq, pow_zero, mul_one,
    show (spinLevelProjector n u)ᴴ = spinLevelProjector n u from
      (spinProjector_isStarProjection n _).isSelfAdjoint, spinLevelProjector_mul, ite_true]
  rw [spinLevelProjector, trace_spinProjector_level, Complex.natCast_re]
theorem highestTowerNormSq_pos (n : ℕ+) (u : SpinLevel n) {l : ℕ}
    (h : l ≤ twiceSectorSpin n u) : 0 < highestTowerNormSq n u l := by
  have hn := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
    (spinLevelProjector n u * raisingSpin n ^ l)).trace_nonneg).1
  exact lt_of_le_of_ne hn fun hz ↦ projected_raising_ne_zero n l ⟨u,h⟩
    ((highestTowerNormSq_eq_zero_iff n u l).mp hz.symm)
theorem highestTowerNormSq_adjacent (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℝ)
    (highestTowerNormSq n t l * highestTowerNormSq n s 0) * ((j+1-l)*(j+2-l)*(j+3)) =
      (highestTowerNormSq n s l * highestTowerNormSq n t 0) * ((j+1)*(j+l+3)*(j+l+2)) := by
  intro j
  induction l with
  | zero => push_cast; ring
  | succ l ih =>
    let N := highestTowerNormSq n
    have hs := highestTowerNormSq_succ n s l
    have ht := highestTowerNormSq_succ n t l
    change (2*l+3 : ℝ) * N s (l+1) = (l+1) * (j-l) * (j+l+2) / 2 * N s l at hs
    have hcast : (twiceSectorSpin n t : ℝ) = j+2 := by
      change _ = (twiceSectorSpin n s : ℝ) + 2
      exact_mod_cast h
    dsimp only at ht
    rw [hcast] at ht
    change _ * N t (l+1) = _ * N t l at ht
    push_cast
    apply mul_left_cancel₀ (by positivity : (2*l+3 : ℝ) ≠ 0)
    linear_combination (norm := ring) N s 0 * (j-l) * (j+1-l) * (j+3) * ht -
      N t 0 * (j+1) * (j+l+4) * (j+l+3) * hs + (l+1 : ℝ) * (j-l) * (j+l+4) / 2 * ih
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def spinLevelDensity (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  Real.exp (-β * spinLevelEnergy n u) / thermalPartition (workingHamiltonian n) β
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped ComplexOrder
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def highestHSVector (n : ℕ+) (l : ℕ) (u : SpinLevel n) : BitObs[(n : ℕ)] :=
  (((Real.sqrt (highestTowerNormSq n u l))⁻¹ : ℝ) : ℂ) •
    (spinLevelProjector n u * raisingSpin n ^ l)
theorem spinLevelDensity_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    0 < spinLevelDensity n β u :=
  div_pos (Real.exp_pos _) (thermalPartition_pos (hamiltonians_isHermitian n).2 β)
noncomputable def highestKMSVector (n : ℕ+) (β : ℝ) (l : ℕ) (u : SpinLevel n) :
    BitObs[(n : ℕ)] :=
  (((Real.sqrt (spinLevelDensity n β u))⁻¹ : ℝ) : ℂ) • highestHSVector n l u
theorem highestHSVector_block (n : ℕ+) (l : ℕ) (u v : SpinLevel n) :
    spinLevelProjector n v * highestHSVector n l u =
        (if v = u then highestHSVector n l u else 0) ∧
      highestHSVector n l u * spinLevelProjector n v =
        (if v = u then highestHSVector n l u else 0) := by
  let P := spinLevelProjector n
  let R := raisingSpin n
  have hp : Commute (P v) R := (spinLevelProjector_commute_axis n v 0).add_right
    ((spinLevelProjector_commute_axis n v 1).smul_right Complex.I)
  constructor
  · simp only [highestHSVector, Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul]
    split_ifs with he <;> simp [he]
  · simp only [highestHSVector, Matrix.smul_mul, mul_assoc]
    rw [show raisingSpin n ^ l * spinLevelProjector n v = spinLevelProjector n v * raisingSpin n ^ l
      from (hp.pow_right l).eq.symm, ← mul_assoc, spinLevelProjector_mul]
    by_cases he : v = u
    · subst v
      simp
    · simp [he, Ne.symm he]
theorem highestHSVector_invalid (n : ℕ+) {l : ℕ} {u : SpinLevel n} (h : twiceSectorSpin n u < l) :
    highestHSVector n l u = 0 := by
  simp [highestHSVector, projected_raising_eq_zero n u h]
theorem highestHSVector_trace_self (n : ℕ+) (l : ℕ) (u : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    ((highestHSVector n l u)ᴴ * highestHSVector n l u).trace = 1 := by
  let A := spinLevelProjector n u * raisingSpin n ^ l
  let N := highestTowerNormSq n u l
  have hN : 0 < N := highestTowerNormSq_pos n u hu
  have hr : (Aᴴ * A).trace = (N : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
  change (((((Real.sqrt N)⁻¹ : ℝ) : ℂ) • A)ᴴ * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) • A)).trace = 1
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hr,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [← mul_assoc, ← mul_inv, ← pow_two, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
private theorem thermal_block (n : ℕ+) (β : ℝ) (u : SpinLevel n) (X : BitObs[(n : ℕ)])
    (hx : spinLevelProjector n u * X = X) :
    thermalWeight (workingHamiltonian n) β * X = (Real.exp (-β * spinLevelEnergy n u) : ℂ) • X := by
  calc
    _ = (thermalWeight (workingHamiltonian n) β * spinLevelProjector n u) * X := by
      rw [mul_assoc, hx]
    _ = _ := by rw [thermalWeight_spinLevelProjector, Matrix.smul_mul, hx]
theorem highestHSVector_kms (n : ℕ+) (β : ℝ) (l : ℕ) (u v : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    gibbsKMS (workingHamiltonian n) β (highestHSVector n l u) (highestHSVector n l v) =
      if u = v then (spinLevelDensity n β u : ℂ) else 0 := by
  let P := spinLevelProjector n
  let A := highestHSVector n l
  have hP (t : SpinLevel n) : (P t)ᴴ = P t := (spinProjector_isStarProjection n _).isSelfAdjoint
  have hl (t) : P t * A t = A t := by simpa using (highestHSVector_block n l t t).1
  have hr (t) : A t * P t = A t := by simpa using (highestHSVector_block n l t t).2
  have hs (t) : P t * (A t)ᴴ = (A t)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose (hr t)
  change (thermalWeight _ _ * (A u)ᴴ * thermalWeight _ _ * A v).trace / _ = _
  rw [thermal_block n (β / 2) u _ (hs u), mul_assoc _ (thermalWeight _ _) (A v),
    thermal_block n (β / 2) v _ (hl v), Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  by_cases he : u = v
  · subst v
    rw [if_pos rfl, show ((A u)ᴴ * A u).trace = 1 from highestHSVector_trace_self n l u hu]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul, ← Real.exp_add,
      spinLevelDensity, Complex.ofReal_div]
    congr 3
    ring
  · have hz : (A u)ᴴ * A v = 0 := by
      have hsu : (A u)ᴴ * P u = (A u)ᴴ := by
        simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose (hl u)
      calc
        _ = (A u)ᴴ * (P u * A v) := by rw [← mul_assoc, hsu]
        _ = 0 := by rw [show P u * A v = 0 by simpa [he] using (highestHSVector_block n l v u).1,
                       mul_zero]
    simp [he, hz]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace Sl2StarRep
open scoped Matrix.Norms.Operator in
theorem deriv_rotation {d : Type*} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ)
    (hA : Aᴴ = -A) :
    HasDerivAt (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) (spinAdjoint A X) 0 := by
  have he (B : Matrix d d ℂ) : HasDerivAt (fun t : ℝ ↦ exp (t • B)) B 0 := by
    have h := hasDerivAt_exp_smul_const B (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at h
    exact h
  have hd := (he A).mul_const X |>.mul (he (-A))
  have hf : (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) =
      (fun t : ℝ ↦ exp (t • A) * X) * (fun t : ℝ ↦ exp (t • (-A))) := by
    funext t
    simp only [Pi.mul_apply, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, hA]
  rw [hf]
  simp only [smul_neg, zero_smul, neg_zero, exp_zero, mul_one, one_mul, mul_neg] at hd
  simp only [smul_neg, spinAdjoint_apply, sub_eq_add_neg]
  exact hd
open scoped Matrix.Norms.Operator in
theorem rotation_covariant_adjointAxis (n : ℕ+)
    (L : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hc : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
      φ (L X) = L (φ X))
    (a : Fin 3) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    L (adjointAxis n a X) = adjointAxis n a (L X) := by
  let A := (-Complex.I) • collectiveSpin n a
  have hA : Aᴴ = -A := by simp [A, (collectiveSpin_isHermitian n a).eq]
  have he := deriv_rotation A X hA
  let T := (L.restrictScalars ℝ).toContinuousLinearMap
  have hh := T.hasFDerivAt.comp_hasDerivAt 0 he
  have hf : (T ∘ (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ)) =
      fun t : ℝ ↦ exp (t • A) * L X * (exp (t • A))ᴴ := by
    funext t
    have h := hc
      ⟨(axisRotation a t).val,
        Matrix.specialUnitaryGroup_le_unitaryGroup (axisRotation a t).property⟩ X
    change L (exp (t • ((-Complex.I) • collectiveSpin n a)) * X *
      (exp (t • ((-Complex.I) • collectiveSpin n a)))ᴴ) = _
    rw [← collective_axis n a t]
    let U := (collectiveSU2 n (axisRotation a t)).val
    change U * L X * Uᴴ = L (U * X * Uᴴ) at h
    exact h.symm
  rw [hf] at hh
  have hz := hh.unique (deriv_rotation A (L X) hA)
  change L (spinAdjoint A X) = spinAdjoint A (L X) at hz
  simp only [A, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul] at hz
  exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) hz
theorem spinTwirl_adjointAxis (n : ℕ+) (a : Fin 3)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    spinTwirl n (adjointAxis n a X) = adjointAxis n a (spinTwirl n X) :=
  rotation_covariant_adjointAxis n _ (collectiveUnitary_conj_spinTwirl n) a X
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem collective_siteSpin_cyclic {n : ℕ} (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin (a+1) i) = Complex.I • siteSpin (a+2) i ∧
    spinAdjoint (collectiveSpin n a) (siteSpin (a+2) i) = -Complex.I • siteSpin (a+1) i := by
  have hf (a b : Fin 3) : spinAdjoint (collectiveSpin n a) (siteSpin b i) =
      spinAdjoint (siteSpin a i) (siteSpin b i) := by
    simp only [spinAdjoint_apply, collectiveSpin]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      exact sub_eq_zero.mpr (siteSpin_commute_of_ne a b hji).eq
    · simp
  have h (a : Fin 3) : spinAdjoint (siteSpin a i) (siteSpin (a+1) i) =
      Complex.I • siteSpin (a+2) i := by
    rw [spinAdjoint_apply, siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  rw [hf, hf]
  refine ⟨h a, ?_⟩
  have h₁ : a + 2 + 1 = a := by fin_cases a <;> rfl
  have h₂ : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
  have hx := h (a+2)
  rw [h₁, h₂] at hx
  rw [show spinAdjoint (siteSpin a i) (siteSpin (a+2) i) =
    -spinAdjoint (siteSpin (a+2) i) (siteSpin a i)
    by simp only [spinAdjoint_apply]; abel, hx, neg_smul]
noncomputable def siteSpinBlock (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ))
    (a : Fin 3) : BitObs[(n : ℕ)] := spinLevelProjector n v * siteSpin a i * spinLevelProjector n u
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinProposalCoefficient (n : ℕ+) (v u : SpinLevel n) : ℝ :=
  if v = u then if twiceSectorSpin n u = 0 then 0 else ((n : ℕ) + 2 : ℝ) / 4
  else spinJumpRate n 0 v u
theorem spinLevel_twirl (n : ℕ+) (v u : SpinLevel n) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      spinProposalCoefficient n v u • spinLevelProjector n u := by
  unfold spinProposalCoefficient
  by_cases he : v = u
  · subst v
    rw [if_pos rfl]
    have hu := twiceSectorSpin_add n u
    have hmem : twiceSectorSpin n u ∈ doubledSpins n :=
      mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
    by_cases h : twiceSectorSpin n u = 0
    · simp only [spinLevelProjector, h, spinProjector_mul_twirl_self_zero _ (h ▸ hmem), ite_true,
        zero_smul]
    · rw [if_neg h, spinLevelProjector, spinProjector_mul_twirl_self_pos _ _ hmem
        (Nat.pos_of_ne_zero h), ← Complex.coe_smul]
      push_cast
      rfl
  · simp [he, spinLevel_twirl_offdiag n he, spinJumpRate, spinAcceptance]
private theorem spinLevelProjector_hermitian (n : ℕ+) (u : SpinLevel n) :
    (spinLevelProjector n u)ᴴ = spinLevelProjector n u :=
  (spinProjector_isStarProjection n _).isSelfAdjoint
theorem siteSpinBlock_adjoint (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) (a : Fin 3) :
    (siteSpinBlock n u v i a)ᴴ = siteSpinBlock n v u i a := by
  simp only [siteSpinBlock, Matrix.conjTranspose_mul, spinLevelProjector_hermitian,
    (siteSpin_isHermitian _ _).eq, mul_assoc]
theorem siteSpinBlock_gram (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, (B k)ᴴ * B k = spinProposalCoefficient n v u • spinLevelProjector n u := by
  intro B
  let P := spinLevelProjector n
  have he (a : Fin 3) (i : Fin (n : ℕ)) : (B (a,i))ᴴ * B (a,i) =
      P u * ((siteSpin a i)ᴴ * P v * siteSpin a i) * P u := by
    have hid : P v * P v = P v := by rw [spinLevelProjector_mul, if_pos rfl]
    dsimp only [B]
    rw [siteSpinBlock_adjoint]
    simp only [siteSpinBlock, (siteSpin_isHermitian _ _).eq]
    change (P u * siteSpin a i * P v) * (P v * siteSpin a i * P u) = _
    simp only [mul_assoc]
    rw [← mul_assoc (P v) (P v), hid]
  calc
    _ = P u * spinTwirl n (P v) * P u := by
      rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [he, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [spinLevel_twirl, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl]
noncomputable def radialTransitionMass (n : ℕ+) (u v : SpinLevel n) : ℂ :=
  (spinProposalCoefficient n v u : ℂ) * (spinLevelProjector n u).trace
theorem siteSpinBlock_total_trace (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, ((B k)ᴴ * B k).trace = radialTransitionMass n u v := by
  intro B
  rw [← Matrix.trace_sum, siteSpinBlock_gram, Matrix.trace_smul, Complex.real_smul]
  rfl
theorem radialTransitionMass_symm (n : ℕ+) (u v : SpinLevel n) :
    radialTransitionMass n u v = radialTransitionMass n v u := by
  rw [← siteSpinBlock_total_trace, ← siteSpinBlock_total_trace]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm, siteSpinBlock_adjoint, siteSpinBlock_adjoint]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem same_site_axis (n : ℕ) (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin a i) = 0 := by
  simp only [collectiveSpin, spinAdjoint_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i
  · subst j
    exact sub_self _
  · exact sub_eq_zero.mpr (siteSpin_commute_of_ne a a h).eq
theorem raising_siteSpin_cartesian (n : ℕ) (i : Fin n) :
    let D := spinAdjoint (raisingSpin n)
    let J := fun a ↦ siteSpin a i
    D (J 0) = J 2 ∧ D (J 1) = Complex.I • J 2 ∧ D (J 2) = -(J 0 + Complex.I • J 1) := by
  intro D J
  have hd (b : Fin 3) : D (J b) =
      spinAdjoint (collectiveSpin n 0) (J b) +
        Complex.I • spinAdjoint (collectiveSpin n 1) (J b) := by
    simp only [D, raisingSpin, spinAdjoint_apply, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  obtain ⟨hxy, hxz⟩ := collective_siteSpin_cyclic i 0
  obtain ⟨hyz, hyx⟩ := collective_siteSpin_cyclic i 1
  change spinAdjoint (collectiveSpin n 0) (J 1) = Complex.I • J 2 at hxy
  change spinAdjoint (collectiveSpin n 0) (J 2) = -Complex.I • J 1 at hxz
  change spinAdjoint (collectiveSpin n 1) (J 2) = Complex.I • J 0 at hyz
  change spinAdjoint (collectiveSpin n 1) (J 0) = -Complex.I • J 2 at hyx
  have dx : D (J 0) = J 2 := by
    rw [hd, same_site_axis n i 0, zero_add, hyx, smul_smul]
    norm_num [J]
  have dy : D (J 1) = Complex.I • J 2 := by
    rw [hd, same_site_axis n i 1, smul_zero, add_zero, hxy]
  have dz : D (J 2) = -(J 0 + Complex.I • J 1) := by
    rw [hd, hxz, hyz, smul_smul, Complex.I_mul_I, neg_one_smul, neg_smul]
    change -(Complex.I • J 1) + -J 0 = -(J 0 + Complex.I • J 1)
    abel
  exact ⟨dx, dy, dz⟩
theorem raising_cube_siteSpin (n : ℕ) (i : Fin n) (a : Fin 3) :
    (spinAdjoint (raisingSpin n) ^ 3) (siteSpin a i) = 0 := by
  let D := spinAdjoint (raisingSpin n)
  let J := fun a ↦ siteSpin a i
  obtain ⟨dx,dy,dz⟩ := raising_siteSpin_cartesian n i
  change D (J 0) = J 2 at dx
  change D (J 1) = Complex.I • J 2 at dy
  change D (J 2) = -(J 0 + Complex.I • J 1) at dz
  have zero : D (D (J 2)) = 0 := by
    rw [dz, map_neg, map_add, map_smul, dx, dy, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, neg_zero]
  change D (D (D (J a))) = 0
  fin_cases a
  · change D (D (D (J 0))) = 0
    rw [dx, zero]
  · change D (D (D (J 1))) = 0
    rw [dy, map_smul, map_smul, zero, smul_zero]
  · change D (D (D (J 2))) = 0
    rw [zero, map_zero]
theorem spinTwirl_raising_third_difference (n l : ℕ) (P : Obs[n]) :
    let R := raisingSpin n
    spinTwirl n (P * R ^ (l+3)) =
      (3 : ℂ) • (spinTwirl n (P * R ^ (l+2)) * R) -
      (3 : ℂ) • (spinTwirl n (P * R ^ (l+1)) * R ^ 2) + spinTwirl n (P * R ^ l) * R ^ 3 := by
  intro R
  have localEq (i : Fin n) (a : Fin 3) :
      let J := siteSpin a i
      J * (P * R ^ (l+3)) * J =
        (3 : ℂ) • (J * (P * R ^ (l+2)) * J * R) -
        (3 : ℂ) • (J * (P * R ^ (l+1)) * J * R ^ 2) + J * (P * R ^ l) * J * R ^ 3 := by
    intro J
    have zero : spinAdjoint R (spinAdjoint R (spinAdjoint R J)) = 0 := raising_cube_siteSpin n i a
    have hh := congrArg (fun B ↦ (J * P * R ^ l) * B) zero
    simp only [spinAdjoint_apply, mul_zero, mul_sub, sub_mul, ← mul_assoc] at hh
    simp only [pow_succ, pow_zero, mul_one, ← mul_assoc]
    linear_combination (norm := module) hh
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ localEq i a
theorem spinTwirl_mem_tensorSector (n : ℕ+) (l : ℕ) (q : ℤ) {X : Obs[(n : ℕ)]}
    (hX : X ∈ physicalTensorSector n l q) : spinTwirl n X ∈ physicalTensorSector n l q := by
  obtain ⟨V, hV, rfl⟩ := hX
  have hperm : spinTwirl n V.val ∈ permutationInvariant n := by
    apply (mem_permutationInvariant_iff _ _).mpr
    intro σ
    rw [sitePermutation_conj_spinTwirl, (mem_permutationInvariant_iff _ _).mp V.property σ]
  refine ⟨⟨spinTwirl n V.val, hperm⟩, (mem_invariantTensorSector_iff _).mpr ?_, rfl⟩
  obtain ⟨hc, hz⟩ := (mem_invariantTensorSector_iff _).mp hV
  have comm : observableCasimir n (spinTwirl n V.val) =
      spinTwirl n (observableCasimir n V.val) := by
    simp only [observableCasimir, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change adjointAxis n a (adjointAxis n a (spinTwirl n V.val)) =
      spinTwirl n (adjointAxis n a (adjointAxis n a V.val))
    rw [spinTwirl_adjointAxis, spinTwirl_adjointAxis]
  exact ⟨by rw [comm, hc, map_smul], by rw [← spinTwirl_adjointAxis, hz, map_smul]⟩
theorem spinTwirl_tower_block_scalar (n : ℕ+) (u t : SpinLevel n) (l : ℕ)
    (ht : l ≤ twiceSectorSpin n t) :
    ∃ c : ℂ, spinLevelProjector n t * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      c • (spinLevelProjector n t * raisingSpin n ^ l) := by
  by_cases hu : l ≤ twiceSectorSpin n u
  · apply highestTensor_block_scalar n l ⟨t, ht⟩
    apply spinTwirl_mem_tensorSector
    rw [physicalTensorSector_highest]
    exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
  · exact ⟨0, by rw [projected_raising_eq_zero n u (by omega), map_zero, mul_zero, zero_smul]⟩
theorem spinTwirl_tower_quadratic (n : ℕ+) (u t : SpinLevel n)
    (ht : 2 ≤ twiceSectorSpin n t) :
    ∃ a b : ℂ, ∀ l : ℕ, spinLevelProjector n t *
        spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      ((spinProposalCoefficient n u t : ℂ) + l*a + (l : ℂ)^2*b) •
        (spinLevelProjector n t * raisingSpin n ^ l) := by
  let P := spinLevelProjector n t
  let Q := spinLevelProjector n u
  let R := raisingSpin n
  let c : ℂ := spinProposalCoefficient n u t
  obtain ⟨c₁, h₁⟩ := spinTwirl_tower_block_scalar n u t 1 (by omega)
  obtain ⟨c₂, h₂⟩ := spinTwirl_tower_block_scalar n u t 2 ht
  let b := (c₂ - 2*c₁ + c) / 2
  let a := c₁ - c - b
  let f (k : ℕ) : ℂ := c + k*a + (k : ℂ)^2*b
  refine ⟨a, b, ?_⟩
  change ∀ l : ℕ, P * spinTwirl n (Q * R ^ l) = f l • (P * R ^ l)
  intro l
  induction l using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, mul_one, f, Nat.cast_zero, zero_mul, add_zero,
        zero_pow (by decide : 2 ≠ 0)]
      exact spinLevel_twirl n u t
    | 1 =>
      rw [show f 1 = c₁ by dsimp [f,a]; ring]
      exact h₁
    | 2 =>
      rw [show f 2 = c₂ by dsimp [f,a,b]; ring]
      exact h₂
    | k+3 =>
      rw [spinTwirl_raising_third_difference]
      change P * ((3 : ℂ) • (spinTwirl n (Q * R ^ (k+2)) * R) -
        (3 : ℂ) • (spinTwirl n (Q * R ^ (k+1)) * R ^ 2) + spinTwirl n (Q * R ^ k) * R ^ 3) = _
      simp only [mul_add, mul_sub, Matrix.mul_smul, ← mul_assoc, ih k (by omega),
        ih (k+1) (by omega), ih (k+2) (by omega), Matrix.smul_mul, smul_smul]
      have hpower (i j : ℕ) : P * R ^ i * R ^ j = P * R ^ (i+j) := by rw [mul_assoc, pow_add]
      have hlast : P * R ^ (k+2) * R = P * R ^ (k+3) := by rw [mul_assoc, pow_succ R (k+2)]
      rw [hpower, hpower, hlast]
      simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      module
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped ComplexOrder
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem spinTwirl_hs_selfAdjoint (n : ℕ) (A B : Obs[n]) :
    ((spinTwirl n A)ᴴ * B).trace = (Aᴴ * spinTwirl n B).trace := by
  simp only [spinTwirl_apply, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Finset.sum_mul, Finset.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simp only [(siteSpin_isHermitian a i).eq, mul_assoc]
  rw [Matrix.trace_mul_comm (siteSpin a i) (Aᴴ * (siteSpin a i * B))]
  simp only [mul_assoc]
private theorem insert_projector (n : ℕ+) (u : SpinLevel n) (l : ℕ) (B : Obs[(n : ℕ)]) :
    let P := spinLevelProjector n u
    let A := P * raisingSpin n ^ l
    (Aᴴ * B).trace = (Aᴴ * (P * B)).trace := by
  intro P A
  have eq : P * A = A := by
    simp [A, P, ← mul_assoc, spinLevelProjector_mul]
  have hh := congrArg Matrix.conjTranspose eq
  have hp : Pᴴ = P := (spinProjector_isStarProjection n _).isSelfAdjoint
  rw [conjTranspose_mul, hp] at hh
  rw [← mul_assoc, hh]
private theorem norm_trace (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    let T := spinLevelProjector n u * raisingSpin n ^ l
    (Tᴴ * T).trace = (highestTowerNormSq n u l : ℂ) := by
  intro T
  change (Tᴴ * T).trace = ((Tᴴ * T).trace.re : ℂ)
  refine Complex.ext rfl ?_
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg).2.symm
theorem spinTwirl_tower_reciprocity (n : ℕ+) (u v : SpinLevel n) (l : ℕ) (a b : ℂ)
    (hu : spinLevelProjector n v * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      a • (spinLevelProjector n v * raisingSpin n ^ l))
    (hv : spinLevelProjector n u * spinTwirl n (spinLevelProjector n v * raisingSpin n ^ l) =
      b • (spinLevelProjector n u * raisingSpin n ^ l)) :
    star a * highestTowerNormSq n v l = b * highestTowerNormSq n u l := by
  let T := fun u ↦ spinLevelProjector n u * raisingSpin n ^ l
  let W := spinTwirl (n : ℕ)
  have ins : ((W (T u))ᴴ * T v).trace =
      ((spinLevelProjector n v * W (T u))ᴴ * T v).trace := by
    have hid : spinLevelProjector n v * T v = T v := by
      simp [T, ← mul_assoc, spinLevelProjector_mul]
    simp only [conjTranspose_mul, show (spinLevelProjector n v)ᴴ = spinLevelProjector n v from
      (spinProjector_isStarProjection n _).isSelfAdjoint, mul_assoc, hid]
  have eq := spinTwirl_hs_selfAdjoint n (T u) (T v)
  change ((W (T u))ᴴ * T v).trace = ((T u)ᴴ * W (T v)).trace at eq
  rw [ins, insert_projector n u l (W (T v)), hu, hv] at eq
  simpa only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    T, norm_trace] using eq
theorem spinTwirl_tower_absent (n : ℕ+) (l : ℕ) (u t : SpinLevel n)
    (ht : twiceSectorSpin n t < l) :
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) = 0 := by
  classical
  by_cases hu : l ≤ twiceSectorSpin n u
  · have hm : spinLevelProjector n u * raisingSpin n ^ l ∈ physicalTensorSector n l l := by
      rw [physicalTensorSector_highest]
      exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
    have h := spinTwirl_mem_tensorSector n l l hm
    rw [physicalTensorSector_highest, ← Fintype.range_linearCombination] at h
    obtain ⟨f, hf⟩ := h
    rw [← hf, Fintype.linearCombination_apply, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro m _
    have hne : t ≠ m.val := fun he ↦ by rw [he] at ht; have := m.property; omega
    rw [Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul, if_neg hne, zero_mul, smul_zero]
  · rw [projected_raising_eq_zero n u (by omega), map_zero, mul_zero]
theorem spinTwirl_tower_nonadjacent (n : ℕ+) (l : ℕ) (u v : SpinLevel n)
    (he : twiceSectorSpin n v ≠ twiceSectorSpin n u)
    (hup : twiceSectorSpin n v + 2 ≠ twiceSectorSpin n u)
    (hdown : twiceSectorSpin n u + 2 ≠ twiceSectorSpin n v) :
    spinLevelProjector n v * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  have h : spinLevelProjector n v * siteSpin a i * spinLevelProjector n u = 0 :=
    siteSpin_block_eq_zero_of_nonadjacent i a _ _ he hup hdown
  rw [h, zero_mul, zero_mul]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def adjacentTowerFactor (j l : ℕ) : ℝ :=
  let h := (j : ℝ) + 2
  Real.sqrt ((h^2 - (l : ℝ)^2) * (h^2 - ((l : ℝ)+1)^2) / (h^2 * (h^2-1)))
noncomputable def towerTwirlCoefficient (n : ℕ+) (l : ℕ) (u t : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let k := twiceSectorSpin n t
  if u = t then
    spinProposalCoefficient n u u * (1 - 2 * l * (l+1) / ((j : ℝ) * (j+2)))
  else if j+2 = k ∨ k+2 = j then
    Real.sqrt (spinProposalCoefficient n u t * spinProposalCoefficient n t u) *
      adjacentTowerFactor (min j k) l
  else 0
theorem spinProposalCoefficient_nonneg (n : ℕ+) (u t : SpinLevel n) :
    0 ≤ spinProposalCoefficient n u t := by
  unfold spinProposalCoefficient
  split
  · split <;> positivity
  · exact spinJumpRate_nonneg n 0 _ _
theorem towerTwirlCoefficient_nonneg_of_ne (n : ℕ+) (l : ℕ) {u t : SpinLevel n} (h : u ≠ t) :
    0 ≤ towerTwirlCoefficient n l u t := by
  simp only [towerTwirlCoefficient, if_neg h, adjacentTowerFactor]
  split <;> positivity
theorem adjacentTowerFactor_antitone {j a b : ℕ} (hab : a ≤ b) (hb : b ≤ j) :
    adjacentTowerFactor j b ≤ adjacentTowerFactor j a := by
  let h := (j : ℝ) + 2
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ j := by exact_mod_cast hb
  have hbig : (b : ℝ) + 1 ≤ h := by dsimp [h]; linarith
  have hbig' : (b : ℝ) ≤ h := by linarith
  have hden : 0 ≤ h^2 * (h^2-1) := by
    have hh : 2 ≤ h := by dsimp [h]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith [sq_nonneg (h^2 - 1), sq_nonneg (h-1)]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hden
  apply mul_le_mul
  · exact sub_le_sub_left (sq_le_sq' (by linarith) hab') _
  · exact sub_le_sub_left (sq_le_sq' (by linarith) (by linarith : (a : ℝ)+1 ≤ b+1)) _
  · exact sub_nonneg.mpr (sq_le_sq' (by linarith) hbig)
  · exact sub_nonneg.mpr (sq_le_sq' (by linarith) (hab'.trans hbig'))
theorem towerTwirlCoefficient_antitone (n : ℕ+) (u t : SpinLevel n) {a b : ℕ}
    (hab : a ≤ b) (hu : b ≤ twiceSectorSpin n u) (ht : b ≤ twiceSectorSpin n t) :
    towerTwirlCoefficient n b u t ≤ towerTwirlCoefficient n a u t := by
  by_cases he : u = t
  · subst t
    simp only [towerTwirlCoefficient, ite_true]
    apply mul_le_mul_of_nonneg_left _ (spinProposalCoefficient_nonneg n u u)
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simp only [towerTwirlCoefficient, if_neg he]
    split
    · exact mul_le_mul_of_nonneg_left (adjacentTowerFactor_antitone hab (le_min hu ht))
        (Real.sqrt_nonneg _)
    · rfl
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem spinTwirl_tower_lower_input (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℂ)
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
      ((spinProposalCoefficient n s t : ℂ) * (j+1-l) * (j+2-l) / ((j+1)*(j+2))) •
        (spinLevelProjector n t * raisingSpin n ^ l) := by
  let j := twiceSectorSpin n s
  let c : ℂ := spinProposalCoefficient n s t
  obtain ⟨a,b,hQ⟩ := spinTwirl_tower_quadratic n s t (by omega)
  have zero (k : ℕ) (hk : j < k) (ht : k ≤ twiceSectorSpin n t) :
      c + k*a + (k : ℂ)^2*b = 0 := by
    have eq := hQ k
    rw [projected_raising_eq_zero n s hk, map_zero, mul_zero] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_right (projected_raising_ne_zero n k ⟨t,ht⟩)
  have h₁ := zero (j+1) (by omega) (by omega)
  have h₂ := zero (j+2) (by omega) (by omega)
  push_cast at h₁ h₂
  rw [hQ]
  congr 1
  change c + l*a + (l : ℂ)^2*b = c*((j : ℂ)+1-l)*(j+2-l)/((j+1)*(j+2))
  have hpos (k : ℕ) (hk : 0 < k) : ((j : ℂ)+k) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.add_pos_right j hk))
  have den : ((j : ℂ)+1)*((j : ℂ)+2) ≠ 0 := by
    simpa using mul_ne_zero (hpos 1 (by decide)) (hpos 2 (by decide))
  apply (eq_div_iff den).mpr
  linear_combination (l : ℂ) * (j+2) * (j+2-l) * h₁ +
    (l : ℂ) * (j+1) * (l-j-1) * h₂
theorem spinProposalCoefficient_balance (n : ℕ+) (s t : SpinLevel n) :
    spinProposalCoefficient n s t * highestTowerNormSq n t 0 =
      spinProposalCoefficient n t s * highestTowerNormSq n s 0 := by
  simpa only [radialTransitionMass, spinLevelProjector, trace_spinProjector_level,
    highestTowerNormSq_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      using congrArg Complex.re (radialTransitionMass_symm n t s)
theorem adjacent_coeff_balance (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℝ)
    spinProposalCoefficient n s t * (j+1-l) * (j+2-l) / ((j+1)*(j+2)) * highestTowerNormSq n t l =
      spinProposalCoefficient n t s * (j+l+2) * (j+l+3) / ((j+2)*(j+3)) *
        highestTowerNormSq n s l := by
  intro j
  let A := spinProposalCoefficient n s t
  let B := spinProposalCoefficient n t s
  let S := highestTowerNormSq n s
  let T := highestTowerNormSq n t
  have hb : A * T 0 = B * S 0 := spinProposalCoefficient_balance n s t
  have hn := highestTowerNormSq_adjacent n s t h l
  change (T l * S 0) * ((j+1-l)*(j+2-l)*(j+3)) =
    (S l * T 0) * ((j+1)*(j+l+3)*(j+l+2)) at hn
  have hS : S 0 ≠ 0 := (highestTowerNormSq_pos n s (Nat.zero_le _)).ne'
  have jp : 0 ≤ j := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ hS
  change S 0 * ((A * (j+1-l) * (j+2-l) * T l) * ((j+2)*(j+3))) =
    S 0 * ((B * (j+l+2) * (j+l+3) * S l) * ((j+1)*(j+2)))
  linear_combination A*(j+2)*hn + S l*(j+1)*(j+2)*(j+l+2)*(j+l+3)*hb
theorem spinTwirl_tower_upper_input (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℂ)
    spinLevelProjector n s * spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      ((spinProposalCoefficient n t s : ℂ) * (j+l+2) * (j+l+3) / ((j+2)*(j+3))) •
        (spinLevelProjector n s * raisingSpin n ^ l) := by
  dsimp only
  by_cases hs : l ≤ twiceSectorSpin n s
  · obtain ⟨b,hb⟩ := spinTwirl_tower_block_scalar n t s l hs
    let j := (twiceSectorSpin n s : ℝ)
    let A := spinProposalCoefficient n s t * (j+1-l) * (j+2-l) / ((j+1)*(j+2))
    let B := spinProposalCoefficient n t s * (j+l+2) * (j+l+3) / ((j+2)*(j+3))
    have hf := spinTwirl_tower_lower_input n s t h l
    have hf' : spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
        (A : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
      simpa only [A, j, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        using hf
    have eq := spinTwirl_tower_reciprocity n s t l A b hf' hb
    have he : A * highestTowerNormSq n t l = B * highestTowerNormSq n s l :=
      adjacent_coeff_balance n s t h l
    have he' : (A : ℂ) * highestTowerNormSq n t l = (B : ℂ) * highestTowerNormSq n s l := by
      exact_mod_cast he
    have hn : ((highestTowerNormSq n s l : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (highestTowerNormSq_pos n s hs).ne'
    rw [Complex.star_def, Complex.conj_ofReal, he'] at eq
    have hb' := mul_right_cancel₀ hn eq.symm
    rw [hb, hb']
    simp only [B, j, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
  · have hh : twiceSectorSpin n s < l := by omega
    rw [spinTwirl_tower_absent n l t s hh, projected_raising_eq_zero n s hh, smul_zero]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
private theorem normalize_pair {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (ht : 0 < t) (hbal : a * t = b * s) (hc2 : c ^ 2 = a * b) :
    (Real.sqrt s)⁻¹ * a = c * (Real.sqrt t)⁻¹ ∧
      (Real.sqrt t)⁻¹ * b = c * (Real.sqrt s)⁻¹ := by
  have main {a b s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t)
      (hbal : a * t = b * s) (hc2 : c ^ 2 = a * b) :
      (Real.sqrt s)⁻¹ * a = c * (Real.sqrt t)⁻¹ := by
    have he : a * Real.sqrt t = c * Real.sqrt s := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hs.le, hc2]
      linear_combination a * hbal
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr ht).ne']
    linarith
  exact ⟨main ha hs ht hbal hc2, main hb ht hs hbal.symm (hc2.trans (mul_comm _ _))⟩
theorem adjacent_normalized (n : ℕ+) (s t : SpinLevel n) (l : ℕ)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (hs : l ≤ twiceSectorSpin n s) :
    spinLevelProjector n t * spinTwirl n (highestHSVector n l s) =
      (towerTwirlCoefficient n l s t : ℂ) • highestHSVector n l t ∧
      spinLevelProjector n s * spinTwirl n (highestHSVector n l t) =
      (towerTwirlCoefficient n l t s : ℂ) • highestHSVector n l s := by
  let j := (twiceSectorSpin n s : ℝ)
  let p := spinProposalCoefficient n s t
  let q := spinProposalCoefficient n t s
  let a := p*(j+1-l)*(j+2-l)/((j+1)*(j+2))
  let b := q*(j+l+2)*(j+l+3)/((j+2)*(j+3))
  let c := towerTwirlCoefficient n l s t
  have he : s ≠ t := by rintro rfl; omega
  have hmin : twiceSectorSpin n s ≤ twiceSectorSpin n t := by omega
  have hc : c = Real.sqrt (p*q) * adjacentTowerFactor (twiceSectorSpin n s) l := by
    simp [c, towerTwirlCoefficient, he, h, p, q]
  have hsym : towerTwirlCoefficient n l t s = c := by
    rw [hc]
    simp [towerTwirlCoefficient, he.symm, h, p, q, mul_comm]
  have hp : 0 ≤ p := spinProposalCoefficient_nonneg n _ _
  have hq : 0 ≤ q := spinProposalCoefficient_nonneg n _ _
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have hl : (l : ℝ) ≤ j := by
    change _ ≤ (twiceSectorSpin n s : ℝ)
    exact_mod_cast hs
  have ha : 0 ≤ a :=
    div_nonneg (mul_nonneg (mul_nonneg hp (by linarith)) (by linarith)) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc0 : 0 ≤ c := towerTwirlCoefficient_nonneg_of_ne n l he
  have r1 : 0 ≤ (j+2)^2 - (l : ℝ)^2 := sub_nonneg.mpr (sq_le_sq' (by linarith) (by linarith))
  have r2 : 0 ≤ (j+2)^2 - ((l : ℝ)+1)^2 :=
    sub_nonneg.mpr (sq_le_sq' (by linarith) (by linarith))
  have den : 0 < (j+2)^2-1 := by nlinarith [sq_nonneg j]
  have hc2 : c ^ 2 = a * b := by
    rw [hc, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
    change p*q * (Real.sqrt (((j+2)^2-l^2)*((j+2)^2-(l+1)^2)/((j+2)^2*((j+2)^2-1))))^2 = _
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg r1 r2) (by positivity))]
    dsimp [a,b]
    field_simp
    ring
  have normed := normalize_pair ha hb hc0 (highestTowerNormSq_pos n s hs)
    (highestTowerNormSq_pos n t (hs.trans hmin)) (adjacent_coeff_balance n s t h l) hc2
  have castLow : spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
      (a : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
    simpa only [a, j, p, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
      spinTwirl_tower_lower_input n s t h l
  have castHigh : spinLevelProjector n s *
      spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      (b : ℂ) • (spinLevelProjector n s * raisingSpin n ^ l) := by
    simpa only [b, j, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using spinTwirl_tower_upper_input n s t h l
  rw [hsym]
  simp only [highestHSVector, map_smul, Matrix.mul_smul, castLow, castHigh, smul_smul]
  exact ⟨congrArg (fun x : ℂ ↦ x • _) (by exact_mod_cast normed.1),
    congrArg (fun x : ℂ ↦ x • _) (by exact_mod_cast normed.2)⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem site_differences (n : ℕ) (i : Fin n) :
    let J := fun a ↦ siteSpin a i
    let D := spinAdjoint (raisingSpin n)
    (∑ a, J a * D (J a)) = -(J 0 + Complex.I • J 1) ∧
      (∑ a, J a * D (D (J a))) = 0 := by
  intro J D
  obtain ⟨dx,dy,dz⟩ := raising_siteSpin_cartesian n i
  change D (J 0) = J 2 at dx
  change D (J 1) = Complex.I • J 2 at dy
  change D (J 2) = -(J 0 + Complex.I • J 1) at dz
  have ddz : D (D (J 2)) = 0 := by
    rw [dz, map_neg, map_add, map_smul, dx, dy, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, neg_zero]
  have sqr (a : Fin 3) : J a * J a = (1/4 : ℂ) • 1 := by
    simpa only [pow_two] using siteSpin_sq a i
  have hxy : J 0 * J 1 = (Complex.I / 2) • J 2 := siteSpin_mul_cyclic 0 i
  have hyx : J 1 * J 0 = (-Complex.I / 2) • J 2 := siteSpin_mul_anticyclic 0 i
  have hyz : J 1 * J 2 = (Complex.I / 2) • J 0 := siteSpin_mul_cyclic 1 i
  have hzy : J 2 * J 1 = (-Complex.I / 2) • J 0 := siteSpin_mul_anticyclic 1 i
  have hzx : J 2 * J 0 = (Complex.I / 2) • J 1 := siteSpin_mul_cyclic 2 i
  have hxz : J 0 * J 2 = (-Complex.I / 2) • J 1 := siteSpin_mul_anticyclic 2 i
  constructor
  · rw [Fin.sum_univ_three, dx, dy, dz, mul_neg, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      hyz, hzy, hzx, hxz]
    match_scalars <;> ring_nf
    norm_num
  · rw [Fin.sum_univ_three, ddz, dx, dy, map_smul, dz, mul_zero, add_zero]
    simp only [Matrix.mul_smul, mul_neg, mul_add, sqr, hxy, hyx]
    match_scalars <;> ring_nf
    norm_num
private theorem twirl_first_two (n : ℕ) :
    let R := raisingSpin n
    let c := (3 * n / 4 : ℂ)
    spinTwirl n R = (c-1) • R ∧ spinTwirl n (R^2) = (c-2) • (R^2) := by
  intro R c
  let F (k : ℕ) := ∑ i : Fin n, ∑ a : Fin 3, siteSpin a i * (spinAdjoint R ^ k) (siteSpin a i)
  have h₁ : F 1 = -R := by
    have h i : (∑ a : Fin 3, siteSpin a i * (spinAdjoint R ^ 1) (siteSpin a i)) =
        -(siteSpin 0 i + Complex.I • siteSpin 1 i) := (site_differences n i).1
    simp only [F, h, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
    rfl
  have h₂ : F 2 = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ (site_differences n i).2
  have h₀ : F 0 = c • 1 := by
    simpa only [F, pow_zero, Module.End.one_apply, spinTwirl_apply, one_mul, mul_one,
      (siteSpin_isHermitian _ _).eq] using spinTwirl_one n
  have d₁ : spinTwirl n R = F 0 * R + F 1 := by
    simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, F, pow_one, pow_zero,
      Module.End.one_apply, Finset.sum_mul, ← Finset.sum_add_distrib, spinAdjoint_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by noncomm_ring
  have d₂ : spinTwirl n (R^2) = F 0 * R^2 + (2 : ℂ) • (F 1 * R) + F 2 := by
    simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, F, pow_one, pow_zero,
      Module.End.one_apply, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    change _ = _ + (2 : ℂ) • (_ * spinAdjoint R (siteSpin a i) * R) +
      _ * spinAdjoint R (spinAdjoint R (siteSpin a i))
    rw [show (2 : ℂ) • (siteSpin a i * spinAdjoint R (siteSpin a i) * R) =
        (siteSpin a i * spinAdjoint R (siteSpin a i) * R) +
          (siteSpin a i * spinAdjoint R (siteSpin a i) * R) by module]
    simp only [spinAdjoint_apply]
    noncomm_ring
  rw [d₁, d₂, h₀, h₁, h₂, add_zero, Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul,
    neg_mul, ← pow_two]
  constructor <;> module
theorem spinTwirl_raising_pow (n l : ℕ) :
    spinTwirl n (raisingSpin n ^ l) = (3 * n / 4 - l : ℂ) • (raisingSpin n ^ l) := by
  let R := raisingSpin n
  let c := (3 * n / 4 : ℂ)
  change spinTwirl n (R ^ l) = (c-l) • (R ^ l)
  induction l using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using spinTwirl_one n
    | 1 => simpa using (twirl_first_two n).1
    | 2 => simpa using (twirl_first_two n).2
    | k+3 =>
      have hh := spinTwirl_raising_third_difference n k 1
      simp only [one_mul] at hh
      change spinTwirl n (R ^ (k+3)) = (3 : ℂ) • (spinTwirl n (R ^ (k+2)) * R) -
        (3 : ℂ) • (spinTwirl n (R ^ (k+1)) * R^2) + spinTwirl n (R^k) * R^3 at hh
      rw [hh, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
      simp only [Matrix.smul_mul, smul_smul, ← pow_add, ← pow_succ]
      push_cast
      module
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem sum_predecessor {N : ℕ} {M : Type*} [AddCommMonoid M]
    (t : Fin (N + 1)) (A : M) (h : t.val = 0 → A = 0) :
    (∑ v : Fin (N + 1), if t.val = v.val+1 then A else 0) = A := by
  by_cases hz : t.val = 0
  · simp [h hz]
  let v : Fin (N + 1) := ⟨t.val-1, by have := t.isLt; omega⟩
  have hv : t.val = v.val+1 := by dsimp [v]; omega
  have hu (u : Fin (N + 1)) : t.val = u.val+1 ↔ u = v := by
    constructor
    · intro he
      apply Fin.ext
      omega
    · rintro rfl
      exact hv
  simp [hu]
private theorem sum_successor {N : ℕ} {M : Type*} [AddCommMonoid M]
    (t : Fin (N + 1)) (A : M) (h : t.val = N → A = 0) :
    (∑ v : Fin (N + 1), if v.val = t.val+1 then A else 0) = A := by
  by_cases hz : t.val = N
  · simp [h hz]
  let v : Fin (N + 1) := ⟨t.val+1, by have := t.isLt; omega⟩
  have hu (u : Fin (N + 1)) : u.val = t.val+1 ↔ u = v := by
    constructor
    · intro he
      exact Fin.ext (show u.val = v.val from he)
    · rintro rfl
      rfl
  simp [hu]
theorem spinTwirl_tower_diagonal (n : ℕ+) (t : SpinLevel n) (l : ℕ)
    (hl : l ≤ twiceSectorSpin n t) :
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      (towerTwirlCoefficient n l t t : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
  by_cases hl0 : l = 0
  · subst l
    simpa [towerTwirlCoefficient] using spinLevel_twirl n t t
  let j := twiceSectorSpin n t
  let k := t.val
  let J := (j : ℂ)
  let K := (k : ℂ)
  let L := (l : ℂ)
  let R := raisingSpin n
  let P := spinLevelProjector n
  let X := P t * R ^ l
  let F := fun v : SpinLevel n ↦ P t * spinTwirl n (P v * R ^ l)
  let upper := K * (J+L+2) * (J+L+3) / (2*(J+1)*(J+2))
  let lower := (K+J+1) * (J-1-L) * (J-L) / (2*(J+1)*J)
  have ht := twiceSectorSpin_add n t
  have hj : j ≠ 0 := by change twiceSectorSpin n t ≠ 0; omega
  have hJ : J ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hpos (z : ℕ) (hz : 0 < z) : ((j+z : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right j hz))
  have h₁ : J+1 ≠ 0 := by simpa [J] using hpos 1 (by decide)
  have h₂ : J+2 ≠ 0 := by simpa [J] using hpos 2 (by decide)
  have h₃ : J+3 ≠ 0 := by simpa [J] using hpos 3 (by decide)
  have ident (v : SpinLevel n) : F v =
      (if v = t then F t else 0) + (if t.val = v.val+1 then upper • X else 0) +
        (if v.val = t.val+1 then lower • X else 0) := by
    have hv := twiceSectorSpin_add n v
    by_cases he : v = t
    · subst v
      simp
    rw [if_neg he, zero_add]
    by_cases hU : t.val = v.val+1
    · have hD : v.val ≠ t.val+1 := by omega
      rw [if_pos hU, if_neg hD, add_zero]
      have hh : twiceSectorSpin n v = j+2 := by dsimp [j]; omega
      have hp := spinTwirl_tower_upper_input n t v hh l
      have hc : spinProposalCoefficient n v t = spinUpProposal k j := by
        simp only [k, j, spinProposalCoefficient, if_neg he, spinJumpRate_up n 0 v t hU,
          spinAcceptance, zero_mul, neg_zero, Real.exp_zero, min_self, mul_one]
      dsimp only [F, X, P, R]
      rw [hp, hc]
      congr 1
      dsimp only [spinUpProposal]
      push_cast
      change ((J+3)/(J+1)*K/2)*(J+L+2)*(J+L+3)/((J+2)*(J+3)) = upper
      dsimp only [upper]
      field_simp
    · rw [if_neg hU, zero_add]
      by_cases hD : v.val = t.val+1
      · rw [if_pos hD]
        have hh : j = twiceSectorSpin n v+2 := by dsimp [j]; omega
        have hp := spinTwirl_tower_lower_input n v t hh l
        have hc : spinProposalCoefficient n v t = spinDownProposal k j := by
          simp only [k, j, spinProposalCoefficient, if_neg he, spinJumpRate_down n 0 v t hD,
            spinAcceptance, zero_mul, neg_zero, Real.exp_zero, min_self, mul_one]
        dsimp only [F, X, P, R]
        rw [hp, hc]
        congr 1
        let b := twiceSectorSpin n v
        have hjb : (j : ℂ) = (b : ℂ)+2 := by exact_mod_cast hh
        dsimp only [lower, J, K, L, spinDownProposal]
        push_cast
        rw [hjb]
        change (((b : ℂ)+2-1)/((b : ℂ)+2+1)*((k : ℂ)+(b+2)+1)/2) *
          ((b : ℂ)+1-l)*(b+2-l)/((b+1)*(b+2)) = _
        have hB (z : ℕ) (hz : 0 < z) : ((b+z : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        have hb1 : (b : ℂ)+1 ≠ 0 := by simpa using hB 1 (by decide)
        have hb2 : (b : ℂ)+2 ≠ 0 := by simpa using hB 2 (by decide)
        have hb3 : (b : ℂ)+2+1 ≠ 0 := by
          rw [show (b : ℂ)+2+1 = b+3 by ring]
          simpa using hB 3 (by decide)
        field_simp
        ring
      · rw [if_neg hD]
        exact spinTwirl_tower_nonadjacent n l v t (by intro e; apply he; apply Fin.ext; omega)
          (by omega) (by omega)
  have hsum : (∑ v, F v) = (3 * (n : ℕ) / 4 - l : ℂ) • X := by
    simp only [F, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, P, sum_spinLevelProjector,
      one_mul, R, spinTwirl_raising_pow, Matrix.mul_smul, X]
  rw [Finset.sum_congr rfl (fun v _ ↦ ident v)] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [sum_predecessor, sum_successor] at hsum
  · have hN : ((n : ℕ) : ℂ) = 2*K+J := by
      dsimp [K,J,k,j]
      exact_mod_cast ht.symm
    have hcoeff : (3 * (n : ℕ) / 4 - l : ℂ) - upper - lower =
        (towerTwirlCoefficient n l t t : ℂ) := by
      have hj' : twiceSectorSpin n t ≠ 0 := hj
      simp only [towerTwirlCoefficient, ite_true, spinProposalCoefficient, if_neg hj']
      dsimp only [upper, lower, L]
      push_cast
      rw [hN]
      change _ = ((2*K+J+2)/4)*(1-2*l*(l+1)/(J*(J+2)))
      field_simp
      ring
    change F t = _ • X
    rw [← hcoeff, sub_smul, sub_smul, ← hsum]
    abel
  · intro hk
    have hj1 : j = 1 := by dsimp [j]; omega
    have hl1 : l = 1 := by dsimp [j] at hj1; omega
    simp [lower, J, L, hj1, hl1]
  · intro ht0
    simp [upper,K,k,ht0]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
theorem spinTwirl_highestHSVector (n : ℕ+) (l : ℕ) (u t : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    spinLevelProjector n t * spinTwirl n (highestHSVector n l u) =
      (towerTwirlCoefficient n l u t : ℂ) • highestHSVector n l t := by
  by_cases ht : l ≤ twiceSectorSpin n t
  · by_cases he : u = t
    · subst t
      simp only [highestHSVector, map_smul, Matrix.mul_smul, spinTwirl_tower_diagonal n u l hu,
        smul_smul]
      rw [mul_comm]
    by_cases h : twiceSectorSpin n u + 2 = twiceSectorSpin n t
    · exact (adjacent_normalized n u t l h.symm hu).1
    by_cases h' : twiceSectorSpin n t + 2 = twiceSectorSpin n u
    · exact (adjacent_normalized n t u l h'.symm ht).2
    have hne : twiceSectorSpin n t ≠ twiceSectorSpin n u := by
      have h₁ := twiceSectorSpin_add n u
      have h₂ := twiceSectorSpin_add n t
      intro eq
      apply he
      apply Fin.ext
      omega
    simp only [highestHSVector, map_smul, Matrix.mul_smul,
      spinTwirl_tower_nonadjacent n l u t hne h' h, smul_zero, towerTwirlCoefficient,
      if_neg he, if_neg (not_or_intro h h'), Complex.ofReal_zero, zero_smul]
  · have hlow : twiceSectorSpin n t < l := by omega
    simp only [highestHSVector, map_smul, Matrix.mul_smul, spinTwirl_tower_absent n l u t hlow,
      projected_raising_eq_zero n t hlow, smul_zero]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def towerLoss (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  ∑ v, spinAcceptance β (spinLevelEnergy n v - spinLevelEnergy n u) * spinProposalCoefficient n v u
noncomputable def towerGainWeight (n : ℕ+) (β : ℝ) (t u : SpinLevel n) : ℝ :=
  spinAcceptance β (spinLevelEnergy n u - spinLevelEnergy n t) *
    (Real.sqrt (spinLevelDensity n β t) / Real.sqrt (spinLevelDensity n β u))
noncomputable def towerDaviesMatrix (n : ℕ+) (β : ℝ) (l : ℕ) :
    Matrix (SpinLevel n) (SpinLevel n) ℝ :=
  Matrix.of fun t u ↦ (if t = u then towerLoss n β u else 0) -
    towerGainWeight n β t u * towerTwirlCoefficient n l u t
private theorem towerGainWeight_nonneg (n : ℕ+) (β : ℝ) (t u : SpinLevel n) :
    0 ≤ towerGainWeight n β t u := by
  unfold towerGainWeight spinAcceptance
  exact mul_nonneg (le_min zero_le_one (Real.exp_nonneg _)) (by positivity)
theorem towerDaviesMatrix_entry_mono (n : ℕ+) (β : ℝ) {a b : ℕ} (hab : a ≤ b)
    (t u : SpinLevel n) (ht : b ≤ twiceSectorSpin n t) (hu : b ≤ twiceSectorSpin n u) :
    towerDaviesMatrix n β a t u ≤ towerDaviesMatrix n β b t u := by
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (towerTwirlCoefficient_antitone n u t hab hu ht)
    (towerGainWeight_nonneg n β t u)
theorem towerDaviesMatrix_offdiag (n : ℕ+) (β : ℝ) (l : ℕ) {t u : SpinLevel n} (h : t ≠ u) :
    towerDaviesMatrix n β l t u ≤ 0 := by
  simp only [towerDaviesMatrix, Matrix.of_apply, if_neg h, zero_sub, neg_nonpos]
  exact mul_nonneg (towerGainWeight_nonneg n β t u) (towerTwirlCoefficient_nonneg_of_ne n l h.symm)
theorem workingDavies_single_block (n : ℕ+) (β : ℝ) (u : SpinLevel n) (X : BitObs[(n : ℕ)])
    (hl : spinLevelProjector n u * X = X) (hr : X * spinLevelProjector n u = X) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    workingDavies n β X = (∑ t, spinAcceptance β (E u - E t) • (P t * spinTwirl n X * P t)) -
      towerLoss n β u • X := by
  intro P E
  let J := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2
  have hstar (v) : (P v)ᴴ = P v := (spinProjector_isStarProjection n _).isSelfAdjoint
  have htw (Y : BitObs[(n : ℕ)]) : ∑ q, (J q)ᴴ * Y * J q = spinTwirl n Y := by
    rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hc (v) : P u * (∑ q, (J q)ᴴ * P v * J q) * P u = spinProposalCoefficient n v u • P u := by
    rw [htw, spinLevel_twirl, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl]
  rw [workingDavies_spin_resolution]
  change sectorDavies E P J β X = _
  rw [sectorDavies_block E (spinLevelEnergy_injective n) P (sum_spinLevelProjector n) hstar
    (spinLevelProjector_mul n) J β u X hl hr (fun v ↦ spinProposalCoefficient n v u) hc]
  simp only [htw, spinAcceptance, towerLoss, E]
theorem workingDavies_highestKMSVector_of_twirl (n : ℕ+) (β : ℝ) (l : ℕ) (u : SpinLevel n)
    (h : ∀ t, spinLevelProjector n t * spinTwirl n (highestHSVector n l u) =
      (towerTwirlCoefficient n l u t : ℂ) • highestHSVector n l t) :
    -(workingDavies n β (highestKMSVector n β l u)) =
      ∑ t, (towerDaviesMatrix n β l t u : ℂ) • highestKMSVector n β l t := by
  let A := highestHSVector n l
  let B := highestKMSVector n β l
  let d := fun v ↦ Real.sqrt (spinLevelDensity n β v)
  let P := spinLevelProjector n
  let E := spinLevelEnergy n
  have hpos (v) : 0 < d v := Real.sqrt_pos.mpr (spinLevelDensity_pos n β v)
  have hP (v) : A v * P v = A v := by simpa using (highestHSVector_block n l v v).2
  have he (v) : B v = (((d v)⁻¹ : ℝ) : ℂ) • A v := rfl
  have hB : P u * B u = B u ∧ B u * P u = B u := by
    rw [he]
    simp only [Matrix.mul_smul, Matrix.smul_mul, show P u * A u = A u by
      simpa using (highestHSVector_block n l u u).1, hP]
    exact ⟨trivial, trivial⟩
  have ht (v) : P v * spinTwirl n (B u) * P v =
      (((d v / d u : ℝ) : ℂ) * towerTwirlCoefficient n l u v) • B v := by
    rw [he, he, map_smul, Matrix.mul_smul, h, Matrix.smul_mul, Matrix.smul_mul, hP]
    simp only [smul_smul, Complex.ofReal_div, Complex.ofReal_inv]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr (hpos v).ne',
      Complex.ofReal_ne_zero.mpr (hpos u).ne']
  change -(workingDavies n β (B u)) = _
  rw [workingDavies_single_block n β u (B u) hB.1 hB.2]
  change -((∑ v, spinAcceptance β (E u - E v) • (P v * spinTwirl n (B u) * P v)) -
    towerLoss n β u • B u) = _
  rw [neg_sub]
  simp only [towerDaviesMatrix, Matrix.of_apply, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib, Complex.ofReal_mul, ← Complex.coe_smul, ht, smul_smul]
  congr 1
  · simp [apply_ite Complex.ofReal, ite_smul, B]
  · apply Finset.sum_congr rfl
    intro v _
    simp only [towerGainWeight, Complex.ofReal_mul, E, d, B, mul_assoc]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def highestSynthesis (n : ℕ+) (β : ℝ) (l : ℕ) :
    (SpinLevel n → ℂ) →ₗ[ℂ] BitObs[(n : ℕ)] :=
  Fintype.linearCombination ℂ (highestKMSVector n β l)
theorem highestKMSVector_invalid (n : ℕ+) (β : ℝ) {l : ℕ} {u : SpinLevel n}
    (h : twiceSectorSpin n u < l) : highestKMSVector n β l u = 0 := by
  simp [highestKMSVector, highestHSVector_invalid n h]
theorem highestSynthesis_mem (n : ℕ+) (β : ℝ) (l : ℕ) (z : SpinLevel n → ℂ) :
    highestSynthesis n β l z ∈ physicalTensorSector n l l := by
  rw [physicalTensorSector_highest, highestSynthesis, Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro u _
  by_cases hu : l ≤ twiceSectorSpin n u
  · apply Submodule.smul_mem
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(⟨u, hu⟩ : TensorSupport n l), rfl⟩
  · simp [highestKMSVector_invalid n β (lt_of_not_ge hu)]
theorem exists_highestSynthesis (n : ℕ+) (β : ℝ) (l : ℕ) (X : BitObs[(n : ℕ)])
    (hx : X ∈ physicalTensorSector n l l) :
    ∃ z : SpinLevel n → ℂ, (∀ u, twiceSectorSpin n u < l → z u = 0) ∧
      highestSynthesis n β l z = X := by
  let F := highestSynthesis n β l
  have hs : physicalTensorSector n l l ≤ LinearMap.range F := by
    rw [physicalTensorSector_highest, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    let a := Real.sqrt (spinLevelDensity n β u.val)
    let b := Real.sqrt (highestTowerNormSq n u.val l)
    have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (spinLevelDensity_pos n β u.val)).ne'
    have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (highestTowerNormSq_pos n u.val u.property)).ne'
    refine ⟨Pi.single u.val ((a : ℂ) * b), ?_⟩
    rw [show F _ = _ from Fintype.linearCombination_apply_single ℂ _ _ _]
    change ((a : ℂ) * b) • (((a⁻¹ : ℝ) : ℂ) • (((b⁻¹ : ℝ) : ℂ) • _)) = _
    simp [smul_smul, Complex.ofReal_inv, ha, hb, mul_comm, mul_left_comm]
  obtain ⟨z, hz⟩ := hs hx
  let w (u : SpinLevel n) := if l ≤ twiceSectorSpin n u then z u else 0
  refine ⟨w, fun u hu ↦ by simp [w, hu.not_ge], ?_⟩
  rw [← hz]
  simp only [F, highestSynthesis, Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : l ≤ twiceSectorSpin n u
  · simp [w, hu]
  · simp [w, hu, highestKMSVector_invalid n β (lt_of_not_ge hu)]
private theorem kms_biscalar {d : Type*} [Fintype d] [DecidableEq d] (H X Y : Matrix d d ℂ)
    (β : ℝ) (c d' : ℂ) :
    gibbsKMS H β (c • X) (d' • Y) = conj c * d' * gibbsKMS H β X Y := by
  simp only [gibbsKMS, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def]
  ring
theorem highestKMSVector_gram (n : ℕ+) (β : ℝ) (l : ℕ) (u v : SpinLevel n) :
    gibbsKMS (workingHamiltonian n) β (highestKMSVector n β l u) (highestKMSVector n β l v) =
      if u = v ∧ l ≤ twiceSectorSpin n u then 1 else 0 := by
  by_cases hu : l ≤ twiceSectorSpin n u
  · rw [highestKMSVector, highestKMSVector, kms_biscalar, highestHSVector_kms n β l u v hu]
    by_cases he : u = v
    · subst v
      simp only [hu, and_self, ite_true, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_one]
      congr 1
      rw [← mul_inv, ← pow_two, Real.sq_sqrt (spinLevelDensity_pos n β u).le,
        inv_mul_cancel₀ (spinLevelDensity_pos n β u).ne']
    · simp [he]
  · simp [hu, highestKMSVector_invalid n β (lt_of_not_ge hu), gibbsKMS]
theorem highestSynthesis_kms (n : ℕ+) (β : ℝ) (l : ℕ) (z w : SpinLevel n → ℂ)
    (hz : ∀ u, twiceSectorSpin n u < l → z u = 0) :
    gibbsKMS (workingHamiltonian n) β (highestSynthesis n β l z) (highestSynthesis n β l w) =
      ∑ u, conj (z u) * w u := by
  let C := kmsCore (hamiltonians_isHermitian n).2 β
  let : NormedAddCommGroup (BitObs[(n : ℕ)]) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (BitObs[(n : ℕ)]) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  let B := highestKMSVector n β l
  change inner ℂ (∑ u, z u • B u) (∑ v, w v • B v) = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro u _
  have h u v : inner ℂ (B u) (B v) = _ := highestKMSVector_gram n β l u v
  have hs : (∑ x, conj (z x) * inner ℂ (B x) (B u)) =
      if l ≤ twiceSectorSpin n u then conj (z u) else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [h u u]
      simp [mul_ite]
    · intro x _ hx
      simp [h, hx]
    · simp
  rw [hs]
  by_cases hu : l ≤ twiceSectorSpin n u
  · simp [hu, mul_comm]
  · simp [hu, hz u (lt_of_not_ge hu)]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open ComplexConjugate
variable {ι : Type*} [Fintype ι]
noncomputable def towerQuadraticForm (w : ι → ℝ) (M : ι → ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, w i * M i j * (conj (z i) * z j).re
theorem towerQuadraticForm_abs_le (S : Set ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : ι → ι → ℝ) (hd : ∀ i ∈ S, A i i ≤ B i i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i j ≤ B i j ∧ B i j ≤ 0)
    (z : ι → ℂ) (hz : ∀ i ∉ S, z i = 0) :
    towerQuadraticForm w A (fun i ↦ (‖z i‖ : ℂ)) ≤ towerQuadraticForm w B z := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      by_cases he : i = j
      · subst j
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← pow_two]
        exact mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
      · obtain ⟨hab, hb⟩ := ho i hi j hj he
        have ha : (conj (z i) * z j).re ≤ ‖z i‖ * ‖z j‖ := by
          simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj (z i) * z j)
        exact (mul_le_mul_of_nonneg_right hab (by positivity)).trans
          (mul_le_mul_of_nonpos_left ha hb)
    · simp [hz j hj]
  · simp [hz i hi]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
def HasHighestTwirlEntries (n : ℕ+) (l : ℕ) : Prop :=
  ∀ u : SpinLevel n, l ≤ twiceSectorSpin n u → ∀ t : SpinLevel n,
    spinLevelProjector n t * spinTwirl n (highestHSVector n l u) =
      (towerTwirlCoefficient n l u t : ℂ) • highestHSVector n l t
private theorem synthesis_action (n : ℕ+) (β : ℝ) (l : ℕ) (ht : HasHighestTwirlEntries n l)
    (z : SpinLevel n → ℂ) (hz : ∀ u, twiceSectorSpin n u < l → z u = 0) :
    (-(workingDavies n β)) (highestSynthesis n β l z) =
      highestSynthesis n β l (fun t ↦ ∑ u, (towerDaviesMatrix n β l t u : ℂ) * z u) := by
  let T := -(workingDavies n β)
  let B := highestKMSVector n β l
  let M := towerDaviesMatrix n β l
  have he u : z u • T (B u) = ∑ t, ((M t u : ℂ) * z u) • B t := by
    by_cases hu : l ≤ twiceSectorSpin n u
    · change z u • -(workingDavies n β (B u)) = _
      rw [workingDavies_highestKMSVector_of_twirl n β l u (ht u hu)]
      simp only [Finset.smul_sum, smul_smul, mul_comm, B, M]
    · simp [hz u (lt_of_not_ge hu)]
  change T (∑ u, z u • B u) = ∑ t, (∑ u, (M t u : ℂ) * z u) • B t
  simp only [map_sum, map_smul, he, Finset.sum_smul]
  rw [Finset.sum_comm]
theorem highestSynthesis_norm (n : ℕ+) (β : ℝ) (l : ℕ) (z : SpinLevel n → ℂ)
    (hz : ∀ u, twiceSectorSpin n u < l → z u = 0) :
    let X := highestSynthesis n β l z
    (gibbsKMS (workingHamiltonian n) β X X).re = ∑ u, ‖z u‖ ^ 2 := by
  dsimp only
  rw [highestSynthesis_kms n β l z z hz, Complex.re_sum]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
theorem highestSynthesis_energy_of_entries (n : ℕ+) (β : ℝ) (l : ℕ)
    (ht : HasHighestTwirlEntries n l) (z : SpinLevel n → ℂ)
    (hz : ∀ u, twiceSectorSpin n u < l → z u = 0) :
    let X := highestSynthesis n β l z
    (gibbsKMS (workingHamiltonian n) β X (-(workingDavies n β X))).re =
      towerQuadraticForm (fun _ ↦ 1) (towerDaviesMatrix n β l) z := by
  dsimp only
  rw [← LinearMap.neg_apply, synthesis_action n β l ht z hz, highestSynthesis_kms n β l _ _ hz,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, Complex.re_ofReal_mul, one_mul]
theorem exists_lower_tower_trial_of_entries (n : ℕ+) (β : ℝ) {a b : ℕ} (hab : a ≤ b)
    (ha : HasHighestTwirlEntries n a) (hb : HasHighestTwirlEntries n b) (X : BitObs[(n : ℕ)])
    (hx : X ∈ physicalTensorSector n b b) :
    let H := workingHamiltonian n
    ∃ Y ∈ physicalTensorSector n a a, (gibbsKMS H β Y Y).re = (gibbsKMS H β X X).re ∧
      (gibbsKMS H β Y (-(workingDavies n β Y))).re ≤
        (gibbsKMS H β X (-(workingDavies n β X))).re := by
  intro H
  obtain ⟨z, hz, rfl⟩ := exists_highestSynthesis n β b X hx
  let w := fun u ↦ (‖z u‖ : ℂ)
  have hw u (hu : twiceSectorSpin n u < a) : w u = 0 := by simp [w, hz u (hu.trans_le hab)]
  refine ⟨highestSynthesis n β a w, highestSynthesis_mem n β a w, ?_, ?_⟩
  · rw [highestSynthesis_norm n β a w hw, highestSynthesis_norm n β b z hz]
    simp [w]
  · rw [highestSynthesis_energy_of_entries n β a ha w hw,
      highestSynthesis_energy_of_entries n β b hb z hz]
    apply towerQuadraticForm_abs_le {u | b ≤ twiceSectorSpin n u} _ (fun _ ↦ zero_le_one)
    · exact fun u hu ↦ towerDaviesMatrix_entry_mono n β hab u u hu hu
    · exact fun u hu v hv hne ↦ ⟨towerDaviesMatrix_entry_mono n β hab u v hu hv,
        towerDaviesMatrix_offdiag n β b hne⟩
    · exact fun u hu ↦ hz u (lt_of_not_ge hu)
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort.TensorCoordinates
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort DaviesMissionPort
private theorem trial_positive_size (N : ℕ+) (β : ℝ) (a b : ℕ) (hab : a ≤ b)
    (X : Op N) (hX : X ∈ Asec2 N b b) :
    ∃ Y ∈ Asec2 N a a, kmsNormSq β Y = kmsNormSq β X ∧
      dirichlet β (Lloc β N) Y ≤ dirichlet β (Lloc β N) X := by
  have hx : X ∈ physicalTensorSector N b b := (sector_eq N b b) ▸ hX
  obtain ⟨Y,hy,he,hd⟩ := exists_lower_tower_trial_of_entries N β hab
    (fun u hu t ↦ spinTwirl_highestHSVector N a u t hu)
    (fun u hu t ↦ spinTwirl_highestHSVector N b u t hu) X hx
  refine ⟨Y,(sector_eq N a a).symm ▸ hy,?_,?_⟩
  · simpa only [kmsNormSq,kmsInner_eq_gibbsKMS,Hn_eq_workingHamiltonian N] using he
  · simpa only [dirichlet,kmsInner_eq_gibbsKMS,Hn_eq_workingHamiltonian N,
      Lloc_eq_workingDavies β N] using hd
theorem tower_trial (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (a b : ℕ) (hab : a ≤ b)
    (X : Op n) (hX : X ∈ Asec2 n b b) :
    ∃ Y ∈ Asec2 n a a, kmsNormSq β Y = kmsNormSq β X ∧
      dirichlet β (Lloc β n) Y ≤ dirichlet β (Lloc β n) X :=
  trial_positive_size ⟨n,hn⟩ β a b hab X hX
end DaviesPort.TensorCoordinates
end
open DaviesMFHeis MFHeisGibbs
theorem solution (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (a b : ℕ) (hab : a ≤ b) (X : Op n) (hX : X ∈ Asec2 n b b) :
    ∃ Y ∈ Asec2 n a a, kmsNormSq β Y = kmsNormSq β X ∧ dirichlet β (Lloc β n) Y ≤ dirichlet β (Lloc β n) X :=
  DaviesPort.TensorCoordinates.tower_trial n hn β a b hab X hX
