-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.remark_8
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T00:01:15.300635+00:00
-- url     : https://prove2.me/submissions/8b199d27-4412-47a7-a5e2-0badf5a5d8bf

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
import Definitions.hex_40.hex_e3.Def_ConstOverheadCompile_Main_Supplement_HalvingQuery
import Definitions.hex_95.hex_1c.Def_CliffordTApprox_Ancilla_Setting
import Theorems.hex_8a.hex_ae.Thm_CliffordTApprox_Ancilla_main_result
import Theorems.hex_7b.hex_9b.Thm_ConstOverheadCompile_Main_Supplement_claim_6
import Theorems.hex_e8.hex_76.Thm_ConstOverheadCompile_Main_Supplement_phase_halving_four_T
import Theorems.hex_65.hex_14.Thm_ConstOverheadCompile_Main_state_injection
import Theorems.hex_86.hex_99.Thm_ConstOverheadCompile_Main_proposition_16

open scoped Kronecker Matrix MatrixOrder ComplexOrder

section Remark8SharedDefs

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

def r8_ket0Anc (a : ℕ) : Qubits a → ℂ :=
  fun z => if z = (fun _ => false) then 1 else 0

def r8_tensorAncVec {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
      χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j)))

def r8_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (n + a))
      (Fin m_ref × Qubits (n + a)) ℂ) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ j : Qubits a, σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)

def r8_liftCircuit {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans w⟩

def r8_liftAncCircuit {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) : Circuit S (n + a) :=
  r8_liftCircuit ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ c

def r8_prependCircuit {S : Set Gate} {N : ℕ}
    (c : Circuit S N)
    (B : AdaptiveCircuit S N) :
    AdaptiveCircuit S N :=
  c.foldr AdaptiveCircuit.gate B

def r8_setWire {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    Qubits N :=
  Function.update x q b

def r8_traceAndSetWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (∑ b : Bool, σ (p₁.1, r8_setWire q b p₁.2) (p₂.1, r8_setWire q b p₂.2)) *
      v (p₁.2 q) * star (v (p₂.2 q))

def r8_HasPureWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) : Prop :=
  r8_traceAndSetWire q v σ = σ

def r8_unitConj {N m_ref : ℕ} (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) * σ *
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ

noncomputable def r8_rotOnWire {N : ℕ} (θ : ℝ) (q : Fin N) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  embedOp (Gate.ofMatrix1 (rot θ)).mat
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)

theorem r8_prependCircuit_maxGates {S : Set Gate} {N : ℕ}
    (c : Circuit S N) (B : AdaptiveCircuit S N) :
    (r8_prependCircuit c B).maxGates = c.size + B.maxGates := by
  induction c with
  | nil => simp [r8_prependCircuit, Circuit.size]
  | cons g cs ih =>
      simp only [r8_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxGates]
      rw [← r8_prependCircuit, ih]
      simp only [Circuit.size, List.length_cons]
      omega

theorem r8_prependCircuit_maxCountIn_le {S : Set Gate} {N : ℕ} (P : Set Gate)
    (c : Circuit S N) (B : AdaptiveCircuit S N) :
    (r8_prependCircuit c B).maxCountIn P ≤ c.size + B.maxCountIn P := by
  induction c with
  | nil => simp [r8_prependCircuit, Circuit.size]
  | cons g cs ih =>
      simp only [r8_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxCountIn]
      rw [← r8_prependCircuit]
      simp only [Circuit.size, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem r8_prependCircuit_maxCountIn_of_disj {S : Set Gate} {N : ℕ} (P : Set Gate)
    (c : Circuit S N) (hc : ∀ g ∈ c, g.gate ∉ P) (B : AdaptiveCircuit S N) :
    (r8_prependCircuit c B).maxCountIn P = B.maxCountIn P := by
  induction c with
  | nil => simp [r8_prependCircuit]
  | cons g cs ih =>
      simp only [r8_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxCountIn]
      rw [← r8_prependCircuit, if_neg (hc g List.mem_cons_self), zero_add]
      exact ih (fun g' hg' => hc g' (List.mem_cons_of_mem g hg'))

theorem r8_liftCircuit_size {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) :
    (r8_liftCircuit w c).size = c.size := by
  simp [r8_liftCircuit, Circuit.size]

theorem r8_liftAncCircuit_size {S : Set Gate} (n : ℕ) {a : ℕ} (c : Circuit S a) :
    (r8_liftAncCircuit n c).size = c.size :=
  r8_liftCircuit_size _ c


noncomputable def r8_productAncVec {L M : ℕ} (α : Fin L → ℝ)
    (z : Qubits (L + M)) : ℂ :=
  (∏ i : Fin L, resourceVec (α i) (z (Fin.castAdd M i))) *
    (∏ j : Fin M, basisVec false (z (Fin.natAdd L j)))

def r8_toCliffordTS {k : ℕ} (c : Circuit CliffordT k) : Circuit CliffordTS k :=
  c.map fun g => ⟨g.gate, Or.inl g.mem, g.wires⟩

theorem r8_toCliffordTS_size {k : ℕ} (c : Circuit CliffordT k) :
    (r8_toCliffordTS c).size = c.size :=
  List.length_map _

end Remark8SharedDefs

section Remark8Step1Helpers

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### Part 1: Hermitian Trace-Norm, Trace-Distance, and CPTP Helpers -/

private lemma r8s1_unitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma r8s1_unitary_conjTranspose_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma r8s1_unitary_conjTranspose_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact r8s1_unitary_conjTranspose_mul hU

private lemma r8s1_trace_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, r8s1_unitary_conjTranspose_mul hU, one_mul]

private lemma r8s1_hermitian_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma r8s1_conj_diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [r8s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := r8s1_unitary_mul_conjTranspose hU

private lemma r8s1_conj_diag_mul_conj_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [r8s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma r8s1_traceNorm_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [r8s1_trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma r8s1_traceNorm_eq_trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    r8s1_conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [r8s1_hermitian_spectral hX]
    rw [r8s1_conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, r8s1_trace_conj_unitary hU, Matrix.trace_diagonal,
    r8s1_traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma r8s1_unitary_entry_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [r8s1_unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma r8s1_norm_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ WildeQIT.traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (r8s1_unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) =
      ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [r8s1_hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, r8s1_traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (r8s1_unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma r8s1_re_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ WildeQIT.traceNorm X :=
  (Complex.re_le_norm _).trans (r8s1_norm_trace_unitary_mul_le hX hW)

private lemma r8s1_traceNorm_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  simp [WildeQIT.traceNorm]

private lemma r8s1_traceNorm_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    WildeQIT.traceNorm A = A.trace.re := by
  have h1 : CFC.sqrt (Aᴴ * A) = CFC.abs A := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma r8s1_posSemidef_list_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {l : List (Matrix ι ι ℂ)} (hl : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (hl M (by simp)).add (ih fun N hN => hl N (by simp [hN]))

private lemma r8s1_list_map_kraus_sub {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A B : Matrix ι ι ℂ) :
    (ks.map fun K => K * (A - B) * Kᴴ).sum =
      (ks.map fun K => K * A * Kᴴ).sum - (ks.map fun K => K * B * Kᴴ).sum := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma r8s1_trace_list_map_kraus {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A : Matrix ι ι ℂ) :
    (ks.map fun K => K * A * Kᴴ).sum.trace =
      ((ks.map fun K => Kᴴ * K).sum * A).trace := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
      congr 1
      rw [Matrix.trace_mul_cycle]

private lemma r8s1_trace_mul_conjTranspose_self_re {κ ι : Type} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℂ) :
    (Matrix.trace (M * Mᴴ)).re = ∑ p : κ × ι, ‖M p.1 p.2‖ ^ 2 := by
  have htr : (Matrix.trace (M * Mᴴ)).re = ∑ i : κ, ∑ j : ι, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : M i j * star (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  rw [htr, Fintype.sum_prod_type]

private lemma r8s1_frobenius_cauchy_schwarz {κ ι : Type} [Fintype κ] [Fintype ι]
    (P Q : Matrix κ ι ℂ) :
    ‖Matrix.trace (P * Qᴴ)‖ ≤
      Real.sqrt (Matrix.trace (P * Pᴴ)).re * Real.sqrt (Matrix.trace (Q * Qᴴ)).re := by
  rw [r8s1_trace_mul_conjTranspose_self_re P, r8s1_trace_mul_conjTranspose_self_re Q]
  calc ‖Matrix.trace (P * Qᴴ)‖
      = ‖∑ i : κ, ∑ j : ι, P i j * star (Q i j)‖ := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = ‖∑ p : κ × ι, P p.1 p.2 * star (Q p.1 p.2)‖ := by
          rw [Fintype.sum_prod_type]
    _ ≤ ∑ p : κ × ι, ‖P p.1 p.2 * star (Q p.1 p.2)‖ := norm_sum_le _ _
    _ = ∑ p : κ × ι, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : κ × ι, ‖P p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : κ × ι, ‖Q p.1 p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private lemma r8s1_trace_unitary_mul_frobenius {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Matrix κ κ ℂ} (hS : S ∈ Matrix.unitaryGroup κ ℂ) (M : Matrix κ ι ℂ) :
    (Matrix.trace ((S * M) * (S * M)ᴴ)).re = (Matrix.trace (M * Mᴴ)).re := by
  have h1 : Matrix.trace ((S * M) * (S * M)ᴴ) = Matrix.trace ((S * M)ᴴ * (S * M)) :=
    Matrix.trace_mul_comm _ _
  have h2 : (S * M)ᴴ * (S * M) = Mᴴ * M := by
    calc (S * M)ᴴ * (S * M)
        = Mᴴ * (Sᴴ * S) * M := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [r8s1_unitary_conjTranspose_mul hS, Matrix.mul_one]
  have h3 : Matrix.trace (Mᴴ * M) = Matrix.trace (M * Mᴴ) := Matrix.trace_mul_comm _ _
  rw [h1, h2, h3]

private lemma r8s1_normalize_psd_density {ι : Type} [Fintype ι]
    {M ρ₀ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ₀ : WildeQIT.IsDensityOperator ρ₀) :
    0 ≤ M.trace.re ∧
      ∃ σ : Matrix ι ι ℂ, WildeQIT.IsDensityOperator σ ∧ M = (M.trace.re : ℂ) • σ := by
  have htr_nonneg : 0 ≤ M.trace := hM.trace_nonneg
  have hre_nonneg : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp htr_nonneg).1
  have him_zero : M.trace.im = 0 := (Complex.nonneg_iff.mp htr_nonneg).2.symm
  have htr_coe : (M.trace.re : ℂ) = M.trace := Complex.ext rfl him_zero.symm
  refine ⟨hre_nonneg, ?_⟩
  by_cases hp : M.trace.re = 0
  · refine ⟨ρ₀, hρ₀, ?_⟩
    have htr0 : M.trace = 0 := by rw [← htr_coe, hp]; simp
    have hM0 : M = 0 := hM.trace_eq_zero_iff.mp htr0
    rw [hp]
    simp [hM0]
  · refine ⟨((M.trace.re⁻¹ : ℝ) : ℂ) • M, ?_, ?_⟩
    · refine ⟨hM.smul (Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hre_nonneg, by simp⟩), ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, ← htr_coe]
      norm_cast
      exact inv_mul_cancel₀ hp
    · rw [smul_smul]
      have hmul : (M.trace.re : ℂ) * ((M.trace.re⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hp
      rw [hmul, one_smul]

theorem r8s1_traceDist_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceDist A A = 0 := by
  simp [WildeQIT.traceDist, WildeQIT.traceNorm]

theorem r8s1_traceNorm_add_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := r8s1_traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (r8s1_re_trace_unitary_mul_le hX hS) (r8s1_re_trace_unitary_mul_le hY hS)

theorem r8s1_traceDist_triangle {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    WildeQIT.traceDist A C ≤ WildeQIT.traceDist A B + WildeQIT.traceDist B C := by
  unfold WildeQIT.traceDist
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  exact r8s1_traceNorm_add_le (hA.sub hB) (hB.sub hC)

theorem r8s1_traceNorm_smul_of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((c : ℂ) • X) = c * WildeQIT.traceNorm X := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  apply le_antisymm
  · obtain ⟨S, hS, hnorm⟩ := r8s1_traceNorm_eq_trace_unitary hcX
    rw [hnorm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (r8s1_re_trace_unitary_mul_le hX hS) hc
  · obtain ⟨S, hS, hnorm⟩ := r8s1_traceNorm_eq_trace_unitary hX
    rw [hnorm]
    calc c * (Matrix.trace (S * X)).re
        = (Matrix.trace (S * ((c : ℂ) • X))).re := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ WildeQIT.traceNorm ((c : ℂ) • X) := r8s1_re_trace_unitary_mul_le hcX hS

theorem r8s1_traceNorm_list_sum_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ M ∈ l, M.IsHermitian) :
    WildeQIT.traceNorm l.sum ≤ (l.map WildeQIT.traceNorm).sum := by
  induction l with
  | nil => simp [WildeQIT.traceNorm]
  | cons M ms ih =>
      simp only [List.sum_cons, List.map_cons]
      have hM : M.IsHermitian := hl M List.mem_cons_self
      have hms : ms.sum.IsHermitian := by
        clear ih
        induction ms with
        | nil => exact Matrix.isHermitian_zero
        | cons x xs ihxs =>
            simp only [List.sum_cons]
            exact (hl x (by simp)).add (ihxs fun y hy => by
              rcases List.mem_cons.1 hy with rfl | hy
              · exact hl _ List.mem_cons_self
              · exact hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      have ih' := ih fun x hx => hl x (List.mem_cons_of_mem M hx)
      exact (r8s1_traceNorm_add_le hM hms).trans (add_le_add_right ih' _)

theorem r8s1_traceNorm_sub_posSemidef_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    WildeQIT.traceNorm (A - B) ≤ A.trace.re + B.trace.re := by
  rw [sub_eq_add_neg]
  calc WildeQIT.traceNorm (A + -B)
      ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm (-B) :=
          r8s1_traceNorm_add_le hA.isHermitian hB.isHermitian.neg
    _ = WildeQIT.traceNorm A + WildeQIT.traceNorm B := by rw [r8s1_traceNorm_neg]
    _ = A.trace.re + B.trace.re := by
          rw [r8s1_traceNorm_of_posSemidef hA, r8s1_traceNorm_of_posSemidef hB]

theorem r8s1_isDensityOperator_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ U : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    WildeQIT.IsDensityOperator (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [r8s1_trace_conj_unitary hU, hρ.2]

private theorem r8s1_cptp_traceNorm_le_rect {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X := by
  have hXsa : IsSelfAdjoint X := Matrix.isHermitian_iff_isSelfAdjoint.mp hX
  let Xp : Matrix ι ι ℂ := X⁺
  let Xm : Matrix ι ι ℂ := X⁻
  have hXp : Xp.PosSemidef := Matrix.LE.le.posSemidef (CFC.posPart_nonneg X)
  have hXm : Xm.PosSemidef := Matrix.LE.le.posSemidef (CFC.negPart_nonneg X)
  have hsub : Xp - Xm = X := CFC.posPart_sub_negPart X hXsa
  have hadd : Xp + Xm = CFC.abs X := CFC.posPart_add_negPart X hXsa
  let Yp : Matrix κ κ ℂ := (ks.map fun K => K * Xp * Kᴴ).sum
  let Ym : Matrix κ κ ℂ := (ks.map fun K => K * Xm * Kᴴ).sum
  have hYp : Yp.PosSemidef := r8s1_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXp.mul_mul_conjTranspose_same K
  have hYm : Ym.PosSemidef := r8s1_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXm.mul_mul_conjTranspose_same K
  have hsum : (ks.map fun K => K * X * Kᴴ).sum = Yp + (-Ym) := by
    rw [← hsub, r8s1_list_map_kraus_sub, sub_eq_add_neg]
  have htr_p : Yp.trace = Xp.trace := by
    dsimp [Yp]
    rw [r8s1_trace_list_map_kraus, hks, one_mul]
  have htr_m : Ym.trace = Xm.trace := by
    dsimp [Ym]
    rw [r8s1_trace_list_map_kraus, hks, one_mul]
  have hX_norm : WildeQIT.traceNorm X = Xp.trace.re + Xm.trace.re := by
    have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
      rw [← Matrix.star_eq_conjTranspose]
      rfl
    unfold WildeQIT.traceNorm
    rw [h1, ← hadd, Matrix.trace_add, Complex.add_re]
  rw [hsum]
  calc WildeQIT.traceNorm (Yp + -Ym)
      ≤ WildeQIT.traceNorm Yp + WildeQIT.traceNorm (-Ym) :=
          r8s1_traceNorm_add_le hYp.isHermitian hYm.isHermitian.neg
    _ = WildeQIT.traceNorm Yp + WildeQIT.traceNorm Ym := by
          rw [r8s1_traceNorm_neg]
    _ = Yp.trace.re + Ym.trace.re := by
          rw [r8s1_traceNorm_of_posSemidef hYp, r8s1_traceNorm_of_posSemidef hYm]
    _ = Xp.trace.re + Xm.trace.re := by rw [htr_p, htr_m]
    _ = WildeQIT.traceNorm X := hX_norm.symm

theorem r8s1_cptp_traceNorm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix ι ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X :=
  r8s1_cptp_traceNorm_le_rect ks hks hX

theorem r8s1_proj_decomp_density {m n : ℕ} (q : Fin n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    ∃ (pf pt : ℝ)
      (ρf ρt : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ),
      0 ≤ pf ∧ 0 ≤ pt ∧ pf + pt = 1 ∧
      WildeQIT.IsDensityOperator ρf ∧ WildeQIT.IsDensityOperator ρt ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false)ᴴ =
        (pf : ℂ) • ρf ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true)ᴴ =
        (pt : ℂ) • ρt := by
  let Pf := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false
  let Pt := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true
  let Mf := Pf * ρ * Pfᴴ
  let Mt := Pt * ρ * Ptᴴ
  have hMf : Mf.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pf
  have hMt : Mt.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pt
  obtain ⟨hpf, ρf, hρf, hMf_eq⟩ := r8s1_normalize_psd_density hMf hρ
  obtain ⟨hpt, ρt, hρt, hMt_eq⟩ := r8s1_normalize_psd_density hMt hρ
  have hproj_herm : ∀ b : Bool,
      (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_idem : ∀ b : Bool,
      AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_sum : AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; ext x
    cases x q <;> simp
  have hPf_sq : Pfᴴ * Pf = Pf := by
    dsimp [Pf]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hPt_sq : Ptᴴ * Pt = Pt := by
    dsimp [Pt]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hsum_id : Pfᴴ * Pf + Ptᴴ * Pt = 1 := by
    rw [hPf_sq, hPt_sq]
    dsimp [Pf, Pt]
    rw [← Matrix.kronecker_add, hproj_sum, Matrix.one_kronecker_one]
  have htr_sum : Mf.trace.re + Mt.trace.re = 1 := by
    have htrC : Mf.trace + Mt.trace = 1 := by
      dsimp [Mf, Mt]
      rw [Matrix.trace_mul_cycle Pf ρ Pfᴴ, Matrix.trace_mul_cycle Pt ρ Ptᴴ,
        ← Matrix.trace_add, ← Matrix.add_mul, hsum_id, one_mul, hρ.2]
    simpa [Complex.add_re] using congrArg Complex.re htrC
  exact ⟨Mf.trace.re, Mt.trace.re, ρf, ρt, hpf, hpt, htr_sum, hρf, hρt, hMf_eq, hMt_eq⟩

theorem r8s1_traceDist_density_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₁ σ₂ : Matrix ι ι ℂ}
    (hσ₁ : WildeQIT.IsDensityOperator σ₁) (hσ₂ : WildeQIT.IsDensityOperator σ₂) :
    WildeQIT.traceDist σ₁ σ₂ ≤ 2 := by
  unfold WildeQIT.traceDist
  calc WildeQIT.traceNorm (σ₁ - σ₂)
      ≤ σ₁.trace.re + σ₂.trace.re := r8s1_traceNorm_sub_posSemidef_le hσ₁.1 hσ₂.1
    _ = 1 + 1 := by rw [hσ₁.2, hσ₂.2, Complex.one_re]
    _ = 2 := by norm_num

/-! ### Part 2: Gates, Unitarity, and Circuit Lifting Helpers -/

theorem r8s1_ofMatrix1_isUnitary {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (Gate.ofMatrix1 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix1]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun b => b 0
      invFun := fun b _ => b
      left_inv := fun b => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem r8s1_ofMatrix2_isUnitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix2]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by simp }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem r8s1_hadamard_mem_unitary : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamard * hadamardᴴ = 1
  have hH : hadamardᴴ = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hH, hadamard_mul_self]

theorem r8s1_gateT_mem_unitary : gateT ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change gateT * gateTᴴ = 1
  have hT : gateTᴴ = Matrix.diagonal (fun a => if a then star (Complex.exp (Complex.I * Real.pi / 4)) else 1) := by
    ext x y
    simp only [gateT, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hT, gateT, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      have harg : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem r8s1_cnot_mem_unitary : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cnot * cnotᴴ = 1
  have hC : cnotᴴ = cnot := by
    ext p q
    simp only [cnot, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hpq : p.1 = q.1 ∧ p.2 = xor q.2 q.1
    · have hqp : q.1 = p.1 ∧ q.2 = xor p.2 p.1 := by
        refine ⟨hpq.1.symm, ?_⟩
        rw [hpq.1, hpq.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_pos hpq, if_pos hqp, star_one]
    · have hqp : ¬ (q.1 = p.1 ∧ q.2 = xor p.2 p.1) := by
        intro h
        apply hpq
        refine ⟨h.1.symm, ?_⟩
        rw [h.1, h.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_neg hpq, if_neg hqp, star_zero]
  rw [hC]
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

theorem r8s1_rot_mem_unitary (θ : ℝ) : rot θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rot θ * (rot θ)ᴴ = 1
  have hdiag : (rot θ)ᴴ = Matrix.diagonal (fun x => if x then star (Complex.exp ((θ : ℂ) * Complex.I)) else 1) := by
    ext x y
    simp only [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hdiag, rot, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem r8s1_cliffordT_isUnitary : ∀ g ∈ CliffordT, g.IsUnitary := by
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact r8s1_ofMatrix1_isUnitary r8s1_hadamard_mem_unitary
  · exact r8s1_ofMatrix1_isUnitary r8s1_gateT_mem_unitary
  · exact r8s1_ofMatrix2_isUnitary r8s1_cnot_mem_unitary

theorem r8s1_cliffordTS_isUnitary : ∀ g ∈ CliffordTS, g.IsUnitary := by
  intro g hg
  rcases hg with hg | hg
  · exact r8s1_cliffordT_isUnitary g hg
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    exact r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary (Real.pi / 2))


theorem r8s1_cliffordRot_isUnitary : ∀ g ∈ CliffordRot, g.IsUnitary := by
  intro g hg
  rcases hg with (rfl | rfl | rfl) | ⟨θ, rfl⟩
  · exact r8s1_ofMatrix1_isUnitary r8s1_hadamard_mem_unitary
  · exact r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary (Real.pi / 2))
  · exact r8s1_ofMatrix2_isUnitary r8s1_cnot_mem_unitary
  · exact r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary θ)

theorem r8s1_nonCliffordRot_isUnitary : ∀ g ∈ nonCliffordRot, g.IsUnitary := by
  rintro g ⟨θ, _, rfl⟩
  exact r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary θ)

theorem r8s1_embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n) :
    embedOp (embedOp M u) w = embedOp M (u.trans w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases hR : ∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a
  · rw [if_pos hR]
    have hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a := by
      intro a ha
      apply hR a
      rintro ⟨c, hc⟩
      exact ha ⟨u c, hc⟩
    have hu : ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b) := by
      intro b hb
      apply hR (w b)
      rintro ⟨c, hc⟩
      exact hb ⟨c, w.injective hc⟩
    rw [if_pos hw]
    change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
      then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = _
    rw [if_pos hu]
  · rw [if_neg hR]
    simp only [not_forall] at hR
    rcases hR with ⟨a, ha, hne⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨b, rfl⟩
      have hbu : b ∉ Set.range u := by
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      by_cases hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a
      · rw [if_pos hw]
        change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
          then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = 0
        rw [if_neg (fun hu => hne (hu b hbu))]
      · rw [if_neg hw]
    · rw [if_neg (fun hw => hne (hw a haw))]

theorem r8s1_embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

theorem r8s1_embedOp_conjTranspose {m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp Mᴴ w = (embedOp M w)ᴴ := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w → z a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

theorem r8s1_embedOp_isUnitary {m n : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits m) ℂ) (w : Fin m ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change M * Mᴴ = 1 at hM
  change embedOp M w * (embedOp M w)ᴴ = 1
  rw [← r8s1_embedOp_conjTranspose, ← r8s1_embedOp_mul, hM, embedOp_one]

theorem r8s1_embedOp_of_gate_eq {n : ℕ} {g₁ g₂ : Gate} (h : g₁ = g₂)
    (w₁ : Fin g₁.arity ↪ Fin n) (w₂ : Fin g₂.arity ↪ Fin n)
    (hw : ∀ i : Fin g₂.arity, w₁ (i.cast (congrArg Gate.arity h).symm) = w₂ i) :
    embedOp g₁.mat w₁ = embedOp g₂.mat w₂ := by
  subst h
  have : w₁ = w₂ := DFunLike.ext w₁ w₂ hw
  subst this
  rfl

theorem r8s1_unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

theorem r8s1_unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (cs : Circuit S n) :
    Circuit.unitary (g :: cs) = Circuit.unitary cs * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

theorem r8s1_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  induction c₁ with
  | nil => simp [r8s1_unitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, r8s1_unitary_cons, ih, r8s1_unitary_cons, Matrix.mul_assoc]

theorem r8s1_circuit_unitary_mem_unitary {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n : ℕ} (c : Circuit S n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => rw [r8s1_unitary_nil]; exact one_mem _
  | cons g cs ih =>
      rw [r8s1_unitary_cons]
      exact mul_mem ih (r8s1_embedOp_isUnitary (hS g.gate g.mem) g.wires)

theorem r8s1_liftCircuit_unitary {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) :
    (r8_liftCircuit w c).unitary = embedOp c.unitary w := by
  induction c with
  | nil => simp [r8_liftCircuit, r8s1_unitary_nil, embedOp_one]
  | cons g cs ih =>
      dsimp only [r8_liftCircuit] at ih ⊢
      rw [List.map_cons, r8s1_unitary_cons, ih]
      change embedOp (Circuit.unitary cs) w * embedOp g.gate.mat (g.wires.trans w) = _
      rw [← r8s1_embedOp_trans, ← r8s1_embedOp_mul, r8s1_unitary_cons]

theorem r8s1_liftAncCircuit_unitary {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) :
    (r8_liftAncCircuit n c).unitary =
      embedOp c.unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ :=
  r8s1_liftCircuit_unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ c

theorem r8s1_foldr_gate_krausList {S : Set Gate} {n : ℕ}
    (cs : Circuit S n) (k : AdaptiveCircuit S n) :
    (cs.foldr AdaptiveCircuit.gate k).krausList =
      k.krausList.map (fun K => K * cs.unitary) := by
  induction cs with
  | nil =>
      rw [List.foldr_nil, r8s1_unitary_nil]
      simp
  | cons g gs ih =>
      simp only [List.foldr_cons, AdaptiveCircuit.krausList, ih, List.map_map]
      refine List.map_congr_left (fun K _ => ?_)
      dsimp only [Function.comp_apply]
      rw [r8s1_unitary_cons, Matrix.mul_assoc]

/-! ### Part 3: Channel & Partial Trace Helpers -/

theorem r8s1_isHermitian_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (M : Matrix ι ι ℂ) :
    (M * X * Mᴴ).IsHermitian := by
  change (M * X * Mᴴ)ᴴ = M * X * Mᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem r8s1_isHermitian_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ A ∈ l, A.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil =>
      change (0 : Matrix ι ι ℂ)ᴴ = 0
      exact Matrix.conjTranspose_zero
  | cons a as ih =>
      simp only [List.sum_cons]
      exact (hl a List.mem_cons_self).add (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

theorem r8s1_channelRef_isHermitian {S : Set Gate} {N m_ref : ℕ}
    (B : AdaptiveCircuit S N)
    {X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ} (hX : X.IsHermitian) :
    (B.channelRef m_ref X).IsHermitian := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine r8s1_isHermitian_list_sum _ ?_
  intro A hA
  rw [List.mem_map] at hA
  rcases hA with ⟨K, _, rfl⟩
  exact r8s1_isHermitian_conj hX _

theorem r8s1_channelRef_posSemidef {S : Set Gate} {N m_ref : ℕ}
    (B : AdaptiveCircuit S N)
    {X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ} (hX : X.PosSemidef) :
    (B.channelRef m_ref X).PosSemidef := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine r8s1_posSemidef_list_sum fun A hA => ?_
  rcases List.mem_map.mp hA with ⟨K, _, rfl⟩
  exact hX.mul_mul_conjTranspose_same _

private theorem r8s1_proj_conjTranspose {n : ℕ} (q : Fin n) (b : Bool) :
    (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private theorem r8s1_proj_mul_self {n : ℕ} (q : Fin n) (b : Bool) :
    AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem r8s1_proj_add {n : ℕ} (q : Fin n) :
    AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h; cases y q <;> simp
  · simp [h]

private theorem r8s1_list_sum_map_mul_left_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    (l.map fun K => A * K * B).sum = A * l.sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]

theorem r8s1_krausList_sum_conj_mul {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) :
    (B.krausList.map fun K => Kᴴ * K).sum = 1 := by
  induction B with
  | done =>
      simp [AdaptiveCircuit.krausList]
  | gate g k ih =>
      have hU : embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        r8s1_embedOp_isUnitary (hS g.gate g.mem) g.wires
      rw [Matrix.mem_unitaryGroup_iff'] at hU
      change (embedOp g.gate.mat g.wires)ᴴ * embedOp g.gate.mat g.wires = 1 at hU
      simp only [AdaptiveCircuit.krausList, List.map_map]
      have hcongr : (k.krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * embedOp g.gate.mat g.wires)) =
          ((k.krausList.map fun x => xᴴ * x).map fun K =>
            (embedOp g.gate.mat g.wires)ᴴ * K * embedOp g.gate.mat g.wires) := by
        rw [List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hcongr, r8s1_list_sum_map_mul_left_right, ih, Matrix.mul_one, hU]
  | measure q k ih =>
      simp only [AdaptiveCircuit.krausList, List.map_append, List.sum_append, List.map_map]
      have hbranch : ∀ b : Bool,
          ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)).sum =
            AdaptiveCircuit.proj q b := by
        intro b
        have hcongr : ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)) =
            (((k b).krausList.map fun x => xᴴ * x).map fun K =>
              (AdaptiveCircuit.proj q b)ᴴ * K * AdaptiveCircuit.proj q b) := by
          rw [List.map_map]
          refine List.map_congr_left (fun x _ => ?_)
          simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hcongr, r8s1_list_sum_map_mul_left_right, ih b, Matrix.mul_one,
          r8s1_proj_conjTranspose, r8s1_proj_mul_self]
      rw [hbranch false, hbranch true, r8s1_proj_add]

private theorem r8s1_list_sum_kronecker_one_left {m n : ℕ}
    (l : List (Matrix (Qubits n) (Qubits n) ℂ)) :
    (l.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).sum =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.kronecker_add]

theorem r8s1_channelRef_kraus_sum_one {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) (m : ℕ) :
    ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K).sum = 1 := by
  have h1 : ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K) =
      ((B.krausList.map fun K => Kᴴ * K).map
        fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun K _ => ?_)
    simp only [Function.comp_apply]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, r8s1_list_sum_kronecker_one_left, r8s1_krausList_sum_conj_mul hS B, Matrix.one_kronecker_one]

theorem r8s1_channelRef_cptp_traceNorm_le {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) (m : ℕ)
    {X : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm (B.channelRef m X) ≤ WildeQIT.traceNorm X := by
  dsimp only [AdaptiveCircuit.channelRef]
  have hmap : (B.krausList.map fun K =>
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * X *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
        fun K => K * X * Kᴴ) := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact r8s1_cptp_traceNorm_le
    (B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)
    (r8s1_channelRef_kraus_sum_one hS B m) hX

theorem r8s1_isDensityOperator_channelRef {S : Set Gate} {n m : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (B.channelRef m ρ) := by
  refine ⟨r8s1_channelRef_posSemidef B hρ.1, ?_⟩
  dsimp only [AdaptiveCircuit.channelRef]
  have hmap : (B.krausList.map fun K =>
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
        fun K => K * ρ * Kᴴ) := by
    rw [List.map_map]; rfl
  rw [hmap, r8s1_trace_list_map_kraus, r8s1_channelRef_kraus_sum_one hS B m, one_mul, hρ.2]

theorem r8s1_channelRef_sub {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (A C : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m A - B.channelRef m C = B.channelRef m (A - C) := by
  dsimp only [AdaptiveCircuit.channelRef]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons]
      have ih' : (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum -
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * C *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum =
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (A - C) *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum := ih
      rw [Matrix.mul_sub, Matrix.sub_mul, ← ih']
      abel

theorem r8s1_channelRef_add {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (A C : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m (A + C) = B.channelRef m A + B.channelRef m C := by
  dsimp only [AdaptiveCircuit.channelRef]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]
      abel

private def r8s1_appendEquiv (n a : ℕ) : Qubits n × Qubits a ≃ Qubits (n + a) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv z := by
    funext k
    induction k using Fin.addCases with
    | left i => simp [Fin.append_left]
    | right j => simp [Fin.append_right]

private theorem r8s1_kron_one_mul_conj_entry {m_ref n₁ n₂ : ℕ}
    (M : Matrix (Qubits n₁) (Qubits n₂) ℂ)
    (T : Matrix (Fin m_ref × Qubits n₂) (Fin m_ref × Qubits n₂) ℂ)
    (i₁ i₂ : Fin m_ref) (y₁ y₂ : Qubits n₁) :
    (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M) * T *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M)ᴴ) (i₁, y₁) (i₂, y₂) =
      ∑ z : Qubits n₂, ∑ w : Qubits n₂,
        M y₁ z * T (i₁, z) (i₂, w) * star (M y₂ w) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have h2 : (∑ s : Fin m_ref, ∑ w : Qubits n₂,
      (∑ r : Fin m_ref, ∑ z : Qubits n₂,
        (if i₁ = r then (1 : ℂ) else 0) * M y₁ z * T (r, z) (s, w)) *
      star ((if i₂ = s then (1 : ℂ) else 0) * M y₂ w)) =
      ∑ w : Qubits n₂, (∑ z : Qubits n₂, M y₁ z * T (i₁, z) (i₂, w)) * star (M y₂ w) := by
    rw [Finset.sum_eq_single i₂]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro s _ hs; simp [hs.symm]
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]

theorem r8s1_partialTraceAnc_zero {n a m_ref : ℕ} :
    r8_partialTraceAnc (0 : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) =
      0 := by
  ext p₁ p₂
  simp [r8_partialTraceAnc]

theorem r8s1_partialTraceAnc_add {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc (X + Y) = r8_partialTraceAnc X + r8_partialTraceAnc Y := by
  ext p₁ p₂
  simp [r8_partialTraceAnc, Finset.sum_add_distrib]

theorem r8s1_partialTraceAnc_sub {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc (X - Y) = r8_partialTraceAnc X - r8_partialTraceAnc Y := by
  ext p₁ p₂
  simp [r8_partialTraceAnc, Finset.sum_sub_distrib]

theorem r8s1_partialTraceAnc_smul {n a m_ref : ℕ} (c : ℂ)
    (X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc (c • X) = c • r8_partialTraceAnc X := by
  ext p₁ p₂
  simp [r8_partialTraceAnc, Finset.mul_sum]

theorem r8s1_partialTraceAnc_list_sum {n a m_ref : ℕ}
    (l : List (Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ)) :
    r8_partialTraceAnc l.sum = (l.map r8_partialTraceAnc).sum := by
  induction l with
  | nil => exact r8s1_partialTraceAnc_zero
  | cons X xs ih =>
      simp only [List.sum_cons, List.map_cons, r8s1_partialTraceAnc_add, ih]

theorem r8s1_isHermitian_partialTraceAnc {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    (r8_partialTraceAnc X).IsHermitian := by
  ext p₁ p₂
  simp only [Matrix.conjTranspose_apply, r8_partialTraceAnc, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : star (X (p₂.1, Fin.append p₂.2 j) (p₁.1, Fin.append p₁.2 j)) =
      Xᴴ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j) := rfl
  rw [hij, hX.eq]

private theorem r8s1_partialTraceAnc_kron_term {n a m_ref : ℕ}
    (K : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_partialTraceAnc
        (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          r8_tensorAncVec (r8_ket0Anc a) ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) =
      ∑ j : Qubits a,
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j) * ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j)ᴴ := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [r8_partialTraceAnc, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r8s1_kron_one_mul_conj_entry K (r8_tensorAncVec (r8_ket0Anc a) ρ)
        i₁ i₂ (Fin.append x₁ j) (Fin.append x₂ j),
      r8s1_kron_one_mul_conj_entry (AdaptiveCircuit.ancillaCompress K j) ρ i₁ i₂ x₁ x₂]
  rw [← Fintype.sum_equiv (r8s1_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      K (Fin.append x₁ j) (Fin.append p.1 p.2) *
        r8_tensorAncVec (r8_ket0Anc a) ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (K (Fin.append x₂ j) w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hket : ∀ (x : Qubits n) (z : Qubits a),
      (r8_ket0Anc a) (fun k => Fin.append x z (Fin.natAdd n k)) =
        if z = (fun _ => false) then 1 else 0 := by
    intro x z
    simp [r8_ket0Anc, Fin.append_right]
  have hinner : ∀ x : Qubits n,
      (∑ z : Qubits a, ∑ w : Qubits (n + a),
        K (Fin.append x₁ j) (Fin.append x z) *
          r8_tensorAncVec (r8_ket0Anc a) ρ (i₁, Fin.append x z) (i₂, w) *
          star (K (Fin.append x₂ j) w)) =
        ∑ w : Qubits (n + a),
          K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
            r8_tensorAncVec (r8_ket0Anc a) ρ
              (i₁, Fin.append x (fun _ => false)) (i₂, w) *
            star (K (Fin.append x₂ j) w) := by
    intro x
    rw [Finset.sum_eq_single (fun _ => false)]
    · intro z _ hz
      refine Finset.sum_eq_zero fun w _ => ?_
      simp only [r8_tensorAncVec, Matrix.of_apply, hket x z, if_neg hz, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_equiv (r8s1_appendEquiv n a) (fun p =>
    K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
      r8_tensorAncVec (r8_ket0Anc a) ρ
        (i₁, Fin.append x (fun _ => false)) (i₂, Fin.append p.1 p.2) *
      star (K (Fin.append x₂ j) (Fin.append p.1 p.2))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [r8_tensorAncVec, r8_ket0Anc, AdaptiveCircuit.ancillaCompress,
      Fin.append_left, Fin.append_right]
  · intro w _ hw
    simp [r8_tensorAncVec, r8_ket0Anc, Fin.append_right, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem r8s1_dataChannelRef_eq {S : Set Gate} {n a : ℕ}
    (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    B.dataChannelRef m_ref ρ =
      r8_partialTraceAnc (B.channelRef m_ref (r8_tensorAncVec (r8_ket0Anc a) ρ)) := by
  dsimp only [AdaptiveCircuit.dataChannelRef, AdaptiveCircuit.channelRef]
  rw [r8s1_partialTraceAnc_list_sum, List.map_map]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← ih]
      congr 1
      exact (r8s1_partialTraceAnc_kron_term K ρ).symm

private theorem r8s1_kron_embedAnc_tensorAncVec {n a m_ref : ℕ}
    (U : Matrix (Qubits a) (Qubits a) ℂ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩) *
      r8_tensorAncVec χ ρ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩)ᴴ =
      r8_tensorAncVec (U.mulVec χ) ρ := by
  let emb : Fin a ↪ Fin (n + a) := ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩
  have hemb_range : ∀ k : Fin (n + a),
      k ∉ Set.range emb ↔ ∃ i : Fin n, Fin.castAdd a i = k := by
    intro k
    constructor
    · intro hk
      induction k using Fin.addCases with
      | left i => exact ⟨i, rfl⟩
      | right j => exact absurd ⟨j, rfl⟩ hk
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      have hlt : (i : ℕ) < n := i.isLt
      have heq : n + (j : ℕ) = (i : ℕ) := by
        simpa [emb, Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val hj
      omega
  have hemb_append : ∀ (y : Qubits (n + a)) (x : Qubits n) (u : Qubits a),
      embedOp U emb y (Fin.append x u) =
        if (fun i => y (Fin.castAdd a i)) = x then U (fun j => y (Fin.natAdd n j)) u else 0 := by
    intro y x u
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ k : Fin (n + a), k ∉ Set.range emb → y k = Fin.append x u k) ↔
        (fun i => y (Fin.castAdd a i)) = x := by
      constructor
      · intro h
        funext i
        rw [h (Fin.castAdd a i) ((hemb_range (Fin.castAdd a i)).mpr ⟨i, rfl⟩), Fin.append_left]
      · intro h k hk
        rcases (hemb_range k).mp hk with ⟨i, rfl⟩
        rw [Fin.append_left, ← h]
    by_cases h : (fun i => y (Fin.castAdd a i)) = x
    · rw [if_pos (hiff.mpr h), if_pos h]
      congr 1
      funext j
      simp [Fin.append_right, emb]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [r8s1_kron_one_mul_conj_entry (embedOp U emb) (r8_tensorAncVec χ ρ) i₁ i₂ y₁ y₂]
  rw [← Fintype.sum_equiv (r8s1_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append p.1 p.2) *
        r8_tensorAncVec χ ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (embedOp U emb y₂ w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : (∑ x : Qubits n, ∑ u : Qubits a, ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append x u) *
        r8_tensorAncVec χ ρ (i₁, Fin.append x u) (i₂, w) *
        star (embedOp U emb y₂ w)) =
      ∑ u : Qubits a, ∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          r8_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w) := by
    rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hemb_append y₁ (fun i => y₁ (Fin.castAdd a i)) u, if_pos rfl]
    · intro x _ hx
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      rw [hemb_append y₁ x u, if_neg hx.symm, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : ∀ u : Qubits a,
      (∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          r8_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w)) =
        ∑ v : Qubits a,
          U (fun j => y₁ (Fin.natAdd n j)) u *
            (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
              χ u * star (χ v)) *
            star (U (fun j => y₂ (Fin.natAdd n j)) v) := by
    intro u
    rw [← Fintype.sum_equiv (r8s1_appendEquiv n a) (fun p =>
      U (fun j => y₁ (Fin.natAdd n j)) u *
        r8_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u)
          (i₂, Fin.append p.1 p.2) *
        star (embedOp U emb y₂ (Fin.append p.1 p.2))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hemb_append y₂ (fun i => y₂ (Fin.castAdd a i)) v, if_pos rfl]
      simp [r8_tensorAncVec, Fin.append_left, Fin.append_right]
    · intro x _ hx
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hemb_append y₂ x v, if_neg hx.symm, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  simp only [r8_tensorAncVec, Matrix.of_apply, Matrix.mulVec, dotProduct]
  calc ∑ u : Qubits a, ∑ v : Qubits a,
        U (fun j => y₁ (Fin.natAdd n j)) u *
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            χ u * star (χ v)) *
          star (U (fun j => y₂ (Fin.natAdd n j)) v)
      = ∑ u : Qubits a,
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            (U (fun j => y₁ (Fin.natAdd n j)) u * χ u)) *
          ∑ v : Qubits a, star (U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul]
          ring
    _ = ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
          (∑ u : Qubits a, U (fun j => y₁ (Fin.natAdd n j)) u * χ u) *
          star (∑ v : Qubits a, U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, star_sum]

theorem r8s1_prependAnc_dataChannelRef {S : Set Gate} {n a : ℕ}
    (cAnc : Circuit S a) (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    (r8_prependCircuit (r8_liftAncCircuit n cAnc) B).dataChannelRef m_ref ρ =
      r8_partialTraceAnc
        (B.channelRef m_ref (r8_tensorAncVec (cAnc.unitary.mulVec (r8_ket0Anc a)) ρ)) := by
  rw [r8s1_dataChannelRef_eq]
  refine congrArg r8_partialTraceAnc ?_
  dsimp only [r8_prependCircuit, AdaptiveCircuit.channelRef]
  rw [r8s1_foldr_gate_krausList, List.map_map]
  have hmap : (B.krausList.map ((fun K => ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
        r8_tensorAncVec (r8_ket0Anc a) ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) ∘
        fun K => K * (r8_liftAncCircuit n cAnc).unitary)) =
      (B.krausList.map fun K =>
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r8_liftAncCircuit n cAnc).unitary) *
            r8_tensorAncVec (r8_ket0Anc a) ρ *
            ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r8_liftAncCircuit n cAnc).unitary)ᴴ) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) := by
    refine List.map_congr_left fun K _ => ?_
    simp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (K * (r8_liftAncCircuit n cAnc).unitary) =
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r8_liftAncCircuit n cAnc).unitary) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmap, r8s1_liftAncCircuit_unitary, r8s1_kron_embedAnc_tensorAncVec]

private def r8s1_traceKraus {n a m_ref : ℕ} (j : Qubits a) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ :=
  (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
    Matrix.of fun (x : Qubits n) (y : Qubits (n + a)) =>
      if y = Fin.append x j then 1 else 0

private noncomputable def r8s1_traceKrausList (n a m_ref : ℕ) :
    List (Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ) :=
  (Finset.univ : Finset (Qubits a)).toList.map (r8s1_traceKraus (n := n) (m_ref := m_ref))

private theorem r8s1_partialTraceAnc_eq_kraus {n a m_ref : ℕ}
    (X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc X =
      ((r8s1_traceKrausList n a m_ref).map fun K => K * X * Kᴴ).sum := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [r8_partialTraceAnc, Matrix.of_apply, r8s1_traceKrausList, List.map_map]
  have hsum_list : ∀ (l : List (Qubits a)),
      ((l.map (fun j => r8s1_traceKraus (n := n) (m_ref := m_ref) j * X *
        (r8s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ)).sum) (i₁, x₁) (i₂, x₂) =
        (l.map fun j => X (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
        congr 1
        dsimp only [r8s1_traceKraus]
        rw [r8s1_kron_one_mul_conj_entry _ X i₁ i₂ x₁ x₂]
        rw [Finset.sum_eq_single (Fin.append x₁ j)]
        · simp only [Matrix.of_apply, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single (Fin.append x₂ j)]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => K * X * Kᴴ) ∘ r8s1_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        r8s1_traceKraus (n := n) (m_ref := m_ref) j * X *
          (r8s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ) := rfl
  rw [hcomp, hsum_list]
  symm
  exact Finset.sum_map_toList _ _

private theorem r8s1_traceKrausList_sum_conj_mul (n a m_ref : ℕ) :
    ((r8s1_traceKrausList n a m_ref).map fun K => Kᴴ * K).sum = 1 := by
  dsimp only [r8s1_traceKrausList]
  rw [List.map_map]
  have hterm : ∀ j : Qubits a,
      (r8s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ * r8s1_traceKraus (n := n) (m_ref := m_ref) j =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0) := by
    intro j
    dsimp only [r8s1_traceKraus]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
    congr 1
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [if_pos rfl]
      by_cases hj : (fun k => y₁ (Fin.natAdd n k)) = j
      · rw [if_pos hj]
        rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
        · have hyeq : y₁ = Fin.append (fun i => y₁ (Fin.castAdd a i)) j := by
            rw [← hj]
            exact ((r8s1_appendEquiv n a).right_inv y₁).symm
          rw [if_pos hyeq, mul_one]
          simp
        · intro x _ hx
          have hne : y₁ ≠ Fin.append x j := by
            intro heq
            apply hx
            funext i
            rw [heq, Fin.append_left]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : y₁ ≠ Fin.append x j := by
          intro heq
          apply hj
          funext k
          rw [heq, Fin.append_right]
        simp [hne]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y₁ = Fin.append x j
      · have h2 : y₂ ≠ Fin.append x j := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => Kᴴ * K) ∘ r8s1_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)) := by
    refine List.map_congr_left fun j _ => ?_
    exact hterm j
  rw [hcomp]
  have hsum : ∀ (l : List (Qubits a)),
      (l.map fun j => (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)).sum =
      (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          (l.map fun j => if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Matrix.kronecker_add, ← Matrix.diagonal_add]
  rw [hsum]
  have hdiag : (fun y : Qubits (n + a) =>
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) =
      fun _ => (1 : ℂ) := by
    funext y
    have hsum_eq : ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum =
        ∑ j : Qubits a, if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0 := by
      rw [← Finset.sum_map_toList]
    rw [hsum_eq, Finset.sum_ite_eq Finset.univ (fun k => y (Fin.natAdd n k))]
    simp
  rw [hdiag, Matrix.diagonal_one, Matrix.one_kronecker_one]

theorem r8s1_partialTraceAnc_traceNorm_le {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    WildeQIT.traceNorm (r8_partialTraceAnc X) ≤ WildeQIT.traceNorm X := by
  rw [r8s1_partialTraceAnc_eq_kraus]
  exact r8s1_cptp_traceNorm_le_rect (r8s1_traceKrausList n a m_ref)
    (r8s1_traceKrausList_sum_conj_mul n a m_ref) hX

theorem r8s1_posSemidef_partialTraceAnc {n a m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hσ : σ.PosSemidef) :
    (r8_partialTraceAnc σ).PosSemidef := by
  rw [r8s1_partialTraceAnc_eq_kraus]
  refine r8s1_posSemidef_list_sum fun M hM => ?_
  rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
  exact hσ.mul_mul_conjTranspose_same K

theorem r8s1_trace_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    (r8_partialTraceAnc σ).trace = σ.trace := by
  rw [r8s1_partialTraceAnc_eq_kraus, r8s1_trace_list_map_kraus,
    r8s1_traceKrausList_sum_conj_mul, one_mul]

theorem r8s1_isDensityOperator_partialTraceAnc {n a m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r8_partialTraceAnc σ) :=
  ⟨r8s1_posSemidef_partialTraceAnc hσ.1, (r8s1_trace_partialTraceAnc σ).trans hσ.2⟩

private def r8s1_liftAncMat {n a : ℕ} (χ : Qubits a → ℂ) :
    Matrix (Qubits (n + a)) (Qubits n) ℂ :=
  Matrix.of fun y x =>
    if (fun i => y (Fin.castAdd a i)) = x then χ (fun j => y (Fin.natAdd n j)) else 0

private theorem r8s1_tensorAncVec_eq_conj {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_tensorAncVec χ ρ =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ) * ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ)ᴴ := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [r8s1_kron_one_mul_conj_entry (r8s1_liftAncMat (n := n) χ) ρ i₁ i₂ y₁ y₂]
  rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
  · rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · simp only [r8s1_liftAncMat, Matrix.of_apply, ↓reduceIte, r8_tensorAncVec]
      ring
    · intro x₂ _ hx₂
      simp [r8s1_liftAncMat, hx₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₁ _ hx₁
    refine Finset.sum_eq_zero fun x₂ _ => ?_
    simp [r8s1_liftAncMat, hx₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r8s1_liftAncMat_conjTranspose_mul {n a : ℕ} (χ : Qubits a → ℂ) :
    (r8s1_liftAncMat (n := n) χ)ᴴ * r8s1_liftAncMat (n := n) χ =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, r8s1_liftAncMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv (r8s1_appendEquiv n a) (fun p =>
    star (if p.1 = x₁ then χ p.2 else 0) * (if p.1 = x₂ then χ p.2 else 0)) _ (fun p => by
      simp [r8s1_appendEquiv, Fin.append_left, Fin.append_right])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, mul_one]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · simp [hx]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r8s1_kron_liftAncMat_conjTranspose_mul {n a m_ref : ℕ} (χ : Qubits a → ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ)ᴴ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ) =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, r8s1_liftAncMat_conjTranspose_mul]
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hx : x₁ = x₂ <;> simp [hi, hx]

theorem r8s1_isDensityOperator_tensorAncVec {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (r8_tensorAncVec χ ρ) := by
  rw [r8s1_tensorAncVec_eq_conj]
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, r8s1_kron_liftAncMat_conjTranspose_mul, hχ,
    Complex.ofReal_one, one_smul, one_mul, hρ.2]

private theorem r8s1_tensorAncVec_phase {n a m_ref : ℕ} (Φ : ℝ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_tensorAncVec (fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ z) ρ =
      r8_tensorAncVec χ ρ := by
  ext p₁ p₂
  simp only [r8_tensorAncVec, Matrix.of_apply]
  have hunit : Complex.exp ((Φ : ℂ) * Complex.I) *
      star (Complex.exp ((Φ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp
  rw [star_mul]
  calc ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        (Complex.exp ((Φ : ℂ) * Complex.I) * χ (fun j => p₁.2 (Fin.natAdd n j))) *
        (star (χ (fun j => p₂.2 (Fin.natAdd n j))) * star (Complex.exp ((Φ : ℂ) * Complex.I)))
      = ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
          χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j))) *
          (Complex.exp ((Φ : ℂ) * Complex.I) * star (Complex.exp ((Φ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [hunit, mul_one]

theorem r8s1_channelWithAnc_approx_le {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n a : ℕ}
    (B : AdaptiveCircuit S (n + a))
    {χ₁ χ₂ : Qubits a → ℂ}
    (hχ₁ : (∑ z : Qubits a, ‖χ₁ z‖ ^ 2) = 1)
    (hχ₂ : (∑ z : Qubits a, ‖χ₂ z‖ ^ 2) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (Φ : ℝ)
    (hdist : Real.sqrt (∑ z : Qubits a,
      ‖Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z - χ₂ z‖ ^ 2) ≤ δ)
    (m_ref : ℕ)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist
      (r8_partialTraceAnc (B.channelRef m_ref (r8_tensorAncVec χ₁ ρ)))
      (r8_partialTraceAnc (B.channelRef m_ref (r8_tensorAncVec χ₂ ρ))) ≤ 2 * δ := by
  let χ₁' : Qubits a → ℂ := fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z
  have hχ₁' : (∑ z : Qubits a, ‖χ₁' z‖ ^ 2) = 1 := by
    calc ∑ z : Qubits a, ‖χ₁' z‖ ^ 2
        = ∑ z : Qubits a, ‖χ₁ z‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            simp [χ₁', Complex.norm_exp_ofReal_mul_I]
      _ = 1 := hχ₁
  have hten₁ : r8_tensorAncVec χ₁' ρ = r8_tensorAncVec χ₁ ρ :=
    r8s1_tensorAncVec_phase Φ χ₁ ρ
  rw [← hten₁]
  let M₁ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ₁'
  let M₂ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) χ₂
  let Δ := r8_tensorAncVec χ₁' ρ - r8_tensorAncVec χ₂ ρ
  have hΔ_eq : Δ = M₁ * ρ * M₁ᴴ - M₂ * ρ * M₂ᴴ := by
    dsimp [Δ, M₁, M₂]
    rw [r8s1_tensorAncVec_eq_conj (n := n) χ₁' ρ, r8s1_tensorAncVec_eq_conj (n := n) χ₂ ρ]
  have hΔ_herm : Δ.IsHermitian :=
    (hρ.1.mul_mul_conjTranspose_same M₁).isHermitian.sub
      (hρ.1.mul_mul_conjTranspose_same M₂).isHermitian |> fun h => by
        rw [← hΔ_eq] at h; exact h
  have hΔ_bound : WildeQIT.traceNorm Δ ≤ 2 * δ := by
    obtain ⟨S_u, hS_u, hnorm⟩ := r8s1_traceNorm_eq_trace_unitary hΔ_herm
    rw [hnorm]
    let R := CFC.sqrt ρ
    have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
    have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
    have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
    have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
    let A := (M₁ - M₂) * R
    let B₁ := M₁ * R
    let B₂ := M₂ * R
    have hΔ_fac : Δ = A * B₁ᴴ + B₂ * Aᴴ := by
      rw [hΔ_eq]
      dsimp [A, B₁, B₂]
      conv_lhs => rw [← hRRH]
      simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.mul_assoc]
      abel
    have hM₁_iso : M₁ᴴ * M₁ = 1 := by
      dsimp [M₁]
      rw [r8s1_kron_liftAncMat_conjTranspose_mul, hχ₁', Complex.ofReal_one, one_smul]
    have hM₂_iso : M₂ᴴ * M₂ = 1 := by
      dsimp [M₂]
      rw [r8s1_kron_liftAncMat_conjTranspose_mul, hχ₂, Complex.ofReal_one, one_smul]
    have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
      rw [hRRH, hρ.2, Complex.one_re]
    have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
      have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
        dsimp [B₁]
        calc (M₁ * R)ᴴ * (M₁ * R) = Rᴴ * (M₁ᴴ * M₁) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₁_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hF_B₂ : (Matrix.trace (B₂ * B₂ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₂ * B₂ᴴ) = Matrix.trace (B₂ᴴ * B₂) := Matrix.trace_mul_comm _ _
      have h2 : B₂ᴴ * B₂ = Rᴴ * R := by
        dsimp [B₂]
        calc (M₂ * R)ᴴ * (M₂ * R) = Rᴴ * (M₂ᴴ * M₂) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₂_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hMdiff : M₁ - M₂ =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z) := by
      ext ⟨i₁, y₁⟩ ⟨i₂, x₂⟩
      by_cases h : i₁ = i₂
      · subst h
        simp only [M₁, M₂, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte,
          one_mul, r8s1_liftAncMat, Matrix.of_apply]
        split_ifs <;> simp
      · simp [M₁, M₂, h]
    have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ δ ^ 2 := by
      have h1 : Matrix.trace (A * Aᴴ) = Matrix.trace (Aᴴ * A) := Matrix.trace_mul_comm _ _
      have h2 : Aᴴ * A = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
        dsimp [A]
        rw [hMdiff]
        calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r8s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)ᴴ *
              (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r8s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)
            = Rᴴ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r8s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))ᴴ *
              ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r8s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * (((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • 1) * R := by
                rw [r8s1_kron_liftAncMat_conjTranspose_mul]
          _ = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, hRRH, hρ.2, mul_one,
        Complex.ofReal_re]
      have hsq : Real.sqrt (∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun z _ => sq_nonneg _)] at hsq
    have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ δ := by
      calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
          ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hF_A
        _ = δ := Real.sqrt_sq hδ
    have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
              Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
              r8s1_frobenius_cauchy_schwarz (S_u * A) B₁
        _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
              rw [r8s1_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
        _ ≤ δ := by rwa [mul_one]
    have hterm2 : ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * B₂) * (S_u * B₂)ᴴ)).re *
              Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
              r8s1_frobenius_cauchy_schwarz (S_u * B₂) A
        _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
              rw [r8s1_trace_unitary_mul_frobenius hS_u, hF_B₂, Real.sqrt_one]
        _ ≤ δ := by rwa [one_mul]
    have htr_SΔ : Matrix.trace (S_u * Δ) =
        Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ) := by
      rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
        ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u B₂ Aᴴ]
    calc (Matrix.trace (S_u * Δ)).re
        ≤ ‖Matrix.trace (S_u * Δ)‖ := Complex.re_le_norm _
      _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ)‖ := by rw [htr_SΔ]
      _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hterm1 hterm2
      _ = 2 * δ := by ring
  unfold WildeQIT.traceDist
  rw [← r8s1_partialTraceAnc_sub, r8s1_channelRef_sub]
  have hcptp := r8s1_channelRef_cptp_traceNorm_le hS B m_ref hΔ_herm
  exact (r8s1_partialTraceAnc_traceNorm_le (r8s1_channelRef_isHermitian B hΔ_herm)).trans
    (hcptp.trans hΔ_bound)

private lemma r8s1_norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h_eq : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [h_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [hcos, hsc]
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [show 4 * Real.sin (θ / 2) ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hnorm_eq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_two]; ring
  linarith

theorem r8s1_traceDist_unitConj_rotOnWire_le {N m_ref : ℕ} (θ : ℝ) (q : Fin N)
    {ρ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist (r8_unitConj (r8_rotOnWire θ q) ρ) ρ ≤ 2 * |θ| := by
  let U_rot := r8_rotOnWire θ q
  have hU_rot_unit : U_rot ∈ Matrix.unitaryGroup (Qubits N) ℂ :=
    r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary θ)) _
  let U : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
    (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U_rot
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin m_ref × Qubits N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    dsimp [U]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, r8s1_unitary_mul_conjTranspose hU_rot_unit, Matrix.one_kronecker_one]
  have hΔ_herm : (U * ρ * Uᴴ - ρ).IsHermitian :=
    (hρ.1.mul_mul_conjTranspose_same U).isHermitian.sub hρ.1.isHermitian
  obtain ⟨S_u, hS_u, hnorm⟩ := r8s1_traceNorm_eq_trace_unitary hΔ_herm
  unfold WildeQIT.traceDist
  change WildeQIT.traceNorm (U * ρ * Uᴴ - ρ) ≤ 2 * |θ|
  rw [hnorm]
  let R := CFC.sqrt ρ
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
  let A := (U - 1) * R
  let B₁ := U * R
  have hΔ_fac : U * ρ * Uᴴ - ρ = A * B₁ᴴ + R * Aᴴ := by
    dsimp [A, B₁]
    conv_lhs => rw [← hRRH]
    simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
    rw [hRRH, hρ.2, Complex.one_re]
  have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
    have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
    have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
      dsimp [B₁]
      calc (U * R)ᴴ * (U * R) = Rᴴ * (Uᴴ * U) * R := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Rᴴ * R := by rw [r8s1_unitary_conjTranspose_mul hU_unit, Matrix.mul_one]
    rw [h1, h2, Matrix.trace_mul_comm, hF_R]
  have hU_diag : U = Matrix.diagonal (fun p : Fin m_ref × Qubits N =>
      if p.2 q then Complex.exp ((θ : ℂ) * Complex.I) else 1) := by
    have hrot_app : ∀ y x : Qubits N,
        r8_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
      intro y x
      change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
      simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply]
      have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
      rw [hq0]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [if_neg hyx]
        by_cases h1 : ∀ a : Fin N, a ∉ Set.range
            (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = x a
        · rw [if_pos h1]
          have hne : y q ≠ x q := by
            intro hq; apply hyx; funext a
            by_cases ha : a = q
            · subst ha; exact hq
            · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
          simp [rot, hne]
        · rw [if_neg h1]
    ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    have hU_ent : U (r₁, y₁) (r₂, y₂) =
        (if r₁ = r₂ then (1 : ℂ) else 0) * r8_rotOnWire θ q y₁ y₂ := by
      change ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) r₁ r₂) * U_rot y₁ y₂ = _
      rw [Matrix.one_apply]
    rw [hU_ent, hrot_app]
    simp only [Matrix.diagonal_apply, rot]
    by_cases hr : r₁ = r₂ <;> by_cases hy : y₁ = y₂ <;> simp [hr, hy]
  let d' : Fin m_ref × Qubits N → ℂ := fun p =>
    if p.2 q then Complex.exp ((θ : ℂ) * Complex.I) - 1 else 0
  have hU_sub : U - 1 = Matrix.diagonal d' := by
    ext p₁ p₂
    rw [hU_diag]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, d']
    by_cases hp : p₁ = p₂
    · subst hp; simp; split_ifs <;> ring
    · simp [hp]
  have hd'_le : ∀ p, ‖d' p‖ ≤ |θ| := by
    intro p; dsimp [d']
    split_ifs
    · exact r8s1_norm_exp_mul_I_sub_one_le θ
    · simp
  have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ |θ| ^ 2 := by
    rw [r8s1_trace_mul_conjTranspose_self_re A]
    have hA_entry : ∀ p k, A p k = d' p * R p k := by
      intro p k
      dsimp [A]
      rw [hU_sub, Matrix.diagonal_mul]
    have hR_norm : ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖R p k‖ ^ 2 = 1 := by
      have h0 : (Matrix.trace (R * Rᴴ)).re =
          ∑ p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N), ‖R p.1 p.2‖ ^ 2 :=
        r8s1_trace_mul_conjTranspose_self_re R
      rw [hF_R] at h0
      rw [← Fintype.sum_prod_type (f := fun p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N) => ‖R p.1 p.2‖ ^ 2)]
      exact h0.symm
    calc ∑ p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N), ‖A p.1 p.2‖ ^ 2
        = ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖d' p * R p k‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hA_entry p k]
      _ = ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖d' p‖ ^ 2 * ‖R p k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, mul_pow]
      _ ≤ ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, |θ| ^ 2 * ‖R p k‖ ^ 2 := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hd'_le p) 2) (sq_nonneg _)
      _ = |θ| ^ 2 * ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖R p k‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
      _ = |θ| ^ 2 := by rw [hR_norm, mul_one]
  have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ |θ| := by
    calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
        ≤ Real.sqrt (|θ| ^ 2) := Real.sqrt_le_sqrt hF_A
      _ = |θ| := Real.sqrt_sq (abs_nonneg θ)
  have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
            Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
            r8s1_frobenius_cauchy_schwarz (S_u * A) B₁
      _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
            rw [r8s1_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
      _ ≤ |θ| := by rwa [mul_one]
  have hterm2 : ‖Matrix.trace ((S_u * R) * Aᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * R) * Aᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * R) * (S_u * R)ᴴ)).re *
            Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
            r8s1_frobenius_cauchy_schwarz (S_u * R) A
      _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
            rw [r8s1_trace_unitary_mul_frobenius hS_u, hF_R, Real.sqrt_one]
      _ ≤ |θ| := by rwa [one_mul]
  have htr_SΔ : Matrix.trace (S_u * (U * ρ * Uᴴ - ρ)) =
      Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * R) * Aᴴ) := by
    rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
      ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u R Aᴴ]
  calc (Matrix.trace (S_u * (U * ρ * Uᴴ - ρ))).re
      ≤ ‖Matrix.trace (S_u * (U * ρ * Uᴴ - ρ))‖ := Complex.re_le_norm _
    _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * R) * Aᴴ)‖ := by rw [htr_SΔ]
    _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * R) * Aᴴ)‖ := norm_add_le _ _
    _ ≤ |θ| + |θ| := add_le_add hterm1 hterm2
    _ = 2 * |θ| := by ring


theorem r8s1_isHermitian_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ((c : ℂ) • X).IsHermitian := by
  change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]

private def r8s1_permMat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => if e i = j then 1 else 0

private lemma r8s1_permMat_conjTranspose_mul {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (r8s1_permMat e)ᴴ * r8s1_permMat e = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, r8s1_permMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm j₁)]
  · simp [Equiv.apply_symm_apply]
  · intro i _ hi
    have hne : e i ≠ j₁ := fun h => hi (e.injective (by simpa using h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma r8s1_permMat_mul_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (X : Matrix κ κ ℂ) :
    r8s1_permMat e * X * (r8s1_permMat e)ᴴ = X.submatrix e e := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, r8s1_permMat, Matrix.of_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e i₂)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e i₁)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem r8s1_isHermitian_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    (X.submatrix e e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun hX.eq (e i)) (e j)

theorem r8s1_traceNorm_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm (X.submatrix e e) = WildeQIT.traceNorm X := by
  apply le_antisymm
  · rw [← r8s1_permMat_mul_submatrix e X]
    have h1 : ([r8s1_permMat e].map fun K => Kᴴ * K).sum = 1 := by
      simp [r8s1_permMat_conjTranspose_mul]
    simpa using r8s1_cptp_traceNorm_le_rect [r8s1_permMat e] h1 hX
  · have hback : X = (X.submatrix e e).submatrix e.symm e.symm := by
      ext i j; simp
    conv_lhs => rw [hback]
    rw [← r8s1_permMat_mul_submatrix e.symm (X.submatrix e e)]
    have h1 : ([r8s1_permMat e.symm].map fun K => Kᴴ * K).sum = 1 := by
      simp [r8s1_permMat_conjTranspose_mul]
    simpa using r8s1_cptp_traceNorm_le_rect [r8s1_permMat e.symm] h1 (r8s1_isHermitian_submatrix e hX)

theorem r8s1_traceDist_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {A B : Matrix κ κ ℂ}
    (hAB : (A - B).IsHermitian) :
    WildeQIT.traceDist (A.submatrix e e) (B.submatrix e e) = WildeQIT.traceDist A B := by
  unfold WildeQIT.traceDist
  have hsub : A.submatrix e e - B.submatrix e e = (A - B).submatrix e e := by
    ext i j; simp
  rw [hsub]
  exact r8s1_traceNorm_submatrix e hAB

theorem r8s1_isDensityOperator_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {ρ : Matrix κ κ ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (ρ.submatrix e e) := by
  rw [← r8s1_permMat_mul_submatrix e ρ]
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, r8s1_permMat_conjTranspose_mul, one_mul, hρ.2]

/-! ### Part 4: Sequential 3-Wire Resource-State Preparation (`prep_resource_states`) -/

open QAlgorithms.Papers.Independent.Renew46.P12 (initializedMap idealMap)

private def r8s1_prodVec {N : ℕ} (f : Fin N → Bool → ℂ) : Qubits N → ℂ :=
  fun z => ∏ q : Fin N, f q (z q)

private theorem r8s1_ket0Anc_eq_prodVec (N : ℕ) :
    r8_ket0Anc N = r8s1_prodVec (fun _ => basisVec false) := by
  funext z
  simp only [r8_ket0Anc, r8s1_prodVec, basisVec]
  by_cases hz : z = fun _ => false
  · subst hz; simp
  · rw [if_neg hz]
    have hnot : ∃ q : Fin N, z q ≠ false := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    rcases hnot with ⟨q, hq⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

private theorem r8s1_prodVec_split {L M : ℕ} (g : Fin L → Bool → ℂ) (h : Fin M → Bool → ℂ)
    (z : Qubits (L + M)) :
    r8s1_prodVec (fun q => match finSumFinEquiv.symm q with
      | Sum.inl i => g i
      | Sum.inr j => h j) z =
      (∏ i : Fin L, g i (z (Fin.castAdd M i))) * (∏ j : Fin M, h j (z (Fin.natAdd L j))) := by
  dsimp only [r8s1_prodVec]
  rw [← Fintype.prod_equiv finSumFinEquiv (fun s => match s with
    | Sum.inl i => g i (z (Fin.castAdd M i))
    | Sum.inr j => h j (z (Fin.natAdd L j))) _ (fun s => by
      cases s <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])]
  rw [Fintype.prod_sum_type]

private theorem r8s1_sum_sq_prod {N : ℕ} (f : Fin N → Bool → ℂ) :
    (∑ z : Qubits N, ‖r8s1_prodVec f z‖ ^ 2) = ∏ q : Fin N, ∑ b : Bool, ‖f q b‖ ^ 2 := by
  have h1 : ∀ z : Qubits N, ‖r8s1_prodVec f z‖ ^ 2 = ∏ q : Fin N, ‖f q (z q)‖ ^ 2 := by
    intro z
    simp only [r8s1_prodVec, norm_prod, Finset.prod_pow]
  simp_rw [h1]
  exact (Fintype.prod_sum fun q b => ‖f q b‖ ^ 2).symm

private theorem r8s1_norm_sq_basisVec_false :
    ∑ b : Bool, ‖basisVec false b‖ ^ 2 = 1 := by
  simp [basisVec]

private theorem r8s1_norm_sq_resourceVec (θ : ℝ) :
    ∑ b : Bool, ‖resourceVec θ b‖ ^ 2 = 1 := by
  have h1 : (∑ b : Bool, ‖resourceVec θ b‖ ^ 2) =
      ‖resourceVec θ false‖ ^ 2 + ‖resourceVec θ true‖ ^ 2 := by
    rw [Fintype.sum_bool, add_comm]
  rw [h1]
  have hf : resourceVec θ false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]
  have ht : resourceVec θ true = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]
  rw [hf, ht, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem r8s1_hadamard_mulVec_basisVec_false :
    hadamard.mulVec (basisVec false) = plusVec := by
  ext b
  cases b <;> simp [hadamard, basisVec, plusVec, Matrix.mulVec, dotProduct]

private theorem r8s1_col_norm_le_frobNorm
    (X : Matrix (Qubits (1 + 2)) (Qubits 1) ℂ) (x₀ : Qubits 1) :
    Real.sqrt (∑ u : Qubits (1 + 2), ‖X u x₀‖ ^ 2) ≤ frobNorm X := by
  have hsq : ∑ u : Qubits (1 + 2), ‖X u x₀‖ ^ 2 ≤
      ∑ u : Qubits (1 + 2), ∑ x : Qubits 1, ‖X u x‖ ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    exact Finset.single_le_sum (f := fun x => ‖X u x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x₀)
  have hfrob : frobNorm X = Real.sqrt (∑ u : Qubits (1 + 2), ∑ x : Qubits 1, ‖X u x‖ ^ 2) := by
    dsimp [frobNorm]
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
    norm_cast
  rw [hfrob]
  exact Real.sqrt_le_sqrt hsq

private def r8s1_anc3Wire {L M : ℕ} (hM : 2 ≤ M) (i : Fin L) : Fin (1 + 2) ↪ Fin (L + M) where
  toFun k := match k with
    | ⟨0, _⟩ => Fin.castAdd M i
    | ⟨1, _⟩ => Fin.natAdd L ⟨0, by omega⟩
    | ⟨2, _⟩ => Fin.natAdd L ⟨1, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; have := congrArg Fin.val h; simp at this; try omega)

private def r8s1_lift3 {S : Set Gate} {L M : ℕ} (hM : 2 ≤ M) (i : Fin L)
    (c : Circuit S (1 + 2)) : Circuit S (L + M) :=
  r8_liftCircuit (r8s1_anc3Wire hM i) c

private theorem r8s1_lift3_size {S : Set Gate} {L M : ℕ} (hM : 2 ≤ M) (i : Fin L)
    (c : Circuit S (1 + 2)) :
    (r8s1_lift3 hM i c).size = c.size := by
  simp [r8s1_lift3, r8_liftCircuit, Circuit.size]

private theorem r8s1_lift3_unitary {S : Set Gate} {L M : ℕ} (hM : 2 ≤ M) (i : Fin L)
    (c : Circuit S (1 + 2)) :
    (r8s1_lift3 hM i c).unitary = embedOp c.unitary (r8s1_anc3Wire hM i) :=
  r8s1_liftCircuit_unitary (r8s1_anc3Wire hM i) c

private def r8s1_prepCirc3 {L M : ℕ} (hM : 2 ≤ M) (c : Fin L → Circuit CliffordT (1 + 2)) :
    List (Fin L) → Circuit CliffordT (L + M)
  | [] => []
  | i :: is => r8s1_lift3 hM i (c i) ++ r8s1_prepCirc3 hM c is

private theorem r8s1_prepCirc3_size {L M : ℕ} (hM : 2 ≤ M)
    (c : Fin L → Circuit CliffordT (1 + 2)) (l : List (Fin L)) :
    (r8s1_prepCirc3 hM c l).size = (l.map fun i => (c i).size).sum := by
  induction l with
  | nil => simp [r8s1_prepCirc3, Circuit.size]
  | cons i is ih =>
      simp only [r8s1_prepCirc3, Circuit.size, List.length_append, List.map_cons, List.sum_cons]
      have h1 : (r8s1_lift3 hM i (c i)).length = (c i).size := r8s1_lift3_size hM i (c i)
      dsimp only [Circuit.size] at ih h1
      omega

private theorem r8s1_prepCirc3_append {L M : ℕ} (hM : 2 ≤ M)
    (c : Fin L → Circuit CliffordT (1 + 2)) (l₁ l₂ : List (Fin L)) :
    r8s1_prepCirc3 hM c (l₁ ++ l₂) = r8s1_prepCirc3 hM c l₁ ++ r8s1_prepCirc3 hM c l₂ := by
  induction l₁ with
  | nil => simp [r8s1_prepCirc3]
  | cons i is ih => simp [r8s1_prepCirc3, ih, List.append_assoc]

private noncomputable def r8s1_splitRangeEquiv {k N : ℕ} (w : Fin k ↪ Fin N) :
    Qubits N ≃ Qubits k × ({a : Fin N // a ∉ Set.range w} → Bool) where
  toFun y := (y ∘ w, fun a => y a.1)
  invFun p a :=
    if h : ∃ j : Fin k, w j = a then p.1 (Classical.choose h)
    else p.2 ⟨a, fun ⟨j, hj⟩ => h ⟨j, hj⟩⟩
  left_inv y := by
    funext a
    by_cases h : ∃ j : Fin k, w j = a
    · simp only [dif_pos h, Function.comp_apply]
      rw [Classical.choose_spec h]
    · simp only [dif_neg h]
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun a => ?_)
    · have h : ∃ j' : Fin k, w j' = w j := ⟨j, rfl⟩
      simp only [Function.comp_apply, dif_pos h]
      rw [w.injective (Classical.choose_spec h)]
    · have h : ¬ ∃ j : Fin k, w j = a.1 := fun ⟨j, hj⟩ => a.2 ⟨j, hj⟩
      simp only [dif_neg h]

private theorem r8s1_embedOp_mulVec_prodVec_zeroAnc {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N)
    (f : Fin N → Bool → ℂ) (hf : ∀ j : Fin k, f (w j) = basisVec false)
    (y : Qubits N) :
    (embedOp M w).mulVec (r8s1_prodVec f) y =
      M (y ∘ w) (fun _ => false) *
        ∏ a : {a : Fin N // a ∉ Set.range w}, f a.1 (y a.1) := by
  classical
  let z₀ : Qubits N := fun a => if a ∈ Set.range w then false else y a
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply, r8s1_prodVec]
  rw [Finset.sum_eq_single z₀]
  · have hcond : ∀ a : Fin N, a ∉ Set.range w → y a = z₀ a := by
      intro a ha
      dsimp only [z₀]
      rw [if_neg ha]
    have hz₀w : z₀ ∘ w = fun _ => false := by
      funext j
      dsimp only [Function.comp_apply, z₀]
      rw [if_pos ⟨j, rfl⟩]
    rw [if_pos hcond, hz₀w]
    congr 1
    have hsplit : (∏ q : Fin N, f q (z₀ q)) =
        (∏ q ∈ Finset.univ.filter (fun q => q ∈ Set.range w), f q (z₀ q)) *
        (∏ q ∈ Finset.univ.filter (fun q => q ∉ Set.range w), f q (z₀ q)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q => q ∈ Set.range w)
        (fun q => f q (z₀ q))).symm
    rw [hsplit]
    have h1 : (∏ q ∈ Finset.univ.filter (fun q => q ∈ Set.range w), f q (z₀ q)) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨j, rfl⟩
      have hz0j : z₀ (w j) = false := by
        dsimp only [z₀]; rw [if_pos ⟨j, rfl⟩]
      rw [hz0j, hf j]
      simp [basisVec]
    rw [h1, one_mul]
    rw [Finset.prod_subtype (Finset.univ.filter (fun q => q ∉ Set.range w))
      (p := fun q => q ∉ Set.range w) (by intro a; simp) (fun a => f a (z₀ a))]
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [z₀]
    rw [if_neg a.2]
  · intro z _ hz
    have hne : ∃ a : Fin N, z a ≠ z₀ a := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    rcases hne with ⟨a, ha⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨j, rfl⟩
      have hz0j : z₀ (w j) = false := by
        dsimp only [z₀]; rw [if_pos ⟨j, rfl⟩]
      have hzf : z (w j) ≠ false := by rwa [hz0j] at ha
      have hprod0 : (∏ q : Fin N, f q (z q)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (w j)) (by simp [hf j, basisVec, hzf])
      rw [hprod0, mul_zero]
    · have hz0a : z₀ a = y a := by
        dsimp only [z₀]; rw [if_neg haw]
      have hza : y a ≠ z a := by
        rw [hz0a] at ha
        exact ha.symm
      rw [if_neg (fun h => hza (h a haw)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r8s1_prodVec_eq_three_mul_rest {k N : ℕ} (w : Fin k ↪ Fin N)
    (g : Fin N → Bool → ℂ) (y : Qubits N) :
    r8s1_prodVec g y =
      (∏ j : Fin k, g (w j) (y (w j))) *
        ∏ a : {a : Fin N // a ∉ Set.range w}, g a.1 (y a.1) := by
  classical
  dsimp only [r8s1_prodVec]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q => q ∈ Set.range w)
    (fun q => g q (y q))).symm
  rw [hsplit]
  congr 1
  · rw [← Finset.prod_image (f := fun q => g q (y q)) (g := fun j : Fin k => w j)
      (fun _ _ _ _ h => w.injective h)]
    have himg : Finset.univ.image (fun j : Fin k => w j) =
        Finset.univ.filter (fun q => q ∈ Set.range w) := by
      ext q
      simp [Set.mem_range]
    rw [himg]
  · exact Finset.prod_subtype (Finset.univ.filter (fun q => q ∉ Set.range w))
      (p := fun q => q ∉ Set.range w) (by intro a; simp) (fun a => g a (y a))

private theorem r8s1_idealMap_2_col0 (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (θ : ℝ) (hU : ∀ u : Qubits 1, (U.mulVec (r8_ket0Anc 1)) u = resourceVec θ (u 0))
    (u : Qubits (1 + 2)) :
    idealMap U 2 u (fun _ : Fin 1 => false) =
      resourceVec θ (u 0) * basisVec false (u 1) * basisVec false (u 2) := by
  have hcol : ∀ u1 : Qubits 1, U u1 (fun _ : Fin 1 => false) = resourceVec θ (u1 0) := by
    intro u1
    have hmul : (U.mulVec (r8_ket0Anc 1)) u1 = U u1 (fun _ : Fin 1 => false) := by
      simp only [Matrix.mulVec, dotProduct, r8_ket0Anc]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmul, hU u1]
  simp only [idealMap, Matrix.of_apply]
  by_cases h2 : (qubitsAppendEquiv 1 2 u).2 = (fun _ => false)
  · rw [if_pos h2]
    have hu1 : u 1 = false := by
      have := congrFun h2 ⟨0, by omega⟩
      simpa [qubitsAppendEquiv] using this
    have hu2 : u 2 = false := by
      have := congrFun h2 ⟨1, by omega⟩
      simpa [qubitsAppendEquiv] using this
    have h0 : (qubitsAppendEquiv 1 2 u).1 0 = u 0 := rfl
    rw [hcol, h0, hu1, hu2]
    simp [basisVec]
  · rw [if_neg h2]
    have hnot : u 1 ≠ false ∨ u 2 ≠ false := by
      by_contra hboth
      push Not at hboth
      apply h2
      funext j
      fin_cases j
      · simpa [qubitsAppendEquiv] using hboth.1
      · simpa [qubitsAppendEquiv] using hboth.2
    rcases hnot with h1 | h1
    · simp [basisVec, h1]
    · simp [basisVec, h1]

theorem r8s1_prep_resource_states {A : ℝ} (_hA : 0 < A)
    (hKMM : ∀ U : Matrix (Qubits 1) (Qubits 1) ℂ,
      U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ c : Circuit CliffordT (1 + 2),
        frobNorm (initializedMap c.unitary - idealMap U 2) ≤ ε ∧
        (c.size : ℝ) ≤ A * (Real.log (1 / ε) / Real.log 2 + 1))
    (L M : ℕ) (hL : 1 ≤ L) (hM : 2 ≤ M) (α : Fin L → ℝ) {δ_tot : ℝ} (hδ : 0 < δ_tot) :
    let C_RS : ℝ := A * (1 / Real.log 2 + 1)
    let ε₀ : ℝ := 1 / 2
    ∃ (cPrep : Circuit CliffordT (L + M)) (Φ : ℝ),
      (cPrep.size : ℝ) ≤ (L : ℝ) * (C_RS * Real.log (max (2 / ε₀) (2 * (L : ℝ) / δ_tot))) ∧
      (∑ z : Qubits (L + M), ‖(cPrep.unitary.mulVec (r8_ket0Anc (L + M))) z‖ ^ 2) = 1 ∧
      (∑ z : Qubits (L + M), ‖r8_productAncVec α z‖ ^ 2) = 1 ∧
      Real.sqrt (∑ z : Qubits (L + M),
        ‖Complex.exp ((Φ : ℂ) * Complex.I) *
          (cPrep.unitary.mulVec (r8_ket0Anc (L + M))) z -
          r8_productAncVec α z‖ ^ 2) ≤ δ_tot := by
  dsimp only
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  let ε_s : ℝ := min (1 / 4) (δ_tot / (2 * (L : ℝ)))
  have hε_pos : 0 < ε_s := lt_min (by positivity) (by positivity)
  have hε_le1 : ε_s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hinv_eq : 1 / ε_s = max (2 / (1 / 2 : ℝ)) (2 * (L : ℝ) / δ_tot) := by
    have h1 : (1 : ℝ) / (1 / 4 : ℝ) = 2 / (1 / 2 : ℝ) := by norm_num
    have h2 : 1 / (δ_tot / (2 * (L : ℝ))) = 2 * (L : ℝ) / δ_tot := by field_simp
    dsimp [ε_s]
    rcases le_total (1 / 4 : ℝ) (δ_tot / (2 * (L : ℝ))) with h | h
    · rw [min_eq_left h, h1]
      symm
      apply max_eq_left
      rw [← h1, ← h2]
      exact one_div_le_one_div_of_le (by positivity) h
    · rw [min_eq_right h, h2]
      symm
      apply max_eq_right
      rw [← h1, ← h2]
      exact one_div_le_one_div_of_le (by positivity) h
  have hinv_ge4 : 4 ≤ 1 / ε_s := by
    rw [hinv_eq]
    calc (4 : ℝ) = 2 / (1 / 2 : ℝ) := by norm_num
      _ ≤ max (2 / (1 / 2 : ℝ)) (2 * (L : ℝ) / δ_tot) := le_max_left _ _
  have hlog_ge1 : 1 ≤ Real.log (1 / ε_s) := by
    have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε_s) := Real.log_le_log (Real.exp_pos 1) (le_trans hexp4 hinv_ge4)
  let U_target : Fin L → Matrix (Qubits 1) (Qubits 1) ℂ :=
    fun i => (Gate.ofMatrix1 (rot (α i) * hadamard)).mat
  have hU_mem : ∀ i : Fin L, U_target i ∈ Matrix.unitaryGroup (Qubits 1) ℂ := fun i =>
    r8s1_ofMatrix1_isUnitary (mul_mem (r8s1_rot_mem_unitary (α i)) r8s1_hadamard_mem_unitary)
  have hKMM_i : ∀ i : Fin L, ∃ c : Circuit CliffordT (1 + 2),
      frobNorm (initializedMap c.unitary - idealMap (U_target i) 2) ≤ ε_s ∧
      (c.size : ℝ) ≤ A * (Real.log (1 / ε_s) / Real.log 2 + 1) :=
    fun i => hKMM (U_target i) (hU_mem i) ε_s hε_pos hε_le1
  let c : Fin L → Circuit CliffordT (1 + 2) := fun i => Classical.choose (hKMM_i i)
  have hc_approx : ∀ i : Fin L,
      frobNorm (initializedMap (c i).unitary - idealMap (U_target i) 2) ≤ ε_s :=
    fun i => (Classical.choose_spec (hKMM_i i)).1
  have hc_size : ∀ i : Fin L,
      ((c i).size : ℝ) ≤ A * (Real.log (1 / ε_s) / Real.log 2 + 1) :=
    fun i => (Classical.choose_spec (hKMM_i i)).2
  let cPrep : Circuit CliffordT (L + M) := r8s1_prepCirc3 hM c (List.finRange L)
  refine ⟨cPrep, 0, ?_, ?_, ?_, ?_⟩
  · have hsz : (cPrep.size : ℝ) = ∑ i : Fin L, ((c i).size : ℝ) := by
      dsimp [cPrep]
      rw [r8s1_prepCirc3_size, Nat.cast_list_sum, List.map_map]
      simp only [Function.comp_def]
      rw [← Fin.sum_univ_def (fun i : Fin L => ((c i).size : ℝ))]
    have hsingle : ∀ i : Fin L,
        ((c i).size : ℝ) ≤ A * (1 / Real.log 2 + 1) * Real.log (1 / ε_s) := by
      intro i
      calc ((c i).size : ℝ)
          ≤ A * (Real.log (1 / ε_s) / Real.log 2 + 1) := hc_size i
        _ ≤ A * (Real.log (1 / ε_s) / Real.log 2 + Real.log (1 / ε_s)) := by
            gcongr
        _ = A * (1 / Real.log 2 + 1) * Real.log (1 / ε_s) := by ring
    rw [hsz, ← hinv_eq]
    calc ∑ i : Fin L, ((c i).size : ℝ)
        ≤ ∑ _ : Fin L, A * (1 / Real.log 2 + 1) * Real.log (1 / ε_s) :=
          Finset.sum_le_sum fun i _ => hsingle i
      _ = (L : ℝ) * (A * (1 / Real.log 2 + 1) * Real.log (1 / ε_s)) := by simp
  · let ψ₀ : EuclideanSpace ℂ (Qubits (L + M)) := WithLp.toLp 2 (r8_ket0Anc (L + M))
    have hψ₀_sq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (fun _ : Fin (L + M) => false)]
      · simp [ψ₀, r8_ket0Anc]
      · intro v _ hv; simp [ψ₀, r8_ket0Anc, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hψ₀ : ‖ψ₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg ψ₀), hψ₀_sq, Real.sqrt_one]
    have hU_prep : cPrep.unitary ∈ Matrix.unitaryGroup (Qubits (L + M)) ℂ :=
      r8s1_circuit_unitary_mem_unitary r8s1_cliffordT_isUnitary cPrep
    have hsq : ‖act cPrep.unitary ψ₀‖ ^ 2 = 1 := by
      rw [act_norm_of_mem_unitaryGroup hU_prep ψ₀, hψ₀, one_pow]
    simpa [act, ψ₀, EuclideanSpace.norm_sq_eq] using hsq
  · let prodTarget : Fin (L + M) → Bool → ℂ := fun q =>
      match finSumFinEquiv.symm q with
      | Sum.inl i => resourceVec (α i)
      | Sum.inr _ => basisVec false
    have hprod_eq : r8_productAncVec α = r8s1_prodVec prodTarget := by
      funext z
      exact (r8s1_prodVec_split (fun i => resourceVec (α i)) (fun _ => basisVec false) z).symm
    rw [hprod_eq, r8s1_sum_sq_prod]
    refine Finset.prod_eq_one fun q _ => ?_
    dsimp only [prodTarget]
    rcases finSumFinEquiv.symm q with i | j
    · exact r8s1_norm_sq_resourceVec (α i)
    · exact r8s1_norm_sq_basisVec_false
  · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    let f : ℕ → Fin (L + M) → Bool → ℂ := fun k q =>
      match finSumFinEquiv.symm q with
      | Sum.inl i => if (i : ℕ) < k then resourceVec (α i) else basisVec false
      | Sum.inr _ => basisVec false
    let ψ : ℕ → Qubits (L + M) → ℂ := fun k => r8s1_prodVec (f k)
    have hψ_0 : ψ 0 = r8_ket0Anc (L + M) := by
      have hf0 : f 0 = fun _ => basisVec false := by
        funext q
        dsimp only [f]
        cases finSumFinEquiv.symm q with
        | inl i => simp
        | inr j => rfl
      dsimp only [ψ]
      rw [hf0, ← r8s1_ket0Anc_eq_prodVec]
    have hψ_L : ψ L = r8_productAncVec α := by
      funext z
      have hfL : f L = fun q => match finSumFinEquiv.symm q with
          | Sum.inl i => resourceVec (α i)
          | Sum.inr _ => basisVec false := by
        funext q
        dsimp only [f]
        cases finSumFinEquiv.symm q with
        | inl i => simp [i.isLt]
        | inr j => rfl
      dsimp only [ψ]
      rw [hfL]
      exact r8s1_prodVec_split (fun i => resourceVec (α i)) (fun _ => basisVec false) z
    have hU_vec : ∀ (i : Fin L) (u : Qubits 1),
        ((U_target i).mulVec (r8_ket0Anc 1)) u = resourceVec (α i) (u 0) := by
      intro i u
      have h1 : ((U_target i).mulVec (r8_ket0Anc 1)) u =
          ((rot (α i) * hadamard).mulVec (basisVec false)) (u 0) := by
        simp only [U_target, Gate.ofMatrix1, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          r8_ket0Anc, basisVec]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
        · rw [Finset.sum_eq_single false]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← Matrix.mulVec_mulVec, r8s1_hadamard_mulVec_basisVec_false]
      rfl
    have hf_norm : ∀ (k : ℕ) (q : Fin (L + M)), (∑ b : Bool, ‖f k q b‖ ^ 2) = 1 := by
      intro k q
      dsimp only [f]
      cases finSumFinEquiv.symm q with
      | inl i =>
          dsimp only
          split_ifs
          · exact r8s1_norm_sq_resourceVec (α i)
          · exact r8s1_norm_sq_basisVec_false
      | inr j => exact r8s1_norm_sq_basisVec_false
    have hstep : ∀ (k : ℕ) (hk : k < L),
        let i : Fin L := ⟨k, hk⟩
        Real.sqrt (∑ y : Qubits (L + M),
          ‖((r8s1_lift3 hM i (c i)).unitary.mulVec (ψ k)) y - ψ (k + 1) y‖ ^ 2) ≤ ε_s := by
      intro k hk i
      let w := r8s1_anc3Wire hM i
      have hfw : ∀ j : Fin (1 + 2), f k (w j) = basisVec false := by
        intro j
        have hw0 : w ⟨0, by omega⟩ = Fin.castAdd M i := rfl
        have hw1 : w ⟨1, by omega⟩ = Fin.natAdd L ⟨0, by omega⟩ := rfl
        have hw2 : w ⟨2, by omega⟩ = Fin.natAdd L ⟨1, by omega⟩ := rfl
        fin_cases j
        · rw [hw0]; simp only [f, finSumFinEquiv_symm_apply_castAdd]; simp [i]
        · rw [hw1]; simp only [f, finSumFinEquiv_symm_apply_natAdd]
        · rw [hw2]; simp only [f, finSumFinEquiv_symm_apply_natAdd]
      have hf_off : ∀ a : {a : Fin (L + M) // a ∉ Set.range w}, f (k + 1) a.1 = f k a.1 := by
        intro a
        rcases Equiv.surjective finSumFinEquiv a.1 with ⟨s, hs⟩
        have hsymm : finSumFinEquiv.symm a.1 = s := by rw [← hs, Equiv.symm_apply_apply]
        dsimp only [f]
        rw [hsymm]
        cases s with
        | inl l =>
            have hne : l ≠ i := by
              rintro rfl
              apply a.2
              refine ⟨0, ?_⟩
              rw [← hs]
              rfl
            have hne_val : (l : ℕ) ≠ k := fun h => hne (Fin.ext h)
            have hiff : (l : ℕ) < k + 1 ↔ (l : ℕ) < k := by omega
            simp [hiff]
        | inr _ => rfl
      have hdiff_y : ∀ y : Qubits (L + M),
          ((r8s1_lift3 hM i (c i)).unitary.mulVec (ψ k)) y - ψ (k + 1) y =
            ((initializedMap (c i).unitary - idealMap (U_target i) 2) (y ∘ w) (fun _ : Fin 1 => false)) *
              ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (y a.1) := by
        intro y
        rw [r8s1_lift3_unitary]
        change (embedOp (c i).unitary w).mulVec (r8s1_prodVec (f k)) y - r8s1_prodVec (f (k + 1)) y = _
        rw [r8s1_embedOp_mulVec_prodVec_zeroAnc (c i).unitary w (f k) hfw y,
          r8s1_prodVec_eq_three_mul_rest w (f (k + 1)) y]
        have hrest : (∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f (k + 1) a.1 (y a.1)) =
            ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (y a.1) := by
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [hf_off a]
        have hthree : (∏ j : Fin (1 + 2), f (k + 1) (w j) (y (w j))) =
            idealMap (U_target i) 2 (y ∘ w) (fun _ : Fin 1 => false) := by
          rw [Fin.prod_univ_three]
          have hw0 : w 0 = Fin.castAdd M i := rfl
          have hw1 : w 1 = Fin.natAdd L ⟨0, by omega⟩ := rfl
          have hw2 : w 2 = Fin.natAdd L ⟨1, by omega⟩ := rfl
          have h0 : f (k + 1) (w 0) = resourceVec (α i) := by
            rw [hw0]; simp only [f, finSumFinEquiv_symm_apply_castAdd]; simp [i]
          have h1 : f (k + 1) (w 1) = basisVec false := by
            rw [hw1]; simp only [f, finSumFinEquiv_symm_apply_natAdd]
          have h2 : f (k + 1) (w 2) = basisVec false := by
            rw [hw2]; simp only [f, finSumFinEquiv_symm_apply_natAdd]
          rw [h0, h1, h2, r8s1_idealMap_2_col0 (U_target i) (α i) (hU_vec i) (y ∘ w)]
          rfl
        have hinit : (c i).unitary (y ∘ w) (fun _ => false) =
            initializedMap (c i).unitary (y ∘ w) (fun _ : Fin 1 => false) := by
          simp only [initializedMap, Matrix.of_apply]
          congr 1
          funext j
          fin_cases j <;> rfl
        rw [hrest, hthree, hinit, Matrix.sub_apply, sub_mul]
      simp_rw [hdiff_y]
      rw [Fintype.sum_equiv (r8s1_splitRangeEquiv w)
        (fun y => ‖((initializedMap (c i).unitary - idealMap (U_target i) 2) (y ∘ w) (fun _ : Fin 1 => false)) *
            ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (y a.1)‖ ^ 2)
        (fun p => ‖((initializedMap (c i).unitary - idealMap (U_target i) 2) p.1 (fun _ : Fin 1 => false)) *
            ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (p.2 a)‖ ^ 2)
        (fun y => rfl)]
      rw [Fintype.sum_prod_type]
      have hfac : (∑ u : Qubits (1 + 2), ∑ r : {a : Fin (L + M) // a ∉ Set.range w} → Bool,
          ‖((initializedMap (c i).unitary - idealMap (U_target i) 2) u (fun _ : Fin 1 => false)) *
            ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (r a)‖ ^ 2) =
          (∑ u : Qubits (1 + 2),
            ‖(initializedMap (c i).unitary - idealMap (U_target i) 2) u (fun _ : Fin 1 => false)‖ ^ 2) *
          (∑ r : {a : Fin (L + M) // a ∉ Set.range w} → Bool,
            ‖∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (r a)‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, mul_pow]
      have hrest_norm : (∑ r : {a : Fin (L + M) // a ∉ Set.range w} → Bool,
          ‖∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (r a)‖ ^ 2) = 1 := by
        have h1 : ∀ r : {a : Fin (L + M) // a ∉ Set.range w} → Bool,
            ‖∏ a : {a : Fin (L + M) // a ∉ Set.range w}, f k a.1 (r a)‖ ^ 2 =
              ∏ a : {a : Fin (L + M) // a ∉ Set.range w}, ‖f k a.1 (r a)‖ ^ 2 := by
          intro r; simp [norm_prod, Finset.prod_pow]
        simp_rw [h1]
        rw [← Fintype.prod_sum fun (a : {a : Fin (L + M) // a ∉ Set.range w}) b => ‖f k a.1 b‖ ^ 2]
        exact Finset.prod_eq_one fun a _ => hf_norm k a.1
      rw [hfac, hrest_norm, mul_one]
      exact (r8s1_col_norm_le_frobNorm _ _).trans (hc_approx i)
    have hind : ∀ k ≤ L,
        Real.sqrt (∑ y : Qubits (L + M),
          ‖((r8s1_prepCirc3 hM c ((List.finRange L).take k)).unitary.mulVec (ψ 0)) y - ψ k y‖ ^ 2) ≤
          (k : ℝ) * ε_s := by
      intro k hk
      induction k with
      | zero =>
          simp [r8s1_prepCirc3, r8s1_unitary_nil]
      | succ k ih =>
          have hk_lt : k < L := hk
          have hk_le : k ≤ L := hk_lt.le
          have ih' := ih hk_le
          let i : Fin L := ⟨k, hk_lt⟩
          have htake : (List.finRange L).take (k + 1) = (List.finRange L).take k ++ [i] := by
            rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]
            simp [i]
          have hcirc : r8s1_prepCirc3 hM c ((List.finRange L).take (k + 1)) =
              r8s1_prepCirc3 hM c ((List.finRange L).take k) ++ r8s1_lift3 hM i (c i) := by
            rw [htake, r8s1_prepCirc3_append]
            simp [r8s1_prepCirc3]
          have hU_eq : (r8s1_prepCirc3 hM c ((List.finRange L).take (k + 1))).unitary =
              (r8s1_lift3 hM i (c i)).unitary *
                (r8s1_prepCirc3 hM c ((List.finRange L).take k)).unitary := by
            rw [hcirc, r8s1_unitary_append]
          let U_k := (r8s1_prepCirc3 hM c ((List.finRange L).take k)).unitary
          let V_k := (r8s1_lift3 hM i (c i)).unitary
          have hV_unit : V_k ∈ Matrix.unitaryGroup (Qubits (L + M)) ℂ :=
            r8s1_circuit_unitary_mem_unitary r8s1_cliffordT_isUnitary _
          let vec1 : EuclideanSpace ℂ (Qubits (L + M)) :=
            WithLp.toLp 2 (fun y => (U_k.mulVec (ψ 0)) y - ψ k y)
          let vec2 : EuclideanSpace ℂ (Qubits (L + M)) :=
            WithLp.toLp 2 (fun y => (V_k.mulVec (ψ k)) y - ψ (k + 1) y)
          have hdecomp : ∀ y : Qubits (L + M),
              ((V_k * U_k).mulVec (ψ 0)) y - ψ (k + 1) y =
                (act V_k vec1).ofLp y + vec2.ofLp y := by
            intro y
            rw [← Matrix.mulVec_mulVec]
            have hsub : V_k.mulVec vec1.ofLp = V_k.mulVec (U_k.mulVec (ψ 0)) - V_k.mulVec (ψ k) := by
              change V_k.mulVec (U_k.mulVec (ψ 0) - ψ k) = _
              exact Matrix.mulVec_sub V_k (U_k.mulVec (ψ 0)) (ψ k)
            change (V_k.mulVec (U_k.mulVec (ψ 0))) y - ψ (k + 1) y =
              (V_k.mulVec vec1.ofLp) y + ((V_k.mulVec (ψ k)) y - ψ (k + 1) y)
            rw [hsub]
            simp only [Pi.sub_apply]
            ring
          have hnorm_eq : ∀ w : EuclideanSpace ℂ (Qubits (L + M)),
              Real.sqrt (∑ y : Qubits (L + M), ‖w.ofLp y‖ ^ 2) = ‖w‖ := by
            intro w
            rw [← EuclideanSpace.norm_sq_eq w, Real.sqrt_sq (norm_nonneg w)]
          have htri : Real.sqrt (∑ y : Qubits (L + M),
              ‖((V_k * U_k).mulVec (ψ 0)) y - ψ (k + 1) y‖ ^ 2) ≤
              ‖act V_k vec1‖ + ‖vec2‖ := by
            calc Real.sqrt (∑ y : Qubits (L + M),
                  ‖((V_k * U_k).mulVec (ψ 0)) y - ψ (k + 1) y‖ ^ 2)
                = Real.sqrt (∑ y : Qubits (L + M), ‖(act V_k vec1).ofLp y + vec2.ofLp y‖ ^ 2) := by
                    congr 1; refine Finset.sum_congr rfl fun y _ => by rw [hdecomp y]
              _ = ‖act V_k vec1 + vec2‖ := hnorm_eq (act V_k vec1 + vec2)
              _ ≤ ‖act V_k vec1‖ + ‖vec2‖ := norm_add_le _ _
          have h1 : ‖act V_k vec1‖ ≤ (k : ℝ) * ε_s := by
            rw [act_norm_of_mem_unitaryGroup hV_unit vec1, ← hnorm_eq vec1]
            exact ih'
          have h2 : ‖vec2‖ ≤ ε_s := by
            rw [← hnorm_eq vec2]
            exact hstep k hk_lt
          rw [hU_eq]
          calc Real.sqrt (∑ y : Qubits (L + M),
                ‖((V_k * U_k).mulVec (ψ 0)) y - ψ (k + 1) y‖ ^ 2)
              ≤ ‖act V_k vec1‖ + ‖vec2‖ := htri
            _ ≤ (k : ℝ) * ε_s + ε_s := add_le_add h1 h2
            _ = ((k + 1 : ℕ) : ℝ) * ε_s := by push_cast; ring
    have hL_bound := hind L le_rfl
    have htakeL : (List.finRange L).take L = List.finRange L := by
      rw [List.take_of_length_le (by simp)]
    rw [htakeL, hψ_0, hψ_L] at hL_bound
    calc Real.sqrt (∑ z : Qubits (L + M),
          ‖(cPrep.unitary.mulVec (r8_ket0Anc (L + M))) z - r8_productAncVec α z‖ ^ 2)
        ≤ (L : ℝ) * ε_s := hL_bound
      _ ≤ (L : ℝ) * (δ_tot / (2 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le
      _ = δ_tot / 2 := by field_simp
      _ ≤ δ_tot := half_le_self hδ.le


theorem r8_toCliffordTS_unitary {k : ℕ} (c : Circuit CliffordT k) :
    (r8_toCliffordTS c).unitary = c.unitary := by
  induction c with
  | nil => simp [r8_toCliffordTS, r8s1_unitary_nil]
  | cons g gs ih =>
      simp only [r8_toCliffordTS, List.map_cons, r8s1_unitary_cons]
      rw [← r8_toCliffordTS, ih]

end Remark8Step1Helpers

section Remark8Step2Helpers

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### Norm-square identities -/

theorem r8s2_norm_sq_basisVec (b : Bool) :
    ‖basisVec b false‖ ^ 2 + ‖basisVec b true‖ ^ 2 = 1 := by
  cases b <;> simp [basisVec]

theorem r8s2_norm_sq_plusVec :
    ‖plusVec false‖ ^ 2 + ‖plusVec true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [plusVec, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

theorem r8s2_resourceVec_false (θ : ℝ) :
    resourceVec θ false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

theorem r8s2_resourceVec_true (θ : ℝ) :
    resourceVec θ true = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

theorem r8s2_norm_sq_resourceVec (θ : ℝ) :
    ‖resourceVec θ false‖ ^ 2 + ‖resourceVec θ true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [r8s2_resourceVec_false, r8s2_resourceVec_true]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem r8s2_sum_bool_mul_star {v : Bool → ℂ} (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (∑ b : Bool, v b * star (v b)) = 1 := by
  rw [Fintype.sum_bool]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul (v false), hmul (v true), ← Complex.ofReal_add, add_comm, hv, Complex.ofReal_one]

/-! ### Wire manipulation and pure-wire lemmas -/

theorem r8s2_setWire_self {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    r8_setWire q b x q = b := by
  dsimp only [r8_setWire]
  exact Function.update_self q b x

theorem r8s2_setWire_of_ne {N : ℕ} {q a : Fin N} (h : a ≠ q) (b : Bool) (x : Qubits N) :
    r8_setWire q b x a = x a := by
  dsimp only [r8_setWire]
  exact Function.update_of_ne h b x

theorem r8s2_setWire_idem {N : ℕ} (q : Fin N) (b b' : Bool) (x : Qubits N) :
    r8_setWire q b (r8_setWire q b' x) = r8_setWire q b x := by
  funext a
  by_cases ha : a = q <;> simp [r8_setWire, ha]

theorem r8s2_setWire_comm {N : ℕ} {q q' : Fin N} (h : q ≠ q') (b b' : Bool) (x : Qubits N) :
    r8_setWire q b (r8_setWire q' b' x) = r8_setWire q' b' (r8_setWire q b x) := by
  funext a
  by_cases haq : a = q
  · subst haq; simp [r8_setWire, h]
  · by_cases haq' : a = q'
    · subst haq'; simp [r8_setWire, h.symm]
    · simp [r8_setWire, haq, haq']

private def r8s2_swapBit {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) : Qubits N :=
  r8_setWire q (if x q = c then d else if x q = d then c else x q) x

private theorem r8s2_swapBit_invol {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    r8s2_swapBit q c d (r8s2_swapBit q c d x) = x := by
  funext a
  by_cases ha : a = q
  · subst ha
    cases hx : x a <;> cases c <;> cases d <;> simp [r8s2_swapBit, r8s2_setWire_self, hx]
  · simp [r8s2_swapBit, r8s2_setWire_of_ne ha]

private theorem r8s2_swapBit_apply_eq_iff {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    r8s2_swapBit q c d x q = d ↔ x q = c := by
  simp only [r8s2_swapBit, r8s2_setWire_self]
  cases hxc : x q <;> cases hc : c <;> cases hd : d <;> simp

theorem r8s2_hasPureWire_traceAndSet_self {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_HasPureWire q v (r8_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_self, r8s2_setWire_idem]
  have hsum : (∑ b : Bool, (∑ b' : Bool, σ (p₁.1, r8_setWire q b' p₁.2) (p₂.1, r8_setWire q b' p₂.2)) *
      v b * star (v b)) =
      (∑ b' : Bool, σ (p₁.1, r8_setWire q b' p₁.2) (p₂.1, r8_setWire q b' p₂.2)) *
        (∑ b : Bool, v b * star (v b)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum, r8s2_sum_bool_mul_star hv, mul_one]

theorem r8s2_hasPureWire_traceAndSet_other {N m_ref : ℕ} {q q' : Fin N} (hq : q ≠ q')
    (v u : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : r8_HasPureWire q' u σ) :
    r8_HasPureWire q' u (r8_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_of_ne hq]
  have h1 : ∀ b b' : Bool,
      σ (p₁.1, r8_setWire q b (r8_setWire q' b' p₁.2))
        (p₂.1, r8_setWire q b (r8_setWire q' b' p₂.2)) =
      σ (p₁.1, r8_setWire q' b' (r8_setWire q b p₁.2))
        (p₂.1, r8_setWire q' b' (r8_setWire q b p₂.2)) := by
    intro b b'
    rw [r8s2_setWire_comm hq, r8s2_setWire_comm hq]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ b : Bool,
      (∑ b' : Bool, σ (p₁.1, r8_setWire q' b' (r8_setWire q b p₁.2))
        (p₂.1, r8_setWire q' b' (r8_setWire q b p₂.2))) *
          u (p₁.2 q') * star (u (p₂.2 q')) =
      σ (p₁.1, r8_setWire q b p₁.2) (p₂.1, r8_setWire q b p₂.2) := by
    intro b
    have := congrFun (congrFun hσ (p₁.1, r8_setWire q b p₁.2)) (p₂.1, r8_setWire q b p₂.2)
    simpa [r8_traceAndSetWire, r8s2_setWire_of_ne hq.symm] using this
  have hsum : (∑ x : Bool, (∑ y : Bool, σ (p₁.1, r8_setWire q' x (r8_setWire q y p₁.2))
        (p₂.1, r8_setWire q' x (r8_setWire q y p₂.2)))) *
      v (p₁.2 q) * star (v (p₂.2 q)) * u (p₁.2 q') * star (u (p₂.2 q')) =
      (∑ y : Bool, (∑ x : Bool, σ (p₁.1, r8_setWire q' x (r8_setWire q y p₁.2))
        (p₂.1, r8_setWire q' x (r8_setWire q y p₂.2))) * u (p₁.2 q') * star (u (p₂.2 q'))) *
      v (p₁.2 q) * star (v (p₂.2 q)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => by ring))
  rw [hsum]
  simp_rw [h2]

theorem r8s2_hasPureWire_tensorAncVec_of_factor {n a m_ref : ℕ}
    (k : Fin a) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (χ : Qubits a → ℂ) (rest : Qubits a → ℂ)
    (hχ : ∀ z, χ z = v (z k) * rest z)
    (hrest : ∀ b z, rest (r8_setWire k b z) = rest z)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_HasPureWire (Fin.natAdd n k) v (r8_tensorAncVec χ ρ) := by
  ext p₁ p₂
  simp only [r8_traceAndSetWire, r8_tensorAncVec, Matrix.of_apply]
  have hcast : ∀ b (x : Qubits (n + a)) (i : Fin n),
      r8_setWire (Fin.natAdd n k) b x (Fin.castAdd a i) = x (Fin.castAdd a i) := by
    intro b x i
    apply r8s2_setWire_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hnat : ∀ b (x : Qubits (n + a)),
      (fun j : Fin a => r8_setWire (Fin.natAdd n k) b x (Fin.natAdd n j)) =
        r8_setWire k b (fun j : Fin a => x (Fin.natAdd n j)) := by
    intro b x
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [r8s2_setWire_self]
    · have hne : Fin.natAdd n j ≠ Fin.natAdd n k := fun h => hjk (Fin.natAdd_injective a n h)
      simp [r8s2_setWire_of_ne hne, r8s2_setWire_of_ne hjk]
  have hterm : ∀ b : Bool,
      ρ (p₁.1, fun i => r8_setWire (Fin.natAdd n k) b p₁.2 (Fin.castAdd a i))
          (p₂.1, fun i => r8_setWire (Fin.natAdd n k) b p₂.2 (Fin.castAdd a i)) *
        χ (fun j => r8_setWire (Fin.natAdd n k) b p₁.2 (Fin.natAdd n j)) *
        star (χ (fun j => r8_setWire (Fin.natAdd n k) b p₂.2 (Fin.natAdd n j))) =
      (ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        rest (fun j => p₁.2 (Fin.natAdd n j)) *
        star (rest (fun j => p₂.2 (Fin.natAdd n j)))) *
        (v b * star (v b)) := by
    intro b
    simp_rw [hcast, hnat, hχ, r8s2_setWire_self, hrest, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, r8s2_sum_bool_mul_star hv, mul_one]
  rw [hχ (fun j => p₁.2 (Fin.natAdd n j)), hχ (fun j => p₂.2 (Fin.natAdd n j))]
  simp only [star_mul']
  ring

theorem r8s2_traceAndSetWire_smul {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (c : ℂ) (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_traceAndSetWire q v (c • σ) = c • r8_traceAndSetWire q v σ := by
  ext p₁ p₂
  simp only [r8_traceAndSetWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem r8s2_traceAndSetWire_add {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_traceAndSetWire q v (σ₁ + σ₂) =
      r8_traceAndSetWire q v σ₁ + r8_traceAndSetWire q v σ₂ := by
  ext p₁ p₂
  simp only [r8_traceAndSetWire, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  ring

theorem r8s2_traceAndSetWire_comm {N m_ref : ℕ} {q₁ q₂ : Fin N} (hne : q₁ ≠ q₂)
    (v₁ v₂ : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_traceAndSetWire q₁ v₁ (r8_traceAndSetWire q₂ v₂ σ) =
      r8_traceAndSetWire q₂ v₂ (r8_traceAndSetWire q₁ v₁ σ) := by
  have hupd : ∀ (x : Qubits N) (b₁ b₂ : Bool),
      Function.update (Function.update x q₁ b₁) q₂ b₂ =
        Function.update (Function.update x q₂ b₂) q₁ b₁ := by
    intro x b₁ b₂
    funext a
    by_cases h1 : a = q₁ <;> by_cases h2 : a = q₂ <;>
      simp [h1, h2, hne, hne.symm]
  ext p₁ p₂
  simp only [r8_traceAndSetWire, Matrix.of_apply, r8_setWire,
    Function.update_of_ne hne.symm, Function.update_of_ne hne, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [hupd p₁.2 b₁ b₂, hupd p₂.2 b₁ b₂]
  ring

theorem r8s2_unitConj_apply {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (r₁ r₂ : Fin m_ref) (y₁ y₂ : Qubits N) :
    r8_unitConj U σ (r₁, y₁) (r₂, y₂) =
      ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        U y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (U y₂ x₂) := by
  simp only [r8_unitConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_comm]
  have h1 : (∑ x₂ : Qubits N, ∑ r'' : Fin m_ref,
      (∑ r' : Fin m_ref, ∑ x₁ : Qubits N,
        (if r₁ = r' then 1 else 0) * U y₁ x₁ * σ (r', x₁) (r'', x₂)) *
        (star (if r₂ = r'' then (1 : ℂ) else 0) * star (U y₂ x₂))) =
      ∑ x₂ : Qubits N,
        (∑ x₁ : Qubits N, U y₁ x₁ * σ (r₁, x₁) (r₂, x₂)) * star (U y₂ x₂) := by
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Fintype.sum_eq_single r₂ (fun r'' hr'' => by simp [hr''.symm])]
    simp only [↓reduceIte, star_one, one_mul]
    congr 1
    rw [Fintype.sum_eq_single r₁ (fun r' hr' => by simp [hr'.symm])]
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Finset.sum_mul]

theorem r8s2_unitConj_one {N m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj (1 : Matrix (Qubits N) (Qubits N) ℂ) σ = σ := by
  simp [r8_unitConj]

theorem r8s2_unitConj_mul {N m_ref : ℕ}
    (A B : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj (A * B) σ = r8_unitConj A (r8_unitConj B σ) := by
  simp only [r8_unitConj]
  have hk : ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (A * B)) =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ A) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem r8s2_unitConj_smul {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ) (c : ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj U (c • σ) = c • r8_unitConj U σ := by
  dsimp only [r8_unitConj]
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem r8s2_unitConj_add {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj U (σ₁ + σ₂) = r8_unitConj U σ₁ + r8_unitConj U σ₂ := by
  dsimp only [r8_unitConj]
  rw [Matrix.mul_add, Matrix.add_mul]

theorem r8s2_unitConj_posSemidef {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : σ.PosSemidef) :
    (r8_unitConj U σ).PosSemidef :=
  hσ.mul_mul_conjTranspose_same _

theorem r8s2_unitConj_isDensityOperator {N m_ref : ℕ}
    {U : Matrix (Qubits N) (Qubits N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Qubits N) ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r8_unitConj U σ) := by
  refine r8s1_isDensityOperator_conj_unitary hσ ?_
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change U * Uᴴ = 1 at hU
  change ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, hU, Matrix.one_kronecker_one]

private theorem r8s2_embedOp_swapBit_eq {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (b : Bool) (y x : Qubits N) :
    embedOp M w y x = embedOp M w (r8_setWire q b y) (r8s2_swapBit q (y q) b x) := by
  have hcomp_y : (r8_setWire q b y) ∘ w = y ∘ w := by
    funext i
    dsimp only [Function.comp_apply]
    exact r8s2_setWire_of_ne (fun h => hq ⟨i, h⟩) b y
  by_cases hxy : x q = y q
  · have hswap : r8s2_swapBit q (y q) b x = r8_setWire q b x := by
      simp [r8s2_swapBit, hxy]
    have hcomp_x : (r8_setWire q b x) ∘ w = x ∘ w := by
      funext i
      dsimp only [Function.comp_apply]
      exact r8s2_setWire_of_ne (fun h => hq ⟨i, h⟩) b x
    rw [hswap]
    simp only [embedOp, Matrix.of_apply, hcomp_y, hcomp_x]
    congr 1
    apply propext
    constructor
    · intro h a ha
      by_cases haq : a = q
      · subst haq; simp [r8s2_setWire_self]
      · simp [r8s2_setWire_of_ne haq, h a ha]
    · intro h a ha
      by_cases haq : a = q
      · subst haq; exact hxy.symm
      · have := h a ha
        simpa [r8s2_setWire_of_ne haq] using this
  · have h1 : embedOp M w y x = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg (fun h => hxy (h q hq).symm)]
    have h2 : embedOp M w (r8_setWire q b y) (r8s2_swapBit q (y q) b x) = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      have hq' := h q hq
      rw [r8s2_setWire_self] at hq'
      have hx' : r8s2_swapBit q (y q) b x q = b := hq'.symm
      rw [r8s2_swapBit_apply_eq_iff] at hx'
      exact hxy hx'
    rw [h1, h2]

theorem r8s2_traceAndSetWire_unitConj_embedOp {k N m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj (embedOp M w) (r8_traceAndSetWire q v σ) =
      r8_traceAndSetWire q v (r8_unitConj (embedOp M w) σ) := by
  ext p₁ p₂
  rcases p₁ with ⟨r₁, y₁⟩
  rcases p₂ with ⟨r₂, y₂⟩
  rw [r8s2_unitConj_apply]
  simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_unitConj_apply]
  have hleft : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp M w y₁ x₁ *
        ((∑ b : Bool, σ (r₁, r8_setWire q b x₁) (r₂, r8_setWire q b x₂)) *
          v (x₁ q) * star (v (x₂ q))) *
        star (embedOp M w y₂ x₂)) =
      (∑ b : Bool, ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        embedOp M w y₁ x₁ * σ (r₁, r8_setWire q b x₁) (r₂, r8_setWire q b x₂) *
          star (embedOp M w y₂ x₂)) *
        v (y₁ q) * star (v (y₂ q)) := by
    have hterm : ∀ x₁ x₂ : Qubits N,
        embedOp M w y₁ x₁ *
          ((∑ b : Bool, σ (r₁, r8_setWire q b x₁) (r₂, r8_setWire q b x₂)) *
            v (x₁ q) * star (v (x₂ q))) *
          star (embedOp M w y₂ x₂) =
        ∑ b : Bool,
          (embedOp M w y₁ x₁ * σ (r₁, r8_setWire q b x₁) (r₂, r8_setWire q b x₂) *
            star (embedOp M w y₂ x₂)) *
            v (y₁ q) * star (v (y₂ q)) := by
      intro x₁ x₂
      by_cases hx₁ : x₁ q = y₁ q
      · by_cases hx₂ : x₂ q = y₂ q
        · rw [hx₁, hx₂]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        · have h0 : embedOp M w y₂ x₂ = 0 := by
            simp only [embedOp, Matrix.of_apply]
            exact if_neg (fun h => hx₂ (h q hq).symm)
          simp [h0]
      · have h0 : embedOp M w y₁ x₁ = 0 := by
          simp only [embedOp, Matrix.of_apply]
          exact if_neg (fun h => hx₁ (h q hq).symm)
        simp [h0]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
  rw [hleft]
  congr 2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have reindex : ∀ (f : Qubits N → Qubits N → ℂ),
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f x₁ x₂) =
        ∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f (r8s2_swapBit q (y₁ q) b x₁) (r8s2_swapBit q (y₂ q) b x₂) := by
    intro f
    refine Fintype.sum_equiv
      ⟨r8s2_swapBit q (y₁ q) b, r8s2_swapBit q (y₁ q) b, r8s2_swapBit_invol q (y₁ q) b, r8s2_swapBit_invol q (y₁ q) b⟩
      _ _ (fun x₁ => ?_)
    refine Fintype.sum_equiv
      ⟨r8s2_swapBit q (y₂ q) b, r8s2_swapBit q (y₂ q) b, r8s2_swapBit_invol q (y₂ q) b, r8s2_swapBit_invol q (y₂ q) b⟩
      _ _ (fun x₂ => ?_)
    dsimp only [Equiv.coe_fn_mk]
    rw [r8s2_swapBit_invol, r8s2_swapBit_invol]
  rw [reindex (fun x₁ x₂ =>
    embedOp M w (r8_setWire q b y₁) x₁ * σ (r₁, x₁) (r₂, x₂) *
      star (embedOp M w (r8_setWire q b y₂) x₂))]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  rw [← r8s2_embedOp_swapBit_eq M w hq b y₁ x₁, ← r8s2_embedOp_swapBit_eq M w hq b y₂ x₂]
  by_cases hx₁ : x₁ q = y₁ q
  · by_cases hx₂ : x₂ q = y₂ q
    · have hs₁ : r8_setWire q b x₁ = r8s2_swapBit q (y₁ q) b x₁ := by simp [r8s2_swapBit, hx₁]
      have hs₂ : r8_setWire q b x₂ = r8s2_swapBit q (y₂ q) b x₂ := by simp [r8s2_swapBit, hx₂]
      rw [hs₁, hs₂]
    · have h0 : embedOp M w y₂ x₂ = 0 := by
        simp only [embedOp, Matrix.of_apply]
        exact if_neg (fun h => hx₂ (h q hq).symm)
      simp [h0]
  · have h0 : embedOp M w y₁ x₁ = 0 := by
      simp only [embedOp, Matrix.of_apply]
      exact if_neg (fun h => hx₁ (h q hq).symm)
    simp [h0]

private theorem r8s2_proj_eq_embedOp {N : ℕ} (q : Fin N) (b : Bool) :
    AdaptiveCircuit.proj q b =
      embedOp (Matrix.diagonal fun a : Qubits 1 => if a 0 = b then 1 else 0)
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) := by
  ext y z
  simp only [AdaptiveCircuit.proj, embedOp, Matrix.diagonal_apply, Matrix.of_apply]
  have hw0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  by_cases hyz : y = z
  · subst hyz
    simp [hw0]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
          z ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
      · exfalso; apply hyz; funext a
        by_cases ha : a = q
        · subst ha; simpa [hw0] using congrFun h2 0
        · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
      · rw [if_neg h2]
    · rw [if_neg h1]

theorem r8s2_traceAndSetWire_unitConj_proj {N m_ref : ℕ} {q' q : Fin N} (hq : q ≠ q')
    (b : Bool) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj (AdaptiveCircuit.proj q' b) (r8_traceAndSetWire q v σ) =
      r8_traceAndSetWire q v (r8_unitConj (AdaptiveCircuit.proj q' b) σ) := by
  rw [r8s2_proj_eq_embedOp]
  apply r8s2_traceAndSetWire_unitConj_embedOp
  rintro ⟨i, hi⟩
  exact hq hi.symm

theorem r8s2_partialTraceAnc_traceAndSetWire {n a m_ref : ℕ} (u : Fin a) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc (r8_traceAndSetWire (Fin.natAdd n u) v σ) = r8_partialTraceAnc σ := by
  ext p₁ p₂
  simp only [r8_partialTraceAnc, r8_traceAndSetWire, Matrix.of_apply]
  have happend_set : ∀ (p : Qubits n) (j : Qubits a) (b : Bool),
      r8_setWire (Fin.natAdd n u) b (Fin.append p j) = Fin.append p (r8_setWire u b j) := by
    intro p j b
    funext k
    rcases lt_or_ge k.val n with hlt | hge
    · let i : Fin n := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd a i := Fin.ext rfl
      have hne : k ≠ Fin.natAdd n u := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [r8s2_setWire_of_ne hne, hk, Fin.append_left, Fin.append_left]
    · have hk : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := by
        ext; simp; omega
      rw [hk]
      by_cases hju : (⟨k.val - n, by omega⟩ : Fin a) = u
      · rw [hju, r8s2_setWire_self, Fin.append_right, r8s2_setWire_self]
      · have hne : Fin.natAdd n ⟨k.val - n, by omega⟩ ≠ Fin.natAdd n u :=
          fun h => hju (Fin.natAdd_injective a n h)
        rw [r8s2_setWire_of_ne hne, Fin.append_right, Fin.append_right, r8s2_setWire_of_ne hju]
  have happend_at : ∀ (p : Qubits n) (j : Qubits a),
      Fin.append p j (Fin.natAdd n u) = j u := fun p j => Fin.append_right p j u
  simp_rw [happend_set, happend_at]
  let G : Qubits a → ℂ := fun j => σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)
  change (∑ j : Qubits a, (∑ b : Bool, G (r8_setWire u b j)) * v (j u) * star (v (j u))) =
    ∑ j : Qubits a, G j
  have hsplit : ∀ b : Bool,
      (∑ j : Qubits a, G (r8_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
    intro b
    have hsplit_c : (∑ j : Qubits a, G (r8_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ c : Bool, (v c * star (v c)) *
          (∑ j : Qubits a, if j u = c then G (r8_setWire u b j) else 0) := by
      have h1 : ∀ j : Qubits a,
          G (r8_setWire u b j) * (v (j u) * star (v (j u))) =
            ∑ c : Bool, (v c * star (v c)) * (if j u = c then G (r8_setWire u b j) else 0) := by
        intro j
        rw [Fintype.sum_bool]
        cases hj : j u <;> simp [mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
    rw [hsplit_c]
    have hconst : ∀ c : Bool,
        (∑ j : Qubits a, if j u = c then G (r8_setWire u b j) else 0) =
          ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
      intro c
      rw [Fintype.sum_equiv
        ⟨r8s2_swapBit u c b, r8s2_swapBit u c b, r8s2_swapBit_invol u c b, r8s2_swapBit_invol u c b⟩
        _ (fun j' => if j' u = b then G j' else 0)]
      intro j
      dsimp only [Equiv.coe_fn_mk]
      by_cases hj : j u = c
      · have hj' : r8s2_swapBit u c b j u = b := (r8s2_swapBit_apply_eq_iff u c b j).2 hj
        have hset : r8_setWire u b j = r8s2_swapBit u c b j := by simp [r8s2_swapBit, hj]
        simp [hj, hj', hset]
      · have hj' : r8s2_swapBit u c b j u ≠ b := fun h => hj ((r8s2_swapBit_apply_eq_iff u c b j).1 h)
        simp [hj, hj']
    simp_rw [hconst, ← Finset.sum_mul, r8s2_sum_bool_mul_star hv, one_mul]
  calc
    (∑ j : Qubits a, (∑ b : Bool, G (r8_setWire u b j)) * v (j u) * star (v (j u)))
      = ∑ b : Bool, ∑ j : Qubits a, G (r8_setWire u b j) * (v (j u) * star (v (j u))) := by
          simp_rw [mul_assoc, Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ b : Bool, ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
          refine Finset.sum_congr rfl (fun b _ => hsplit b)
    _ = ∑ j' : Qubits a, ∑ b : Bool, if j' u = b then G j' else 0 := Finset.sum_comm
    _ = ∑ j' : Qubits a, G j' := by
          refine Finset.sum_congr rfl (fun j' _ => by
            rw [Fintype.sum_bool]
            cases j' u <;> simp)

private def r8s2_wireResetKraus {N : ℕ} (q : Fin N) (v : Bool → ℂ) (b : Bool) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun y z => if z = r8_setWire q b y then v (y q) else 0

private theorem r8s2_wireResetKraus_action {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r8_unitConj (r8s2_wireResetKraus q v false) σ +
      r8_unitConj (r8s2_wireResetKraus q v true) σ =
    r8_traceAndSetWire q v σ := by
  have hterm : ∀ b : Bool, ∀ p₁ p₂ : Fin m_ref × Qubits N,
      r8_unitConj (r8s2_wireResetKraus q v b) σ p₁ p₂ =
        σ (p₁.1, r8_setWire q b p₁.2) (p₂.1, r8_setWire q b p₂.2) *
          v (p₁.2 q) * star (v (p₂.2 q)) := by
    intro b ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [r8_unitConj, r8s2_wireResetKraus, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₂
      (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (r8_setWire q b y₂)
      (fun u₁ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single i₁
      (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (r8_setWire q b y₁)
      (fun u₂ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    ring
  ext p₁ p₂
  simp only [Matrix.add_apply, r8_traceAndSetWire, Matrix.of_apply, Fintype.sum_bool,
    hterm false p₁ p₂, hterm true p₁ p₂]
  ring

private theorem r8s2_wireResetKraus_sum_one {N : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (r8s2_wireResetKraus q v false)ᴴ * r8s2_wireResetKraus q v false +
      (r8s2_wireResetKraus q v true)ᴴ * r8s2_wireResetKraus q v true = 1 := by
  have hnorm : star (v false) * v false + star (v true) * v true = 1 := by
    have hmul : ∀ b : Bool, star (v b) * v b = ((‖v b‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul false, hmul true, ← Complex.ofReal_add, hv, Complex.ofReal_one]
  ext z₁ z₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    r8s2_wireResetKraus, Matrix.of_apply, Matrix.one_apply]
  by_cases hzz : z₁ = z₂
  · subst hzz
    simp only [↓reduceIte]
    have hsplit : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = r8_setWire q b y then v (y q) else 0) *
            (if z₁ = r8_setWire q b y then v (y q) else 0)) =
        if z₁ q = b then
          (∑ y : Qubits N,
            if y = r8_setWire q false z₁ ∨ y = r8_setWire q true z₁ then
              star (v (y q)) * v (y q) else 0)
        else 0 := by
      intro b
      by_cases hzb : z₁ q = b
      · rw [if_pos hzb]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : z₁ = r8_setWire q b y ↔
            (y = r8_setWire q false z₁ ∨ y = r8_setWire q true z₁) := by
          constructor
          · intro h
            subst h
            cases hyq : y q
            · left
              funext a
              by_cases ha : a = q
              · subst ha; simp [r8_setWire, hyq]
              · simp [r8_setWire, Function.update_of_ne ha]
            · right
              funext a
              by_cases ha : a = q
              · subst ha; simp [r8_setWire, hyq]
              · simp [r8_setWire, Function.update_of_ne ha]
          · rintro (rfl | rfl)
            · funext a
              by_cases ha : a = q
              · subst ha; simp [r8_setWire, hzb]
              · simp [r8_setWire, Function.update_of_ne ha]
            · funext a
              by_cases ha : a = q
              · subst ha; simp [r8_setWire, hzb]
              · simp [r8_setWire, Function.update_of_ne ha]
        by_cases hy : z₁ = r8_setWire q b y
        · rw [if_pos hy, if_pos (hiff.mp hy)]
        · rw [if_neg hy, if_neg (mt hiff.mpr hy), star_zero, mul_zero]
      · rw [if_neg hzb]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : z₁ ≠ r8_setWire q b y := by
          intro h
          apply hzb
          have := congrFun h q
          simpa [r8_setWire] using this
        simp [hne]
    rw [hsplit false, hsplit true]
    have hdisj : r8_setWire q false z₁ ≠ r8_setWire q true z₁ := by
      intro h
      have := congrFun h q
      simp [r8_setWire] at this
    have hpair :
        (∑ y : Qubits N,
          if y = r8_setWire q false z₁ ∨ y = r8_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) = 1 := by
      have hsep : ∀ y : Qubits N,
          (if y = r8_setWire q false z₁ ∨ y = r8_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) =
          (if y = r8_setWire q false z₁ then star (v (y q)) * v (y q) else 0) +
          (if y = r8_setWire q true z₁ then star (v (y q)) * v (y q) else 0) := by
        intro y
        by_cases h1 : y = r8_setWire q false z₁
        · subst h1; simp [hdisj]
        · by_cases h2 : y = r8_setWire q true z₁
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsep, Finset.sum_add_distrib]
      have hterm : ∀ b : Bool,
          (∑ y : Qubits N,
            if y = r8_setWire q b z₁ then star (v (y q)) * v (y q) else 0) =
          star (v b) * v b := by
        intro b
        rw [Finset.sum_eq_single (r8_setWire q b z₁)
          (fun y _ hy => if_neg hy) (fun h => False.elim (h (Finset.mem_univ _)))]
        simp [r8_setWire]
      rw [hterm false, hterm true]
      exact hnorm
    rw [hpair]
    cases z₁ q <;> simp
  · simp only [hzz, ↓reduceIte]
    have hzero : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = r8_setWire q b y then v (y q) else 0) *
            (if z₂ = r8_setWire q b y then v (y q) else 0)) = 0 := by
      intro b
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : z₁ = r8_setWire q b y
      · have h2 : z₂ ≠ r8_setWire q b y := fun h2 => hzz (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    rw [hzero false, hzero true, add_zero]

theorem r8s2_traceAndSetWire_posSemidef {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : σ.PosSemidef) :
    (r8_traceAndSetWire q v σ).PosSemidef := by
  rw [← r8s2_wireResetKraus_action q v σ]
  exact (hσ.mul_mul_conjTranspose_same _).add (hσ.mul_mul_conjTranspose_same _)

theorem r8s2_traceAndSetWire_trace {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r8_traceAndSetWire q v σ).trace = σ.trace := by
  rw [← r8s2_wireResetKraus_action q v σ]
  have htr_conj : ∀ K : Matrix (Qubits N) (Qubits N) ℂ,
      (r8_unitConj K σ).trace =
        (σ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K))).trace := by
    intro K
    dsimp only [r8_unitConj]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  rw [Matrix.trace_add, htr_conj, htr_conj, ← Matrix.trace_add, ← Matrix.mul_add]
  have h1 :
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s2_wireResetKraus q v false)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s2_wireResetKraus q v false) +
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s2_wireResetKraus q v true)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r8s2_wireResetKraus q v true) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
      ← Matrix.kronecker_add, r8s2_wireResetKraus_sum_one q v hv, Matrix.one_kronecker_one]
  rw [h1, Matrix.mul_one]

theorem r8s2_traceAndSetWire_isDensityOperator {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r8_traceAndSetWire q v σ) :=
  ⟨r8s2_traceAndSetWire_posSemidef q v hσ.1, (r8s2_traceAndSetWire_trace q v hv σ).trans hσ.2⟩

/-! ### `channelRef` stepping lemmas -/

private theorem r8s2_list_sum_map_smul {α M : Type*} [AddCommMonoid M]
    [Module ℂ M] (l : List α) (c : ℂ) (f : α → M) :
    (l.map fun x => c • f x).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]

theorem r8s2_channelRef_smul {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (c : ℂ) (A : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m (c • A) = c • B.channelRef m A := by
  dsimp only [AdaptiveCircuit.channelRef]
  rw [← r8s2_list_sum_map_smul]
  congr 1
  refine List.map_congr_left (fun K _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem r8s2_channelRef_gate {S : Set Gate} {n : ℕ}
    (g : GateApp S n) (k : AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.gate g k).channelRef m ρ =
      k.channelRef m (r8_unitConj (embedOp g.gate.mat g.wires) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, r8_unitConj]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun K _ => ?_)
  dsimp only [Function.comp_apply]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * embedOp g.gate.mat g.wires) =
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ embedOp g.gate.mat g.wires) := by
    rw [← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem r8s2_channelRef_measure {S : Set Gate} {n : ℕ}
    (q : Fin n) (k : Bool → AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.measure q k).channelRef m ρ =
      (k false).channelRef m (r8_unitConj (AdaptiveCircuit.proj q false) ρ) +
      (k true).channelRef m (r8_unitConj (AdaptiveCircuit.proj q true) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, r8_unitConj]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q false) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q true) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem r8s2_channelRef_prependCircuit {S : Set Gate} {n : ℕ}
    (c : Circuit S n) (B : AdaptiveCircuit S n) (m : ℕ)
    (σ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (r8_prependCircuit c B).channelRef m σ = B.channelRef m (r8_unitConj c.unitary σ) := by
  induction c generalizing σ with
  | nil => rw [r8_prependCircuit, List.foldr_nil, r8s1_unitary_nil, r8s2_unitConj_one]
  | cons g gs ih =>
      dsimp only [r8_prependCircuit]
      rw [List.foldr_cons]
      change (AdaptiveCircuit.gate g (r8_prependCircuit gs B)).channelRef m σ = _
      rw [r8s2_channelRef_gate, ih, r8s1_unitary_cons, r8s2_unitConj_mul]

theorem r8s2_channelRef_congr_krausList {S₁ S₂ : Set Gate} {n : ℕ}
    (A₁ : AdaptiveCircuit S₁ n) (A₂ : AdaptiveCircuit S₂ n)
    (hk : A₁.krausList = A₂.krausList) (m : ℕ)
    (σ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    A₁.channelRef m σ = A₂.channelRef m σ := by
  dsimp only [AdaptiveCircuit.channelRef]
  rw [hk]

/-! ### `rot`, `r8_rotOnWire`, `CliffordTS` gates, and T-gate distinction -/

theorem r8s2_submatrix1_one :
    ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : y 0 = z 0
  · have hyz : y = z := by funext i; fin_cases i; exact h
    simp [hyz]
  · have hyz : y ≠ z := fun heq => h (congrFun heq 0)
    simp [h, hyz]

theorem r8s2_submatrix1_mul (A B : Matrix Bool Bool ℂ) :
    ((A * B).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
      (A.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
        (B.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [Equiv.funUnique]

theorem r8s2_rot_zero : rot 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]

theorem r8s2_rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  ext a b
  cases a <;> cases b <;> simp [rot, Matrix.mul_apply]
  rw [add_mul, Complex.exp_add]

theorem r8s2_rotOnWire_zero {N : ℕ} (q : Fin N) : r8_rotOnWire 0 q = 1 := by
  unfold r8_rotOnWire
  rw [r8s2_rot_zero]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [r8s2_submatrix1_one, embedOp_one]

theorem r8s2_rotOnWire_add {N : ℕ} (α β : ℝ) (q : Fin N) :
    r8_rotOnWire (α + β) q = r8_rotOnWire α q * r8_rotOnWire β q := by
  unfold r8_rotOnWire
  rw [r8s2_rot_add]
  change embedOp (((rot α * rot β).submatrix (fun b : Qubits 1 => b 0)
      (fun b : Qubits 1 => b 0))) _ =
    embedOp ((rot α).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _ *
      embedOp ((rot β).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _
  rw [r8s2_submatrix1_mul, r8s1_embedOp_mul]

theorem r8s2_hadamard_mem_cliffordTS : Gate.ofMatrix1 hadamard ∈ CliffordTS :=
  Or.inl (by simp [CliffordT])

theorem r8s2_cnot_mem_cliffordTS : Gate.ofMatrix2 cnot ∈ CliffordTS :=
  Or.inl (by simp [CliffordT])

theorem r8s2_sGate_mem_cliffordTS : sGate ∈ CliffordTS :=
  Or.inr rfl

theorem r8s2_tGate_mem_cliffordTS : tGate ∈ CliffordTS :=
  Or.inl (by simp [CliffordT, tGate])

theorem r8s2_hadamard_ne_tGate : Gate.ofMatrix1 hadamard ≠ tGate := by
  intro h
  have hm := congrArg (fun g => g.mat (fun _ => false) (fun _ => true)) h
  simp only [Gate.ofMatrix1, tGate, Matrix.submatrix_apply, hadamard, gateT,
    Matrix.of_apply, Matrix.diagonal_apply] at hm
  norm_num at hm

theorem r8s2_cnot_ne_tGate : Gate.ofMatrix2 cnot ≠ tGate := by
  intro h
  have ha := congrArg Gate.arity h
  simp [Gate.ofMatrix2, tGate, Gate.ofMatrix1] at ha

theorem r8s2_sGate_ne_tGate : sGate ≠ tGate := by
  intro h
  have hm := congrArg (fun g => (g.mat (fun _ => true) (fun _ => true)).re) h
  simp only [sGate, tGate, Gate.ofMatrix1, Matrix.submatrix_apply, rot, gateT,
    Matrix.diagonal_apply, ↓reduceIte] at hm
  have hs : (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).re = 0 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two]
  have ht : (Complex.exp (Complex.I * Real.pi / 4)).re = Real.sqrt 2 / 2 := by
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_four]
  rw [hs, ht] at hm
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

theorem r8s2_rot_pi_div_four_eq_gateT : rot (Real.pi / 2 ^ 2) = gateT := by
  ext a b
  cases a <;> cases b <;> simp [rot, gateT]
  congr 1; ring

theorem r8s2_rot_pi_div_two_eq_sGate : Gate.ofMatrix1 (rot (Real.pi / 2 ^ 1)) = sGate := by
  simp [sGate]

theorem r8s2_rot_pi_div_two_sq : rot (Real.pi / 2) * rot (Real.pi / 2) = pauliZ := by
  rw [← r8s2_rot_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  ext a b
  cases a <;> cases b <;> simp [rot, pauliZ, Complex.exp_pi_mul_I]

private theorem r8s2_hadamard_pauliZ_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> field_simp <;> simp [h2]

/-! ### `CliffordTS` reset circuits, `X` gate, and `stateInjection_step` -/

private theorem r8s2_embedOp_submatrix1 {n : ℕ} (M : Matrix Bool Bool ℂ)
    (w : Fin 1 ↪ Fin n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) w =
      Matrix.of fun y z : Qubits n =>
        if ∀ a : Fin n, a ≠ w 0 → y a = z a then M (y (w 0)) (z (w 0)) else 0 := by
  ext y z
  have hr : ∀ a : Fin n, (a ∉ Set.range w) ↔ a ≠ w 0 := by
    intro a
    constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · rintro h ⟨i, hi⟩; fin_cases i; exact h hi.symm
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  rw [if_congr (forall_congr' fun a => imp_congr_left (hr a)) rfl rfl]

private theorem r8s2_gateApp1_unitary_eq {S : Set Gate} (M : Matrix Bool Bool ℂ)
    (hm : Gate.ofMatrix1 M ∈ S) :
    embedOp (app1 M hm (0 : Fin 1)).gate.mat (app1 M hm (0 : Fin 1)).wires =
      M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
  change embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) = _
  ext y z
  have hrange : ∀ a : Fin 1, a ∈ Set.range
      (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) :=
    fun a => ⟨0, Fin.ext (by simp)⟩
  dsimp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos (fun a ha => absurd (hrange a) ha)]
  rfl

noncomputable def r8s2_xCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r8s2_hadamard_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS 0,
   app1 hadamard r8s2_hadamard_mem_cliffordTS 0]

theorem r8s2_xCirc_size : r8s2_xCirc.size = 4 := by
  simp [r8s2_xCirc, Circuit.size]

theorem r8s2_xCirc_no_tGate : ∀ g ∈ r8s2_xCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r8s2_xCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact r8s2_hadamard_ne_tGate
  · exact r8s2_sGate_ne_tGate
  · exact r8s2_sGate_ne_tGate
  · exact r8s2_hadamard_ne_tGate

private theorem r8s2_xCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r8s2_xCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0 := by
  have hu : r8s2_xCirc.unitary =
      pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r8s2_xCirc, r8s1_unitary_cons, r8s1_unitary_cons, r8s1_unitary_cons, r8s1_unitary_cons,
      r8s1_unitary_nil, one_mul]
    rw [r8s2_gateApp1_unitary_eq hadamard r8s2_hadamard_mem_cliffordTS,
      r8s2_gateApp1_unitary_eq (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS]
    rw [← r8s2_submatrix1_mul, ← r8s2_submatrix1_mul, ← r8s2_submatrix1_mul]
    rw [Matrix.mul_assoc hadamard (rot (Real.pi / 2)) (rot (Real.pi / 2)),
      r8s2_rot_pi_div_two_sq, r8s2_hadamard_pauliZ_hadamard]
  rw [hu, r8s2_embedOp_submatrix1]
  rfl

noncomputable def r8s2_resetWireCirc {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) : AdaptiveCircuit CliffordTS N :=
  .measure q (fun b =>
    match b with
    | false => cont
    | true =>
        r8_prependCircuit
          (r8_liftCircuit (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
            r8s2_xCirc)
          cont)

theorem r8s2_resetWireCirc_maxGates {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) :
    (r8s2_resetWireCirc q cont).maxGates = 4 + cont.maxGates := by
  dsimp [r8s2_resetWireCirc, AdaptiveCircuit.maxGates]
  rw [r8_prependCircuit_maxGates, r8_liftCircuit_size, r8s2_xCirc_size]
  omega

theorem r8s2_resetWireCirc_maxCountIn_tGate {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) :
    (r8s2_resetWireCirc q cont).maxCountIn {tGate} = cont.maxCountIn {tGate} := by
  dsimp [r8s2_resetWireCirc, AdaptiveCircuit.maxCountIn]
  rw [r8_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
    simp only [r8_liftCircuit, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact r8s2_xCirc_no_tGate g₀ hg₀)]
  simp

theorem r8s2_resetWireCirc_channelRef {N m_ref : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r8s2_resetWireCirc q cont).channelRef m_ref σ =
      cont.channelRef m_ref (r8_traceAndSetWire q (basisVec false) σ) := by
  dsimp only [r8s2_resetWireCirc]
  rw [r8s2_channelRef_measure, r8s2_channelRef_prependCircuit, r8s1_liftCircuit_unitary,
    ← r8s2_unitConj_mul]
  change cont.channelRef m_ref (r8_unitConj (AdaptiveCircuit.proj q false) σ) +
      cont.channelRef m_ref
        (r8_unitConj
          (embedOp r8s2_xCirc.unitary ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ *
            AdaptiveCircuit.proj q true) σ) = _
  rw [← r8s1_channelRef_add]
  congr 1
  rw [r8s2_xCirc_unitary_embed]
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [Matrix.add_apply, r8s2_unitConj_apply, r8s2_unitConj_apply]
  simp only [r8_traceAndSetWire, Matrix.of_apply]
  have htermF :
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        AdaptiveCircuit.proj q false y₁ x₁ * σ (r₁, x₁) (r₂, x₂) *
          star (AdaptiveCircuit.proj q false y₂ x₂)) =
      if y₁ q = false ∧ y₂ q = false then
        σ (r₁, r8_setWire q false y₁) (r₂, r8_setWire q false y₂)
      else 0 := by
    have hp : ∀ y x : Qubits N, AdaptiveCircuit.proj q false y x =
        if y = x ∧ y q = false then 1 else 0 := by
      intro y x
      simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply]
      by_cases h : y = x
      · subst h; simp
      · simp [h]
    simp_rw [hp]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [hx₂.symm])]
    have h12 : ∀ (y : Qubits N), y q = false → r8_setWire q false y = y := fun y hy => by
      funext a; by_cases ha : a = q <;> simp [r8_setWire, ha, hy]
    by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false
    · simp only [↓reduceIte, h1, h2, and_self, h12 _ h1, h12 _ h2, one_mul, mul_one, star_one]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hmulX : ∀ y x : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
        AdaptiveCircuit.proj q true) y x =
      if y q = false ∧ x = r8_setWire q true y then 1 else 0 := by
    intro y x
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single x (fun z hz => by simp [hz])]
    by_cases hy : y q = false
    · by_cases hx : x = r8_setWire q true y
      · subst hx
        have hq1 : r8_setWire q true y q = true := r8s2_setWire_self q true y
        have ha : ∀ a : Fin N, a ≠ q → y a = r8_setWire q true y a := fun a ha =>
          (r8s2_setWire_of_ne ha true y).symm
        rw [if_pos ha, if_pos rfl, if_pos hq1, mul_one, hy, hq1]
        simp [pauliX]
      · have hnot : ¬ ((∀ a : Fin N, a ≠ q → y a = x a) ∧ x q = true) := by
          rintro ⟨ha, hxq⟩
          apply hx; funext a
          by_cases haq : a = q
          · subst haq; rw [r8s2_setWire_self, hxq]
          · rw [r8s2_setWire_of_ne haq]; exact (ha a haq).symm
        by_cases hxq : x q = true
        · rw [if_pos rfl, if_pos hxq, mul_one]
          by_cases h1 : ∀ a : Fin N, a ≠ q → y a = x a
          · exact False.elim (hnot ⟨h1, hxq⟩)
          · rw [if_neg h1, if_neg (fun h => hx h.2)]
        · simp [hxq, hy, hx]
    · by_cases hxq : x q = true
      · simp [hy, hxq, pauliX]
      · simp [hy, hxq]
  have htermT :
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        ((Matrix.of fun y z : Qubits N =>
            if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
          AdaptiveCircuit.proj q true) y₁ x₁ *
          σ (r₁, x₁) (r₂, x₂) *
          star (((Matrix.of fun y z : Qubits N =>
            if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
            AdaptiveCircuit.proj q true) y₂ x₂)) =
      if y₁ q = false ∧ y₂ q = false then
        σ (r₁, r8_setWire q true y₁) (r₂, r8_setWire q true y₂)
      else 0 := by
    simp_rw [hmulX]
    rw [Fintype.sum_eq_single (r8_setWire q true y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (r8_setWire q true y₂) (fun x₂ hx₂ => by simp [hx₂])]
    by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false <;> simp [h1, h2]
  rw [htermF, htermT]
  by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false <;>
    simp [h1, h2, basisVec, add_comm]

noncomputable def r8s2_resetFalseCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r8s2_hadamard_mem_cliffordTS 0]

noncomputable def r8s2_resetTrueCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r8s2_hadamard_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS 0]

theorem r8s2_resetFalseCirc_size : r8s2_resetFalseCirc.size = 1 := by
  simp [r8s2_resetFalseCirc, Circuit.size]

theorem r8s2_resetTrueCirc_size : r8s2_resetTrueCirc.size = 3 := by
  simp [r8s2_resetTrueCirc, Circuit.size]

theorem r8s2_resetFalseCirc_no_tGate :
    ∀ g ∈ r8s2_resetFalseCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r8s2_resetFalseCirc, List.mem_singleton] at hg
  subst hg
  exact r8s2_hadamard_ne_tGate

theorem r8s2_resetTrueCirc_no_tGate :
    ∀ g ∈ r8s2_resetTrueCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r8s2_resetTrueCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact r8s2_hadamard_ne_tGate
  · exact r8s2_sGate_ne_tGate
  · exact r8s2_sGate_ne_tGate

private theorem r8s2_resetFalseCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r8s2_resetFalseCirc.unitary
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then hadamard (y q) (z q) else 0 := by
  have hu : r8s2_resetFalseCirc.unitary =
      hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r8s2_resetFalseCirc, r8s1_unitary_cons, r8s1_unitary_nil, one_mul]
    exact r8s2_gateApp1_unitary_eq hadamard r8s2_hadamard_mem_cliffordTS
  rw [hu, r8s2_embedOp_submatrix1]
  rfl

private theorem r8s2_resetTrueCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r8s2_resetTrueCirc.unitary
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then (pauliZ * hadamard) (y q) (z q) else 0 := by
  have hu : r8s2_resetTrueCirc.unitary =
      (pauliZ * hadamard).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r8s2_resetTrueCirc, r8s1_unitary_cons, r8s1_unitary_cons, r8s1_unitary_cons,
      r8s1_unitary_nil, one_mul]
    rw [r8s2_gateApp1_unitary_eq hadamard r8s2_hadamard_mem_cliffordTS,
      r8s2_gateApp1_unitary_eq (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS]
    rw [← r8s2_submatrix1_mul, ← r8s2_submatrix1_mul, r8s2_rot_pi_div_two_sq]
  rw [hu, r8s2_embedOp_submatrix1]
  rfl

private def r8s2_cnotFun {n : ℕ} (a t : Fin n) (x : Qubits n) : Qubits n :=
  fun k => if k = t then xor (x t) (x a) else x k

private theorem r8s2_embedOp_cnotApp_apply {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) (z x : Qubits n) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires z x =
      if z = r8s2_cnotFun a t x then 1 else 0 := by
  change (if ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
    then (if z a = x a ∧ z t = xor (x t) (x a) then (1 : ℂ) else 0) else 0) =
    if z = r8s2_cnotFun a t x then 1 else 0
  have hc : (∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k) ∧
      (z a = x a ∧ z t = xor (x t) (x a)) ↔ z = r8s2_cnotFun a t x := by
    constructor
    · rintro ⟨hk, ha, ht⟩
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [r8s2_cnotFun, ht]
      · by_cases hka : k = a
        · subst hka; simp [r8s2_cnotFun, hat, ha]
        · have hnot : k ∉ Set.range ![a, t] := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkt hi.symm
          simp [r8s2_cnotFun, hkt, hk k hnot]
    · intro hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkt : k ≠ t := fun h => hk ⟨1, by simp [h]⟩
        simp [r8s2_cnotFun, hkt]
      · simp [r8s2_cnotFun, hat]
      · simp [r8s2_cnotFun]
  by_cases h1 : ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
  · rw [if_pos h1]
    by_cases h2 : z a = x a ∧ z t = xor (x t) (x a)
    · rw [if_pos h2, if_pos (hc.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hc.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hc.2 h3).1)]

private theorem r8s2_stateInjection_kraus_apply {N : ℕ} (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank)
    (b : Bool) (M : Matrix Bool Bool ℂ) (y x : Qubits N) :
    ((Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
      AdaptiveCircuit.proj w_bank b *
      embedOp (cnotApp r8s2_cnot_mem_cliffordTS w_targ w_bank hne).gate.mat
        (cnotApp r8s2_cnot_mem_cliffordTS w_targ w_bank hne).wires) y x =
      if x = r8_setWire w_bank (xor b (y w_targ)) y then M (y w_bank) b else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
        AdaptiveCircuit.proj w_bank b) y z =
        if (∀ a : Fin N, a ≠ w_bank → y a = z a) ∧ z w_bank = b then M (y w_bank) b else 0 := by
    intro z
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single z (fun z' hz' => by simp [hz'])]
    by_cases hzw : z w_bank = b
    · simp [hzw]
    · simp [hzw]
  simp_rw [h1, r8s2_embedOp_cnotApp_apply]
  rw [Fintype.sum_eq_single (r8s2_cnotFun w_targ w_bank x) (fun z hz => by simp [hz])]
  simp only [↓reduceIte, mul_one]
  have heq : ((∀ a : Fin N, a ≠ w_bank → y a = r8s2_cnotFun w_targ w_bank x a) ∧
      r8s2_cnotFun w_targ w_bank x w_bank = b) ↔
      x = r8_setWire w_bank (xor b (y w_targ)) y := by
    constructor
    · rintro ⟨ha, hb⟩
      funext a
      by_cases hab : a = w_bank
      · subst hab
        simp only [r8s2_cnotFun, ↓reduceIte] at hb
        have hwt : y w_targ = x w_targ := by simpa [r8s2_cnotFun, hne] using ha w_targ hne
        rw [r8s2_setWire_self, ← hb, hwt]
        cases hx1 : x a <;> cases hx2 : x w_targ <;> simp
      · rw [r8s2_setWire_of_ne hab]
        have := ha a hab
        simpa [r8s2_cnotFun, hab] using this.symm
    · intro hx
      subst hx
      refine ⟨?_, ?_⟩
      · intro a ha
        simp [r8s2_cnotFun, ha, r8s2_setWire_of_ne ha]
      · simp only [r8s2_cnotFun, ↓reduceIte, r8s2_setWire_self, r8s2_setWire_of_ne hne]
        cases b <;> cases y w_targ <;> decide
  by_cases hcond : (∀ a : Fin N, a ≠ w_bank → y a = r8s2_cnotFun w_targ w_bank x a) ∧
      r8s2_cnotFun w_targ w_bank x w_bank = b
  · rw [if_pos hcond, if_pos (heq.1 hcond)]
  · rw [if_neg hcond, if_neg (fun h => hcond (heq.2 h))]

private theorem r8s2_hadamard_col_false (a : Bool) :
    hadamard a false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [hadamard]

private theorem r8s2_pauliZ_hadamard_col_true (a : Bool) :
    (pauliZ * hadamard) a true = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [pauliZ, hadamard, Matrix.mul_apply]

private theorem r8s2_rotOnWire_apply {N : ℕ} (θ : ℝ) (q : Fin N) (y x : Qubits N) :
    r8_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
  change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
  rw [r8s2_embedOp_submatrix1, Matrix.of_apply]
  have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  rw [hq0]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx]
    split_ifs with h1
    · have hq : y q ≠ x q := fun hq => by
        apply hyx; funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      simp [rot, Matrix.diagonal_apply]
      intro h; exact absurd h hq
    · rfl

theorem r8s2_stateInjection_step :
    ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r8_HasPureWire w_bank (resourceVec θ) σ →
      let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
      let g_cnot := cnotApp r8s2_cnot_mem_cliffordTS w_targ w_bank hne
      let σ_cnot := r8_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
      let P (b : Bool) := AdaptiveCircuit.proj w_bank b
      r8_unitConj (embedOp r8s2_resetFalseCirc.unitary w1_bank)
          (r8_unitConj (P false) σ_cnot) =
        ((1 / 2 : ℝ) : ℂ) •
          r8_unitConj (r8_rotOnWire θ w_targ)
            (r8_traceAndSetWire w_bank plusVec σ) ∧
      r8_unitConj (embedOp r8s2_resetTrueCirc.unitary w1_bank)
          (r8_unitConj (P true) σ_cnot) =
        ((1 / 2 : ℝ) : ℂ) •
          r8_unitConj (r8_rotOnWire (-θ) w_targ)
            (r8_traceAndSetWire w_bank plusVec σ) := by
  intro N m_ref w_targ w_bank hne θ σ h_pure
  dsimp only
  rw [← r8s2_unitConj_mul, ← r8s2_unitConj_mul, ← r8s2_unitConj_mul, ← r8s2_unitConj_mul]
  rw [r8s2_resetFalseCirc_unitary_embed, r8s2_resetTrueCirc_unitary_embed]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne0]
    rw [hsq]
    norm_num
  constructor
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [r8s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, r8s2_unitConj_apply]
    simp_rw [r8s2_stateInjection_kraus_apply w_targ w_bank hne false hadamard]
    rw [Fintype.sum_eq_single (r8_setWire w_bank (y₁ w_targ) y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (r8_setWire w_bank (y₂ w_targ) y₂) (fun x₂ hx₂ => by simp [hx₂])]
    simp only [Bool.false_xor, ↓reduceIte, r8s2_hadamard_col_false]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r8s2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r8s2_rotOnWire_apply, hx₂.symm])]
    simp only [r8s2_rotOnWire_apply, ↓reduceIte, r8_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_idem, r8s2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro a
      cases a <;> simp [r8s2_resourceVec_false, r8s2_resourceVec_true, rot]
      ring
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hs := congrArg star (hrv (y₂ w_targ))
      simp only [star_mul'] at hs
      have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [Complex.conj_ofReal]
      rw [hstar_half] at hs
      rw [mul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ _, hs]
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            resourceVec θ (y₁ w_targ) * star (resourceVec θ (y₂ w_targ))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            (resourceVec θ (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ))) := by
              rw [hstar_half]; ring
      _ = (∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot θ (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot θ (y₂ w_targ) (y₂ w_targ))) := by
              rw [← h2_inv, hstar_half]; ring
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [r8s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, r8s2_unitConj_apply]
    simp_rw [r8s2_stateInjection_kraus_apply w_targ w_bank hne true (pauliZ * hadamard)]
    rw [Fintype.sum_eq_single (r8_setWire w_bank (xor true (y₁ w_targ)) y₁)
      (fun x₁ hx₁ => by simp only [Bool.true_xor] at hx₁ ⊢; simp [hx₁])]
    rw [Fintype.sum_eq_single (r8_setWire w_bank (xor true (y₂ w_targ)) y₂)
      (fun x₂ hx₂ => by simp only [Bool.true_xor] at hx₂ ⊢; simp [hx₂])]
    simp only [↓reduceIte, r8s2_pauliZ_hadamard_col_true]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r8s2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r8s2_rotOnWire_apply, hx₂.symm])]
    simp only [r8s2_rotOnWire_apply, ↓reduceIte, r8_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_idem, r8s2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ (xor true a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      intro a
      cases a <;> simp [r8s2_resourceVec_false, r8s2_resourceVec_true, rot]
      · ring
      · rw [Complex.exp_neg]
        have hne_exp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hne_exp]
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ := congrArg star (hrv (y₂ w_targ))
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    have hexp_star : Complex.exp ((θ : ℂ) * Complex.I) *
        star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      change Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            resourceVec θ (xor true (y₁ w_targ)) * star (resourceVec θ (xor true (y₂ w_targ)))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            (resourceVec θ (xor true (y₁ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (resourceVec θ (xor true (y₂ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              simp only [star_mul', hstar_half]; ring
      _ = (Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I))) *
            (∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₂ w_targ) (y₂ w_targ) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
              simp only [star_mul']
              ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot (-θ) (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, r8_setWire w_bank b y₁) (r₂, r8_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot (-θ) (y₂ w_targ) (y₂ w_targ))) := by
              rw [hexp_star, one_mul, ← h2_inv]
              simp only [star_mul', hstar_half]
              ring

/-! ### `phaseHalving` action on embedded 4-wires -/

private noncomputable def r8s2_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k) :
    Qubits N :=
  fun a => if h : ∃ i : Fin k, w i = a then z (Classical.choose h) else y a

private theorem r8s2_patchWires_apply_w {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k)
    (i : Fin k) : r8s2_patchWires w y z (w i) = z i := by
  have h : ∃ i' : Fin k, w i' = w i := ⟨i, rfl⟩
  simp only [r8s2_patchWires, h, ↓reduceDIte]
  exact congrArg z (w.injective (Classical.choose_spec h))

private theorem r8s2_patchWires_apply_not_mem {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) {a : Fin N} (ha : a ∉ Set.range w) :
    r8s2_patchWires w y z a = y a := by
  have hnot : ¬ ∃ i : Fin k, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
  simp [r8s2_patchWires, hnot]

private theorem r8s2_setWire_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) (i : Fin k) (b : Bool) :
    r8_setWire (w i) b (r8s2_patchWires w y z) = r8s2_patchWires w y (r8_setWire i b z) := by
  funext a
  by_cases ha : a ∈ Set.range w
  · rcases ha with ⟨j, rfl⟩
    by_cases hij : j = i
    · subst hij; simp [r8s2_setWire_self, r8s2_patchWires_apply_w]
    · have hne : w j ≠ w i := fun h => hij (w.injective h)
      simp [r8s2_setWire_of_ne hne, r8s2_patchWires_apply_w, r8s2_setWire_of_ne hij]
  · have hne : a ≠ w i := fun h => ha ⟨i, h.symm⟩
    simp [r8s2_setWire_of_ne hne, r8s2_patchWires_apply_not_mem w y _ ha]

private theorem r8s2_sum_embedOp_mul {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (y : Qubits N) (f : Qubits N → ℂ) :
    (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ z : Qubits k, M (y ∘ w) z * f (r8s2_patchWires w y z) := by
  have hfilt : (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ x ∈ Finset.univ.filter (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        M (y ∘ w) (x ∘ w) * f x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Qubits N => ¬ ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        embedOp M w y x * f x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [embedOp, Matrix.of_apply]
      rw [if_neg hx, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only [embedOp, Matrix.of_apply]
    rw [if_pos hx]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ => x ∘ w)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext a
      by_cases ha : a ∈ Set.range w
      · rcases ha with ⟨i, rfl⟩; exact congrFun h i
      · exact (hx₁ a ha).symm.trans (hx₂ a ha))
    (fun z _ => by
      refine ⟨r8s2_patchWires w y z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        exact (r8s2_patchWires_apply_not_mem w y z ha).symm
      · funext i
        exact r8s2_patchWires_apply_w w y z i)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpx : r8s2_patchWires w y (x ∘ w) = x := by
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact r8s2_patchWires_apply_w w y (x ∘ w) i
        · rw [r8s2_patchWires_apply_not_mem w y _ ha, hx a ha]
      rw [hpx])

private theorem r8s2_vec4_rot_basisVec_apply (θ : ℝ) (b₁ c : Bool) :
    (rot θ).mulVec (basisVec b₁) c = rot θ c c * basisVec b₁ c := by
  cases b₁ <;> cases c <;> simp [rot, basisVec, Matrix.mulVec, dotProduct]

private theorem r8s2_sum_factor_2 {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (S : κ₁ → κ₂ → ℂ) (A : ι₁ → κ₁ → ℂ) (B : ι₂ → κ₂ → ℂ) :
    (∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂)) =
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂) := by
  symm
  calc
    (∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂))
      = ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ x : ι₁, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
          rw [star_sum, Finset.mul_sum]
          have hswap : (∑ i : ι₂, (S k₁ k₂ * ∑ x : ι₁, A x k₁) * star (B i k₂)) =
              ∑ i : ι₂, ∑ x : ι₁, S k₁ k₂ * A x k₁ * star (B i k₂) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hswap, Finset.sum_comm]
    _ = ∑ k₁ : κ₁, ∑ x : ι₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm)
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) :=
          Finset.sum_comm
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ y : ι₂, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm))
    _ = ∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)

theorem r8s2_phaseHalving_on_embed4 (N m_ref : ℕ) (w : Fin 4 ↪ Fin N) (θ : ℝ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (h0 : r8_HasPureWire (w 0) (resourceVec θ) σ)
    (h2 : r8_HasPureWire (w 2) plusVec σ)
    (h3 : r8_HasPureWire (w 3) (basisVec false) σ) :
    r8_unitConj (embedOp (phaseHalving θ).unitary w) σ =
      r8_unitConj (r8_rotOnWire θ (w 1))
        (r8_traceAndSetWire (w 2) (resourceVec θ) σ) := by
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [r8s2_unitConj_apply, r8s2_unitConj_apply]
  let U := (phaseHalving θ).unitary
  have hlhs_z : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, r8s2_patchWires w y₁ z₁) (r₂, r8s2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂) := by
    have hinner : ∀ x₁ : Qubits N,
        (∑ x₂ : Qubits N, embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
        embedOp U w y₁ x₁ *
          star (∑ x₂ : Qubits N, embedOp U w y₂ x₂ * star (σ (r₁, x₁) (r₂, x₂))) := by
      intro x₁
      simp only [star_sum, star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₂ _ => by ring)
    simp_rw [hinner, r8s2_sum_embedOp_mul]
    refine Finset.sum_congr rfl (fun z₁ _ => ?_)
    simp only [star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z₂ _ => by ring)
  rw [hlhs_z]
  let S_σ : Bool → Bool → ℂ := fun b₁ b₁' =>
    ∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      σ (r₁, r8s2_patchWires w y₁ ![b₀, b₁, b₂, b₃])
        (r₂, r8s2_patchWires w y₂ ![b₀, b₁', b₂, b₃])
  have hσ_expand : ∀ (z₁ z₂ : Qubits 4),
      σ (r₁, r8s2_patchWires w y₁ z₁) (r₂, r8s2_patchWires w y₂ z₂) =
        S_σ (z₁ 1) (z₂ 1) *
          (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3)) *
          star (resourceVec θ (z₂ 0) * plusVec (z₂ 2) * basisVec false (z₂ 3)) := by
    intro z₁ z₂
    have step0 := congrFun (congrFun h0 (r₁, r8s2_patchWires w y₁ z₁)) (r₂, r8s2_patchWires w y₂ z₂)
    simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_patchWires,
      r8s2_patchWires_apply_w] at step0
    rw [← step0]
    have step2 : ∀ b₀ : Bool,
        σ (r₁, r8s2_patchWires w y₁ (r8_setWire 0 b₀ z₁))
          (r₂, r8s2_patchWires w y₂ (r8_setWire 0 b₀ z₂)) =
        (∑ b₂ : Bool,
          σ (r₁, r8s2_patchWires w y₁ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₁)))
            (r₂, r8s2_patchWires w y₂ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₂)))) *
          plusVec (z₁ 2) * star (plusVec (z₂ 2)) := by
      intro b₀
      have s := congrFun (congrFun h2 (r₁, r8s2_patchWires w y₁ (r8_setWire 0 b₀ z₁)))
        (r₂, r8s2_patchWires w y₂ (r8_setWire 0 b₀ z₂))
      simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_patchWires,
        r8s2_patchWires_apply_w, r8s2_setWire_of_ne (by decide : (2 : Fin 4) ≠ 0)] at s
      exact s.symm
    have step3 : ∀ b₀ b₂ : Bool,
        σ (r₁, r8s2_patchWires w y₁ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₁)))
          (r₂, r8s2_patchWires w y₂ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₂))) =
        (∑ b₃ : Bool,
          σ (r₁, r8s2_patchWires w y₁ ![b₀, z₁ 1, b₂, b₃])
            (r₂, r8s2_patchWires w y₂ ![b₀, z₂ 1, b₂, b₃])) *
          basisVec false (z₁ 3) * star (basisVec false (z₂ 3)) := by
      intro b₀ b₂
      have s := congrFun (congrFun h3 (r₁, r8s2_patchWires w y₁ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₁))))
        (r₂, r8s2_patchWires w y₂ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z₂)))
      simp only [r8_traceAndSetWire, Matrix.of_apply, r8s2_setWire_patchWires,
        r8s2_patchWires_apply_w, r8s2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 2),
        r8s2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 0)] at s
      have hvec : ∀ (z : Qubits 4) (b₃ : Bool),
          r8_setWire 3 b₃ (r8_setWire 2 b₂ (r8_setWire 0 b₀ z)) = ![b₀, z 1, b₂, b₃] := by
        intro z b₃
        funext i
        fin_cases i <;> simp [r8s2_setWire_self, r8s2_setWire_of_ne]
      simp_rw [hvec] at s
      exact s.symm
    simp_rw [step2, step3]
    dsimp only [S_σ]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ =>
      Finset.sum_congr rfl (fun b₂ _ =>
        Finset.sum_congr rfl (fun b₃ _ => by simp only [star_mul']; ring)))
  have hlhs_expand :
      (∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, r8s2_patchWires w y₁ z₁) (r₂, r8s2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4, ∑ b₁ : Bool, ∑ b₁' : Bool,
        S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
    refine Finset.sum_congr rfl (fun z₁ _ => Finset.sum_congr rfl (fun z₂ _ => ?_))
    rw [hσ_expand z₁ z₂]
    have h1 : ∀ b₁' : Bool,
        (∑ b₁ : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) =
        S_σ (z₁ 1) b₁' *
          (U (y₁ ∘ w) z₁ * (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3))) := by
      intro b₁'
      rw [Fintype.sum_bool]
      cases hz : z₁ 1
      · simp [vec4, basisVec, hz]
      · simp [vec4, basisVec, hz]
    have h2' :
        (∑ b₁ : Bool, ∑ b₁' : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂)) =
        ∑ b₁' : Bool,
          (∑ b₁ : Bool, S_σ b₁ b₁' *
            (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) *
            star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b₁' _ => (Finset.sum_mul _ _ _).symm)
    rw [h2']
    simp_rw [h1]
    rw [Fintype.sum_bool]
    cases hz : z₂ 1
    · simp only [vec4, basisVec, hz, Bool.false_eq_true, ↓reduceIte,
        mul_zero, zero_mul, star_zero, zero_add, mul_one, star_mul']
      ring
    · simp only [vec4, basisVec, hz, Bool.true_eq_false, ↓reduceIte,
        mul_zero, zero_mul, star_zero, add_zero, mul_one, star_mul']
      ring
  rw [hlhs_expand, r8s2_sum_factor_2]
  have hprop : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₁ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₁ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₁ ∘ w)
  have hprop2 : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₂ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₂ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₂ ∘ w)
  simp_rw [hprop, hprop2]
  rw [Fintype.sum_eq_single (y₁ (w 1)) (fun b₁ hb₁ => by
    simp [vec4, r8s2_vec4_rot_basisVec_apply, basisVec, hb₁.symm])]
  rw [Fintype.sum_eq_single (y₂ (w 1)) (fun b₁' hb₁' => by
    simp [vec4, r8s2_vec4_rot_basisVec_apply, basisVec, hb₁'.symm])]
  simp only [vec4, Function.comp_apply, r8s2_vec4_rot_basisVec_apply, basisVec, ↓reduceIte, mul_one]
  rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r8s2_rotOnWire_apply, hx₁.symm])]
  rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r8s2_rotOnWire_apply, hx₂.symm])]
  simp only [r8s2_rotOnWire_apply, ↓reduceIte, r8_traceAndSetWire, Matrix.of_apply]
  have hrhs_expand : ∀ b₂ : Bool,
      σ (r₁, r8_setWire (w 2) b₂ y₁) (r₂, r8_setWire (w 2) b₂ y₂) =
        (∑ b₀ : Bool, ∑ b₃ : Bool,
          σ (r₁, r8s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, r8s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          (resourceVec θ (y₁ (w 0)) * basisVec false (y₁ (w 3))) *
          star (resourceVec θ (y₂ (w 0)) * basisVec false (y₂ (w 3))) := by
    intro b₂
    have step0 := congrFun (congrFun h0 (r₁, r8_setWire (w 2) b₂ y₁)) (r₂, r8_setWire (w 2) b₂ y₂)
    simp only [r8_traceAndSetWire, Matrix.of_apply,
      r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 2))] at step0
    rw [← step0]
    have step3 : ∀ b₀ : Bool,
        σ (r₁, r8_setWire (w 0) b₀ (r8_setWire (w 2) b₂ y₁))
          (r₂, r8_setWire (w 0) b₀ (r8_setWire (w 2) b₂ y₂)) =
        (∑ b₃ : Bool,
          σ (r₁, r8s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, r8s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          basisVec false (y₁ (w 3)) * star (basisVec false (y₂ (w 3))) := by
      intro b₀
      have s := congrFun (congrFun h3 (r₁, r8_setWire (w 0) b₀ (r8_setWire (w 2) b₂ y₁)))
        (r₂, r8_setWire (w 0) b₀ (r8_setWire (w 2) b₂ y₂))
      simp only [r8_traceAndSetWire, Matrix.of_apply,
        r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 0)),
        r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 2))] at s
      have hpatch : ∀ (y : Qubits N) (b₃ : Bool),
          r8_setWire (w 3) b₃ (r8_setWire (w 0) b₀ (r8_setWire (w 2) b₂ y)) =
            r8s2_patchWires w y ![b₀, y (w 1), b₂, b₃] := by
        intro y b₃
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩
          rw [r8s2_patchWires_apply_w]
          fin_cases i
          · simp [r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 3)),
              r8s2_setWire_self]
          · simp [r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 3)),
              r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 0)),
              r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 2))]
          · simp [r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 3)),
              r8s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 0)),
              r8s2_setWire_self]
          · simp [r8s2_setWire_self]
        · have hne3 : a ≠ w 3 := fun h => ha ⟨3, h.symm⟩
          have hne0 : a ≠ w 0 := fun h => ha ⟨0, h.symm⟩
          have hne2 : a ≠ w 2 := fun h => ha ⟨2, h.symm⟩
          rw [r8s2_patchWires_apply_not_mem w y _ ha, r8s2_setWire_of_ne hne3,
            r8s2_setWire_of_ne hne0, r8s2_setWire_of_ne hne2]
      simp_rw [hpatch] at s
      exact s.symm
    simp_rw [step3]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₃ _ => by
      simp only [star_mul']; ring))
  simp_rw [hrhs_expand]
  have hswap_sum :
      S_σ (y₁ (w 1)) (y₂ (w 1)) =
      ∑ b₂ : Bool, ∑ b₀ : Bool, ∑ b₃ : Bool,
        σ (r₁, r8s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
          (r₂, r8s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃]) :=
    Finset.sum_comm
  rw [hswap_sum]
  simp only [star_mul', ← Finset.sum_mul, basisVec]
  ring


theorem r8s2_rot_two_pi_int (z : ℤ) : rot (2 * Real.pi * (z : ℝ)) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]
  rw [show (2 * (Real.pi : ℂ) * (z : ℂ)) * Complex.I =
      (z : ℂ) * (2 * Real.pi * Complex.I) by ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem r8s2_rotOnWire_two_pi_int {N : ℕ} (z : ℤ) (q : Fin N) :
    r8_rotOnWire (2 * Real.pi * (z : ℝ)) q = 1 := by
  unfold r8_rotOnWire
  rw [r8s2_rot_two_pi_int]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [r8s2_submatrix1_one, embedOp_one]

theorem r8s2_rot_eq_of_sub_two_pi_int {α β : ℝ} (z : ℤ)
    (h : α = β + 2 * Real.pi * (z : ℝ)) : rot α = rot β := by
  rw [h, r8s2_rot_add, r8s2_rot_two_pi_int, Matrix.mul_one]

theorem r8s2_rotOnWire_eq_of_sub_two_pi_int {N : ℕ} {α β : ℝ} (z : ℤ) (q : Fin N)
    (h : α = β + 2 * Real.pi * (z : ℝ)) : r8_rotOnWire α q = r8_rotOnWire β q := by
  rw [h, r8s2_rotOnWire_add, r8s2_rotOnWire_two_pi_int, Matrix.mul_one]

theorem r8s2_hasPureWire_productAncVec_left {n L M m_ref : ℕ} (α : Fin L → ℝ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (i : Fin L) :
    r8_HasPureWire (Fin.natAdd n (Fin.castAdd M i)) (resourceVec (α i))
      (r8_tensorAncVec (r8_productAncVec α) ρ) := by
  let rest : Qubits (L + M) → ℂ := fun z =>
    (∏ i' ∈ Finset.univ.erase i, resourceVec (α i') (z (Fin.castAdd M i'))) *
      (∏ j : Fin M, basisVec false (z (Fin.natAdd L j)))
  refine r8s2_hasPureWire_tensorAncVec_of_factor (Fin.castAdd M i) (resourceVec (α i))
    (r8s2_norm_sq_resourceVec (α i)) (r8_productAncVec α) rest ?_ ?_ ρ
  · intro z
    dsimp only [r8_productAncVec, rest]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => resourceVec (α i') (z (Fin.castAdd M i')))
      (Finset.mem_univ i)]
    ring
  · intro b z
    dsimp only [rest]
    congr 1
    · refine Finset.prod_congr rfl fun i' hi' => ?_
      have hne : Fin.castAdd M i' ≠ Fin.castAdd M i := by
        intro h
        apply (Finset.mem_erase.1 hi').1
        exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [r8s2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hne : Fin.natAdd L j ≠ Fin.castAdd M i := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [r8s2_setWire_of_ne hne]

theorem r8s2_hasPureWire_productAncVec_right {n L M m_ref : ℕ} (α : Fin L → ℝ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (j : Fin M) :
    r8_HasPureWire (Fin.natAdd n (Fin.natAdd L j)) (basisVec false)
      (r8_tensorAncVec (r8_productAncVec α) ρ) := by
  let rest : Qubits (L + M) → ℂ := fun z =>
    (∏ i : Fin L, resourceVec (α i) (z (Fin.castAdd M i))) *
      (∏ j' ∈ Finset.univ.erase j, basisVec false (z (Fin.natAdd L j')))
  refine r8s2_hasPureWire_tensorAncVec_of_factor (Fin.natAdd L j) (basisVec false)
    (r8s2_norm_sq_basisVec false) (r8_productAncVec α) rest ?_ ?_ ρ
  · intro z
    dsimp only [r8_productAncVec, rest]
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => basisVec false (z (Fin.natAdd L j')))
      (Finset.mem_univ j)]
    ring
  · intro b z
    dsimp only [rest]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hne : Fin.castAdd M i ≠ Fin.natAdd L j := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [r8s2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun j' hj' => ?_
      have hne : Fin.natAdd L j' ≠ Fin.natAdd L j := by
        intro h
        apply (Finset.mem_erase.1 hj').1
        exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [r8s2_setWire_of_ne hne]

noncomputable def r8_applyS {N : ℕ} (k : ℕ) (w : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) : AdaptiveCircuit CliffordTS N :=
  match k with
  | 0 => cont
  | k' + 1 =>
      .gate (app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS w) (r8_applyS k' w cont)

open Classical in
theorem r8_applyS_maxCountIn_tGate {N : ℕ} :
    ∀ (k : ℕ) (w : Fin N) (cont : AdaptiveCircuit CliffordTS N),
      (r8_applyS k w cont).maxCountIn {tGate} = cont.maxCountIn {tGate}
  | 0, _, _ => rfl
  | k' + 1, w, cont => by
      simp only [r8_applyS, AdaptiveCircuit.maxCountIn]
      rw [if_neg (by simpa [app1, sGate] using r8s2_sGate_ne_tGate), zero_add,
        r8_applyS_maxCountIn_tGate k' w cont]

theorem r8_applyS_channelRef {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin N) (cont : AdaptiveCircuit CliffordTS N)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r8_applyS k w cont).channelRef m_ref σ =
        cont.channelRef m_ref (r8_unitConj (r8_rotOnWire ((k : ℝ) * (Real.pi / 2)) w) σ)
  | 0, w, cont, σ => by
      simp only [r8_applyS, Nat.cast_zero, zero_mul, r8s2_rotOnWire_zero, r8s2_unitConj_one]
  | k' + 1, w, cont, σ => by
      dsimp only [r8_applyS]
      rw [r8s2_channelRef_gate, r8_applyS_channelRef k' w cont, ← r8s2_unitConj_mul]
      have hgate : embedOp (app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS w).gate.mat
          (app1 (rot (Real.pi / 2)) r8s2_sGate_mem_cliffordTS w).wires =
          r8_rotOnWire (Real.pi / 2) w := rfl
      rw [hgate, ← r8s2_rotOnWire_add]
      have hmul : (k' : ℝ) * (Real.pi / 2) + Real.pi / 2 = ((k' + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
        push_cast; ring
      rw [hmul]

private lemma r8s2_hasPureWire_basisFalse_entry {N m_ref : ℕ} (w : Fin N)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hpure : r8_HasPureWire w (basisVec false) σ)
    {r₁ r₂ : Fin m_ref} {x₁ x₂ : Qubits N}
    (hx : x₁ w ≠ false ∨ x₂ w ≠ false) :
    σ (r₁, x₁) (r₂, x₂) = 0 := by
  have h := congrFun (congrFun hpure (r₁, x₁)) (r₂, x₂)
  simp only [r8_traceAndSetWire, Matrix.of_apply] at h
  rcases hx with h1 | h2
  · rw [← h]; simp [basisVec, h1]
  · rw [← h]; simp [basisVec, h2]

private lemma r8s2_coin_branch_false {N m_ref : ℕ} (w : Fin N)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hpure : r8_HasPureWire w (basisVec false) σ) :
    r8_unitConj (AdaptiveCircuit.proj w false)
      (r8_unitConj (embedOp (app1 hadamard r8s2_hadamard_mem_cliffordTS w).gate.mat
        (app1 hadamard r8s2_hadamard_mem_cliffordTS w).wires) σ) =
      ((1 / 2 : ℝ) : ℂ) • σ := by
  rw [← r8s2_unitConj_mul]
  have hH : embedOp (app1 hadamard r8s2_hadamard_mem_cliffordTS w).gate.mat
      (app1 hadamard r8s2_hadamard_mem_cliffordTS w).wires =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w → y a = z a then hadamard (y w) (z w) else 0 := by
    change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      (⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) = _
    rw [r8s2_embedOp_submatrix1]
    rfl
  rw [hH]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have hstar : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    rw [hstar]
    field_simp [hne0]
    rw [hsq]; norm_num
  have hM : ∀ y x : Qubits N,
      (AdaptiveCircuit.proj w false *
        Matrix.of (fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w → y a = z a then hadamard (y w) (z w) else 0)) y x =
        if y w = false ∧ ∀ a : Fin N, a ≠ w → y a = x a then hadamard false (x w) else 0 := by
    intro y x
    rw [Matrix.mul_apply, Fintype.sum_eq_single y (fun z hz => by
      simp [AdaptiveCircuit.proj, hz.symm])]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply, ↓reduceIte]
    by_cases hy : y w = false <;> by_cases ha : ∀ a : Fin N, a ≠ w → y a = x a <;> simp [hy, ha]
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [r8s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hM]
  by_cases hy : y₁ w = false ∧ y₂ w = false
  · rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by
      by_cases hx1w : x₁ w = false
      · have hne : ¬ (y₁ w = false ∧ ∀ a : Fin N, a ≠ w → y₁ a = x₁ a) := by
          rintro ⟨_, ha⟩
          apply hx₁; funext a
          by_cases haw : a = w
          · subst haw; exact hx1w.trans hy.1.symm
          · exact (ha a haw).symm
        simp [hne]
      · have hs0 : ∀ x₂ : Qubits N, σ (r₁, x₁) (r₂, x₂) = 0 := fun x₂ =>
          r8s2_hasPureWire_basisFalse_entry w hpure (Or.inl hx1w)
        simp [hs0])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by
      by_cases hx2w : x₂ w = false
      · have hne : ¬ (y₂ w = false ∧ ∀ a : Fin N, a ≠ w → y₂ a = x₂ a) := by
          rintro ⟨_, ha⟩
          apply hx₂; funext a
          by_cases haw : a = w
          · subst haw; exact hx2w.trans hy.2.symm
          · exact (ha a haw).symm
        simp [hne]
      · have hs0 : σ (r₁, y₁) (r₂, x₂) = 0 :=
          r8s2_hasPureWire_basisFalse_entry w hpure (Or.inr hx2w)
        simp [hs0])]
    simp only [hy.1, hy.2, true_and, implies_true, ↓reduceIte, r8s2_hadamard_col_false]
    rw [mul_assoc, mul_comm (σ (r₁, y₁) (r₂, y₂)) _, ← mul_assoc, h2_inv]
  · have hy_or : y₁ w ≠ false ∨ y₂ w ≠ false := by
      by_contra h; push Not at h; exact hy h
    have hRHS : σ (r₁, y₁) (r₂, y₂) = 0 :=
      r8s2_hasPureWire_basisFalse_entry w hpure hy_or
    rw [hRHS, mul_zero]
    rcases hy_or with hy1 | hy2
    · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      simp [hy1]
    · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      simp [hy2]

private lemma r8s2_coin_branch_true {N m_ref : ℕ} (w : Fin N)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hpure : r8_HasPureWire w (basisVec false) σ) :
    r8_unitConj (embedOp r8s2_xCirc.unitary
        (⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N))
      (r8_unitConj (AdaptiveCircuit.proj w true)
        (r8_unitConj (embedOp (app1 hadamard r8s2_hadamard_mem_cliffordTS w).gate.mat
          (app1 hadamard r8s2_hadamard_mem_cliffordTS w).wires) σ)) =
      ((1 / 2 : ℝ) : ℂ) • σ := by
  rw [← r8s2_unitConj_mul, ← r8s2_unitConj_mul, r8s2_xCirc_unitary_embed]
  have hH : embedOp (app1 hadamard r8s2_hadamard_mem_cliffordTS w).gate.mat
      (app1 hadamard r8s2_hadamard_mem_cliffordTS w).wires =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w → y a = z a then hadamard (y w) (z w) else 0 := by
    change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      (⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) = _
    rw [r8s2_embedOp_submatrix1]
    rfl
  rw [hH]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have hstar : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    rw [hstar]
    field_simp [hne0]
    rw [hsq]; norm_num
  have hXP : ∀ y z : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w → y a = z a then pauliX (y w) (z w) else 0) *
        AdaptiveCircuit.proj w true) y z =
        if y w = false ∧ z = r8_setWire w true y then 1 else 0 := by
    intro y z
    rw [Matrix.mul_apply, Fintype.sum_eq_single z (fun z' hz' => by
      simp [AdaptiveCircuit.proj, hz'])]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    by_cases hy : y w = false
    · by_cases hz : z = r8_setWire w true y
      · subst hz
        have ha : ∀ a : Fin N, a ≠ w → y a = r8_setWire w true y a := fun a ha =>
          (r8s2_setWire_of_ne ha true y).symm
        rw [if_pos ha]
        simp [hy, r8s2_setWire_self, pauliX]
      · by_cases hzw : z w = true
        · have hnot : ¬ ∀ a : Fin N, a ≠ w → y a = z a := by
            intro ha; apply hz; funext a
            by_cases haw : a = w
            · subst haw; rw [r8s2_setWire_self, hzw]
            · rw [r8s2_setWire_of_ne haw]; exact (ha a haw).symm
          simp [hy, hz, hzw, hnot]
        · simp [hy, hz, hzw]
    · by_cases hzw : z w = true
      · have hyT : y w = true := Bool.eq_true_of_not_eq_false hy
        simp [hy, hzw, pauliX]
      · simp [hy, hzw]
  have hM : ∀ y x : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w → y a = z a then pauliX (y w) (z w) else 0) *
        AdaptiveCircuit.proj w true *
        Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w → y a = z a then hadamard (y w) (z w) else 0) y x =
        if y w = false ∧ ∀ a : Fin N, a ≠ w → y a = x a then hadamard true (x w) else 0 := by
    intro y x
    rw [Matrix.mul_apply]
    simp_rw [hXP]
    rw [Fintype.sum_eq_single (r8_setWire w true y) (fun z hz => by
      have : ¬ (y w = false ∧ z = r8_setWire w true y) := fun h => hz h.2
      rw [if_neg this, zero_mul])]
    by_cases hy : y w = false
    · simp only [hy, true_and, ↓reduceIte, one_mul, Matrix.of_apply, r8s2_setWire_self]
      have hiff : (∀ a : Fin N, a ≠ w → r8_setWire w true y a = x a) ↔
          (∀ a : Fin N, a ≠ w → y a = x a) :=
        forall_congr' fun a => imp_congr_right fun ha => by rw [r8s2_setWire_of_ne ha]
      rw [if_congr hiff rfl rfl]
    · simp [hy]
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [r8s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hM]
  by_cases hy : y₁ w = false ∧ y₂ w = false
  · rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by
      by_cases hx1w : x₁ w = false
      · have hne : ¬ (y₁ w = false ∧ ∀ a : Fin N, a ≠ w → y₁ a = x₁ a) := by
          rintro ⟨_, ha⟩
          apply hx₁; funext a
          by_cases haw : a = w
          · subst haw; exact hx1w.trans hy.1.symm
          · exact (ha a haw).symm
        simp [hne]
      · have hs0 : ∀ x₂ : Qubits N, σ (r₁, x₁) (r₂, x₂) = 0 := fun x₂ =>
          r8s2_hasPureWire_basisFalse_entry w hpure (Or.inl hx1w)
        simp [hs0])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by
      by_cases hx2w : x₂ w = false
      · have hne : ¬ (y₂ w = false ∧ ∀ a : Fin N, a ≠ w → y₂ a = x₂ a) := by
          rintro ⟨_, ha⟩
          apply hx₂; funext a
          by_cases haw : a = w
          · subst haw; exact hx2w.trans hy.2.symm
          · exact (ha a haw).symm
        simp [hne]
      · have hs0 : σ (r₁, y₁) (r₂, x₂) = 0 :=
          r8s2_hasPureWire_basisFalse_entry w hpure (Or.inr hx2w)
        simp [hs0])]
    have hhtf : hadamard true false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [hadamard]
    simp only [hy.1, hy.2, true_and, implies_true, ↓reduceIte, hhtf]
    rw [mul_assoc, mul_comm (σ (r₁, y₁) (r₂, y₂)) _, ← mul_assoc, h2_inv]
  · have hy_or : y₁ w ≠ false ∨ y₂ w ≠ false := by
      by_contra h; push Not at h; exact hy h
    have hRHS : σ (r₁, y₁) (r₂, y₂) = 0 :=
      r8s2_hasPureWire_basisFalse_entry w hpure hy_or
    rw [hRHS, mul_zero]
    rcases hy_or with hy1 | hy2
    · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      simp [hy1]
    · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      simp [hy2]

noncomputable def r8_coinFlipCirc {N : ℕ} (w_coin : Fin N) :
    (t N_num : ℕ) →
    AdaptiveCircuit CliffordTS N → AdaptiveCircuit CliffordTS N →
    AdaptiveCircuit CliffordTS N
  | 0, N_num, B_lo, B_hi => if 0 < N_num then B_hi else B_lo
  | t' + 1, N_num, B_lo, B_hi =>
      let w1 : Fin 1 ↪ Fin N := ⟨fun _ => w_coin, fun i j _ => Subsingleton.elim i j⟩
      if N_num ≤ 2 ^ t' then
        .gate (app1 hadamard r8s2_hadamard_mem_cliffordTS w_coin)
          (.measure w_coin fun b =>
            match b with
            | false => r8_coinFlipCirc w_coin t' N_num B_lo B_hi
            | true => r8_prependCircuit (r8_liftCircuit w1 r8s2_xCirc) B_lo)
      else
        .gate (app1 hadamard r8s2_hadamard_mem_cliffordTS w_coin)
          (.measure w_coin fun b =>
            match b with
            | false => B_hi
            | true =>
                r8_prependCircuit (r8_liftCircuit w1 r8s2_xCirc)
                  (r8_coinFlipCirc w_coin t' (N_num - 2 ^ t') B_lo B_hi))

open Classical in
theorem r8_coinFlipCirc_maxCountIn_tGate {N : ℕ} (w_coin : Fin N) :
    ∀ (t N_num : ℕ) (B_lo B_hi : AdaptiveCircuit CliffordTS N),
      (r8_coinFlipCirc w_coin t N_num B_lo B_hi).maxCountIn {tGate} ≤
        max (B_lo.maxCountIn {tGate}) (B_hi.maxCountIn {tGate})
  | 0, N_num, B_lo, B_hi => by
      dsimp only [r8_coinFlipCirc]
      split_ifs <;> simp
  | t' + 1, N_num, B_lo, B_hi => by
      dsimp only [r8_coinFlipCirc]
      split_ifs with hle
      · simp only [AdaptiveCircuit.maxCountIn]
        rw [if_neg (by simpa [app1] using r8s2_hadamard_ne_tGate), zero_add]
        rw [r8_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r8_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r8s2_xCirc_no_tGate g₀ hg₀)]
        have ih := r8_coinFlipCirc_maxCountIn_tGate w_coin t' N_num B_lo B_hi
        exact max_le ih (le_max_left _ _)
      · simp only [AdaptiveCircuit.maxCountIn]
        rw [if_neg (by simpa [app1] using r8s2_hadamard_ne_tGate), zero_add]
        rw [r8_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r8_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r8s2_xCirc_no_tGate g₀ hg₀)]
        have ih := r8_coinFlipCirc_maxCountIn_tGate w_coin t' (N_num - 2 ^ t') B_lo B_hi
        exact max_le (le_max_right _ _) ih

theorem r8_coinFlipCirc_channelRef {N m_ref : ℕ} (w_coin : Fin N) :
    ∀ (t N_num : ℕ), N_num ≤ 2 ^ t →
      ∀ (B_lo B_hi : AdaptiveCircuit CliffordTS N)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        r8_HasPureWire w_coin (basisVec false) σ →
        (r8_coinFlipCirc w_coin t N_num B_lo B_hi).channelRef m_ref σ =
          ((1 - (N_num : ℝ) / (2 : ℝ) ^ t : ℝ) : ℂ) • B_lo.channelRef m_ref σ +
            (((N_num : ℝ) / (2 : ℝ) ^ t : ℝ) : ℂ) • B_hi.channelRef m_ref σ
  | 0, N_num, hle, B_lo, B_hi, σ, _ => by
      dsimp only [r8_coinFlipCirc]
      have h01 : N_num = 0 ∨ N_num = 1 := by simp at hle; omega
      rcases h01 with rfl | rfl <;> simp
  | t' + 1, N_num, hle, B_lo, B_hi, σ, hpure => by
      dsimp only [r8_coinFlipCirc]
      have hf := r8s2_coin_branch_false w_coin hpure
      have ht := r8s2_coin_branch_true w_coin hpure
      by_cases hle' : N_num ≤ 2 ^ t'
      · rw [if_pos hle', r8s2_channelRef_gate, r8s2_channelRef_measure,
          r8s2_channelRef_prependCircuit, r8s1_liftCircuit_unitary]
        rw [hf, ht, r8s2_channelRef_smul, r8s2_channelRef_smul,
          r8_coinFlipCirc_channelRef w_coin t' N_num hle' B_lo B_hi σ hpure]
        simp only [smul_add, smul_smul]
        rw [add_right_comm, ← add_smul]
        have hc1 : ((1 / 2 : ℝ) : ℂ) * ((1 - (N_num : ℝ) / (2 : ℝ) ^ t' : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) =
            ((1 - (N_num : ℝ) / (2 : ℝ) ^ (t' + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1; rw [pow_succ]; field_simp; ring
        have hc2 : ((1 / 2 : ℝ) : ℂ) * (((N_num : ℝ) / (2 : ℝ) ^ t' : ℝ) : ℂ) =
            (((N_num : ℝ) / (2 : ℝ) ^ (t' + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1; rw [pow_succ]; ring
        rw [hc1, hc2]
      · have hgt : 2 ^ t' < N_num := Nat.lt_of_not_ge hle'
        have hsub_le : N_num - 2 ^ t' ≤ 2 ^ t' := by rw [pow_succ'] at hle; omega
        rw [if_neg hle', r8s2_channelRef_gate, r8s2_channelRef_measure,
          r8s2_channelRef_prependCircuit, r8s1_liftCircuit_unitary]
        rw [hf, ht, r8s2_channelRef_smul, r8s2_channelRef_smul,
          r8_coinFlipCirc_channelRef w_coin t' (N_num - 2 ^ t') hsub_le B_lo B_hi σ hpure]
        simp only [smul_add, smul_smul]
        rw [← add_assoc, add_comm (((1 / 2 : ℝ) : ℂ) • B_hi.channelRef m_ref σ),
          add_assoc, ← add_smul]
        have hcast : ((N_num - 2 ^ t' : ℕ) : ℝ) = (N_num : ℝ) - (2 : ℝ) ^ t' := by
          rw [Nat.cast_sub hgt.le]; push_cast; rfl
        have hc1 : ((1 / 2 : ℝ) : ℂ) * ((1 - ((N_num - 2 ^ t' : ℕ) : ℝ) / (2 : ℝ) ^ t' : ℝ) : ℂ) =
            ((1 - (N_num : ℝ) / (2 : ℝ) ^ (t' + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1; rw [hcast, pow_succ]; field_simp; ring
        have hc2 : ((1 / 2 : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) * ((((N_num - 2 ^ t' : ℕ) : ℝ) / (2 : ℝ) ^ t' : ℝ) : ℂ) =
            (((N_num : ℝ) / (2 : ℝ) ^ (t' + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1; rw [hcast, pow_succ]; field_simp; ring
        rw [hc1, hc2]

end Remark8Step2Helpers


section Remark8Step3Halving

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

private def r8_liftAdaptiveUniv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    AdaptiveCircuit Set.univ k → AdaptiveCircuit Set.univ N
  | .done => .done
  | .gate g next =>
      .gate ⟨g.gate, Set.mem_univ _, g.wires.trans emb⟩ (r8_liftAdaptiveUniv emb next)
  | .measure q next =>
      .measure (emb q) (fun b => r8_liftAdaptiveUniv emb (next b))

private theorem r8_embedOp_proj {k N : ℕ} (emb : Fin k ↪ Fin N) (q : Fin k) (b : Bool) :
    embedOp (AdaptiveCircuit.proj q b) emb = AdaptiveCircuit.proj (emb q) b := by
  ext y z
  simp only [embedOp, AdaptiveCircuit.proj, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range emb → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ emb = z ∘ emb
      · exfalso; apply hyz; funext a
        by_cases ha : a ∈ Set.range emb
        · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
        · exact h1 a ha
      · rw [if_neg h2]
    · rw [if_neg h1]

private theorem r8_liftAdaptiveUniv_krausList {k N : ℕ} (emb : Fin k ↪ Fin N)
    (B : AdaptiveCircuit Set.univ k) :
    (r8_liftAdaptiveUniv emb B).krausList = B.krausList.map (fun K => embedOp K emb) := by
  induction B with
  | done => simp [r8_liftAdaptiveUniv, AdaptiveCircuit.krausList, embedOp_one]
  | gate g next ih =>
      simp only [r8_liftAdaptiveUniv, AdaptiveCircuit.krausList, ih, List.map_map]
      refine List.map_congr_left fun K _ => ?_
      simp only [Function.comp_apply]
      rw [← r8s1_embedOp_trans, ← r8s1_embedOp_mul]
  | measure q next ih =>
      simp only [r8_liftAdaptiveUniv, AdaptiveCircuit.krausList, ih false, ih true,
        List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun K _ => ?_
        simp only [Function.comp_apply]
        rw [← r8_embedOp_proj emb q false, ← r8s1_embedOp_mul]
      · refine List.map_congr_left fun K _ => ?_
        simp only [Function.comp_apply]
        rw [← r8_embedOp_proj emb q true, ← r8s1_embedOp_mul]

private noncomputable def r8_remCard {k N : ℕ} (emb : Fin k ↪ Fin N) : ℕ :=
  Fintype.card {q : Fin N // q ∉ Set.range emb}

private noncomputable def r8_remEquiv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    {q : Fin N // q ∉ Set.range emb} ≃ Fin (r8_remCard emb) :=
  Fintype.equivFin _

open Classical in
private noncomputable def r8_qubitSplitEquiv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    Qubits N ≃ Qubits (r8_remCard emb) × Qubits k where
  toFun y := (fun j => y ((r8_remEquiv emb).symm j).1, y ∘ emb)
  invFun p := fun q =>
    if h : q ∈ Set.range emb then p.2 (Classical.choose h) else p.1 (r8_remEquiv emb ⟨q, h⟩)
  left_inv y := by
    funext q
    by_cases h : q ∈ Set.range emb
    · simp only [dif_pos h, Function.comp_apply]
      rw [Classical.choose_spec h]
    · simp only [dif_neg h]
      rw [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨r, z⟩
    refine Prod.ext ?_ ?_
    · funext j
      have hj : ((r8_remEquiv emb).symm j).1 ∉ Set.range emb := ((r8_remEquiv emb).symm j).2
      simp only [dif_neg hj, Subtype.coe_eta, Equiv.apply_symm_apply]
    · funext i
      have hi : emb i ∈ Set.range emb := ⟨i, rfl⟩
      simp only [Function.comp_apply, dif_pos hi]
      exact congrArg z (emb.injective (Classical.choose_spec hi))

private noncomputable def r8_refCard {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) : ℕ :=
  Fintype.card (Fin m_ref × Qubits (r8_remCard emb))

private noncomputable def r8_refEquiv {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) :
    Fin m_ref × Qubits (r8_remCard emb) ≃ Fin (r8_refCard m_ref emb) :=
  Fintype.equivFin _

private noncomputable def r8_idxEquiv {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) :
    Fin m_ref × Qubits N ≃ Fin (r8_refCard m_ref emb) × Qubits k where
  toFun p := (r8_refEquiv m_ref emb (p.1, (r8_qubitSplitEquiv emb p.2).1), (r8_qubitSplitEquiv emb p.2).2)
  invFun q := ((r8_refEquiv m_ref emb |>.symm q.1).1,
    (r8_qubitSplitEquiv emb).symm ((r8_refEquiv m_ref emb |>.symm q.1).2, q.2))
  left_inv p := by
    rcases p with ⟨i, y⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨R, z⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

private lemma r8_idxEquiv_symm_snd_comp {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (R : Fin (r8_refCard m_ref emb)) (z : Qubits k) :
    ((r8_idxEquiv m_ref emb).symm (R, z)).2 ∘ emb = z := by
  have h := congrArg (fun p : (Fin (r8_remCard emb) → Bool) × Qubits k => p.2)
    ((r8_qubitSplitEquiv emb).apply_symm_apply ((r8_refEquiv m_ref emb |>.symm R).2, z))
  simpa [r8_idxEquiv, r8_qubitSplitEquiv] using h

private lemma r8_idxEquiv_symm_rem {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (R : Fin (r8_refCard m_ref emb)) (z : Qubits k) (j : Fin (r8_remCard emb)) :
    ((r8_idxEquiv m_ref emb).symm (R, z)).2 ((r8_remEquiv emb).symm j).1 =
      ((r8_refEquiv m_ref emb).symm R).2 j := by
  have h := congrArg (fun p => p.1 j)
    ((r8_qubitSplitEquiv emb).apply_symm_apply ((r8_refEquiv m_ref emb |>.symm R).2, z))
  simpa [r8_idxEquiv, r8_qubitSplitEquiv] using h

private lemma r8_kron_embedOp_submatrix {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (K : Matrix (Qubits k) (Qubits k) ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb).submatrix
        (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      (1 : Matrix (Fin (r8_refCard m_ref emb)) (Fin (r8_refCard m_ref emb)) ℂ) ⊗ₖ K := by
  ext ⟨R₁, z₁⟩ ⟨R₂, z₂⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    embedOp, Matrix.of_apply]
  have hcomp₁ := r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₁ z₁
  have hcomp₂ := r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₂ z₂
  change (if ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
      ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).1 then (1 : ℂ) else 0) *
      (if ∀ a : Fin N, a ∉ Set.range emb →
        ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2 a = ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2 a
      then K (((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2 ∘ emb)
             (((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2 ∘ emb) else 0) =
    (if R₁ = R₂ then (1 : ℂ) else 0) * K z₁ z₂
  rw [hcomp₁, hcomp₂]
  have hiff : (((r8_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
      ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).1 ∧
      ∀ a : Fin N, a ∉ Set.range emb →
        ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2 a =
        ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2 a) ↔ R₁ = R₂ := by
    constructor
    · rintro ⟨hfst, ha⟩
      apply (r8_refEquiv m_ref emb).symm.injective
      refine Prod.ext hfst (funext fun j => ?_)
      have hj : ((r8_remEquiv emb).symm j).1 ∉ Set.range emb := ((r8_remEquiv emb).symm j).2
      have h1 := r8_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₁ j
      have h2 := r8_idxEquiv_symm_rem (m_ref := m_ref) emb R₂ z₂ j
      rw [← h1, ← h2]
      exact ha _ hj
    · rintro rfl
      refine ⟨rfl, fun a ha => ?_⟩
      let j := r8_remEquiv emb ⟨a, ha⟩
      have h1 := r8_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₁ j
      have h2 := r8_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₂ j
      have hja : ((r8_remEquiv emb).symm j).1 = a := by
        simp [j]
      rw [hja] at h1 h2
      rw [h1, h2]
  by_cases hR : R₁ = R₂
  · have hpair := hiff.mpr hR
    rw [if_pos hR, if_pos hpair.1, if_pos hpair.2]
  · rw [if_neg hR, zero_mul]
    by_cases hfst : ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
        ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).1
    · have hnot : ¬ ∀ a : Fin N, a ∉ Set.range emb →
          ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2 a =
          ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2 a :=
        fun ha => hR (hiff.mp ⟨hfst, ha⟩)
      rw [if_neg hnot, mul_zero]
    · rw [if_neg hfst, zero_mul]

private lemma r8_list_sum_submatrix {α β : Type*} (e : β ≃ α)
    (l : List (Matrix α α ℂ)) :
    l.sum.submatrix e e = (l.map fun M => M.submatrix e e).sum := by
  induction l with
  | nil => ext x y; simp
  | cons M ms ih =>
      simp only [List.sum_cons, List.map_cons, ← ih]
      ext x y; simp

private theorem r8_liftAdaptiveUniv_channelRef_submatrix {k N m_ref : ℕ}
    (emb : Fin k ↪ Fin N) (B : AdaptiveCircuit Set.univ k)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    ((r8_liftAdaptiveUniv emb B).channelRef m_ref σ).submatrix
        (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      B.channelRef (r8_refCard m_ref emb)
        (σ.submatrix (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm) := by
  let E := r8_idxEquiv m_ref emb
  dsimp only [AdaptiveCircuit.channelRef]
  rw [r8_liftAdaptiveUniv_krausList, List.map_map, r8_list_sum_submatrix, List.map_map]
  congr 1
  refine List.map_congr_left fun K _ => ?_
  dsimp only [Function.comp_apply]
  have hsub1 := r8_kron_embedOp_submatrix (m_ref := m_ref) emb K
  have hsub1H : (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb)ᴴ).submatrix
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      ((1 : Matrix (Fin (r8_refCard m_ref emb)) (Fin (r8_refCard m_ref emb)) ℂ) ⊗ₖ K)ᴴ := by
    calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb)ᴴ).submatrix
          (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm
        = (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb).submatrix
            (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm)ᴴ := rfl
      _ = ((1 : Matrix (Fin (r8_refCard m_ref emb)) (Fin (r8_refCard m_ref emb)) ℂ) ⊗ₖ K)ᴴ := by
          rw [hsub1]
  rw [← Matrix.submatrix_mul_equiv _ _ (r8_idxEquiv m_ref emb).symm
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm,
    ← Matrix.submatrix_mul_equiv _ _ (r8_idxEquiv m_ref emb).symm
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm, hsub1, hsub1H]

private lemma r8_setWire_idxEquiv_symm {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (i : Fin k) (b : Bool) (R : Fin (r8_refCard m_ref emb)) (z : Qubits k) :
    r8_setWire (emb i) b ((r8_idxEquiv m_ref emb).symm (R, z)).2 =
      ((r8_idxEquiv m_ref emb).symm (R, r8_setWire i b z)).2 := by
  apply (r8_qubitSplitEquiv emb).injective
  refine Prod.ext ?_ ?_
  · funext j
    have hj : ((r8_remEquiv emb).symm j).1 ∉ Set.range emb := ((r8_remEquiv emb).symm j).2
    have hne : ((r8_remEquiv emb).symm j).1 ≠ emb i := fun h => hj ⟨i, h.symm⟩
    change r8_setWire (emb i) b ((r8_idxEquiv m_ref emb).symm (R, z)).2
        ((r8_remEquiv emb).symm j).1 =
      ((r8_idxEquiv m_ref emb).symm (R, r8_setWire i b z)).2 ((r8_remEquiv emb).symm j).1
    rw [r8s2_setWire_of_ne hne, r8_idxEquiv_symm_rem, r8_idxEquiv_symm_rem]
  · funext l
    change r8_setWire (emb i) b ((r8_idxEquiv m_ref emb).symm (R, z)).2 (emb l) =
      ((r8_idxEquiv m_ref emb).symm (R, r8_setWire i b z)).2 (emb l)
    have hcomp₁ := congrFun (r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R z) l
    have hcomp₂ := congrFun (r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R (r8_setWire i b z)) l
    dsimp only [Function.comp_apply] at hcomp₁ hcomp₂
    by_cases hli : l = i
    · subst hli
      rw [r8s2_setWire_self]
      change _ = ((r8_idxEquiv m_ref emb).symm (R, r8_setWire l b z)).2 (emb l)
      rw [hcomp₂, r8s2_setWire_self]
    · have hne : emb l ≠ emb i := fun h => hli (emb.injective h)
      rw [r8s2_setWire_of_ne hne]
      change ((r8_idxEquiv m_ref emb).symm (R, z)).2 (emb l) =
        ((r8_idxEquiv m_ref emb).symm (R, r8_setWire i b z)).2 (emb l)
      rw [hcomp₁, hcomp₂, r8s2_setWire_of_ne hli]

private theorem r8_traceAndSetWire_submatrix {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (i : Fin k) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r8_traceAndSetWire (emb i) v σ).submatrix
        (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      r8_traceAndSetWire i v
        (σ.submatrix (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm) := by
  ext ⟨R₁, z₁⟩ ⟨R₂, z₂⟩
  simp only [Matrix.submatrix_apply, r8_traceAndSetWire, Matrix.of_apply]
  have hcomp₁ := congrFun (r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₁ z₁) i
  have hcomp₂ := congrFun (r8_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₂ z₂) i
  dsimp only [Function.comp_apply] at hcomp₁ hcomp₂
  change (∑ b : Bool, σ (((r8_idxEquiv m_ref emb).symm (R₁, z₁)).1,
        r8_setWire (emb i) b ((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2)
      (((r8_idxEquiv m_ref emb).symm (R₂, z₂)).1,
        r8_setWire (emb i) b ((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2)) *
      v (((r8_idxEquiv m_ref emb).symm (R₁, z₁)).2 (emb i)) *
      star (v (((r8_idxEquiv m_ref emb).symm (R₂, z₂)).2 (emb i))) = _
  rw [hcomp₁, hcomp₂]
  simp_rw [r8_setWire_idxEquiv_symm]
  refine congrArg (fun x => x * v (z₁ i) * star (v (z₂ i))) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rfl

private theorem r8_unitConj_embedOp_submatrix {k r N m_ref : ℕ}
    (emb_sub : Fin r ↪ Fin k) (emb : Fin k ↪ Fin N)
    (U : Matrix (Qubits r) (Qubits r) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r8_unitConj (embedOp U (emb_sub.trans emb)) σ).submatrix
        (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      r8_unitConj (embedOp U emb_sub)
        (σ.submatrix (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm) := by
  dsimp only [r8_unitConj]
  rw [← r8s1_embedOp_trans U emb_sub emb]
  have h1 := r8_kron_embedOp_submatrix (m_ref := m_ref) emb (embedOp U emb_sub)
  have h1H : (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
      embedOp (embedOp U emb_sub) emb)ᴴ).submatrix
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
      ((1 : Matrix (Fin (r8_refCard m_ref emb)) (Fin (r8_refCard m_ref emb)) ℂ) ⊗ₖ
        embedOp U emb_sub)ᴴ := by
    calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
            embedOp (embedOp U emb_sub) emb)ᴴ).submatrix
          (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm
        = (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
            embedOp (embedOp U emb_sub) emb).submatrix
            (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm)ᴴ := rfl
      _ = ((1 : Matrix (Fin (r8_refCard m_ref emb)) (Fin (r8_refCard m_ref emb)) ℂ) ⊗ₖ
            embedOp U emb_sub)ᴴ := by rw [h1]
  rw [← Matrix.submatrix_mul_equiv _ _ (r8_idxEquiv m_ref emb).symm
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm,
    ← Matrix.submatrix_mul_equiv _ _ (r8_idxEquiv m_ref emb).symm
      (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm, h1, h1H]


theorem r8_lifted_claim_6
    {C₆ : ℝ}
    (hclaim6 : ∀ D : ℕ, 1 ≤ D → ∀ j : ℤ, ∀ p : ℝ, 0 ≤ p → p < 1 →
      let h := 2 * Real.pi / (D : ℝ)
      DiamondClose (fun m ρ =>
        (((1 - p : ℝ) : ℂ) • (rotCircuit ((j : ℝ) * h)).channelRef m ρ) +
        ((p : ℂ) • (rotCircuit (((j : ℝ) + 1) * h)).channelRef m ρ))
        (rotCircuit (((j : ℝ) + p) * h)).channelRef (C₆ / (D : ℝ) ^ 2))
    {N m_ref : ℕ} (q : Fin N) (D : ℕ) (hD : 1 ≤ D) (j : ℤ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ρ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    let h := 2 * Real.pi / (D : ℝ)
    WildeQIT.traceDist
      (((1 - p : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire ((j : ℝ) * h) q) ρ +
        (p : ℂ) • r8_unitConj (r8_rotOnWire (((j : ℝ) + 1) * h) q) ρ)
      (r8_unitConj (r8_rotOnWire (((j : ℝ) + p) * h) q) ρ) ≤ C₆ / (D : ℝ) ^ 2 := by
  intro h
  let emb : Fin 1 ↪ Fin N := ⟨fun _ => q, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
  let E := r8_idxEquiv m_ref emb
  let M_ref := r8_refCard m_ref emb
  let τ : Matrix (Fin M_ref × Qubits 1) (Fin M_ref × Qubits 1) ℂ := ρ.submatrix E.symm E.symm
  have hτ : WildeQIT.IsDensityOperator τ := r8s1_isDensityOperator_submatrix E.symm hρ
  have hrot_circ : ∀ (α : ℝ), (rotCircuit α).channelRef M_ref τ =
      r8_unitConj (r8_rotOnWire α (0 : Fin 1)) τ := by
    intro α
    simp [rotCircuit, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, r8_unitConj, r8_rotOnWire]
    rfl
  have hrot_sub : ∀ (α : ℝ),
      (r8_unitConj (r8_rotOnWire α q) ρ).submatrix E.symm E.symm =
        r8_unitConj (r8_rotOnWire α (0 : Fin 1)) τ := by
    intro α
    let emb1 : Fin 1 ↪ Fin 1 := ⟨fun _ => (0 : Fin 1), fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
    have hsub := r8_unitConj_embedOp_submatrix (m_ref := m_ref) emb1 emb
      (Gate.ofMatrix1 (rot α)).mat ρ
    change (r8_unitConj (r8_rotOnWire α q) ρ).submatrix E.symm E.symm =
      r8_unitConj (r8_rotOnWire α (0 : Fin 1)) τ at hsub
    exact hsub
  have hc6 := hclaim6 D hD j p hp0 hp1 M_ref τ hτ
  dsimp only at hc6
  rw [hrot_circ, hrot_circ, hrot_circ] at hc6
  have hHermRot : ∀ (α : ℝ), (r8_unitConj (r8_rotOnWire α q) ρ).IsHermitian := fun α =>
    (r8s2_unitConj_isDensityOperator
      (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary α)) emb) hρ).1.isHermitian
  have hHermA : (((1 - p : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire ((j : ℝ) * h) q) ρ +
      (p : ℂ) • r8_unitConj (r8_rotOnWire (((j : ℝ) + 1) * h) q) ρ).IsHermitian :=
    (r8s1_isHermitian_real_smul _ (hHermRot ((j : ℝ) * h))).add
      (r8s1_isHermitian_real_smul _ (hHermRot (((j : ℝ) + 1) * h)))
  have hHermB : (r8_unitConj (r8_rotOnWire (((j : ℝ) + p) * h) q) ρ).IsHermitian :=
    hHermRot (((j : ℝ) + p) * h)
  rw [← r8s1_traceDist_submatrix E.symm (hHermA.sub hHermB)]
  have hsubm :
      ((((1 - p : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire ((j : ℝ) * h) q) ρ +
        (p : ℂ) • r8_unitConj (r8_rotOnWire (((j : ℝ) + 1) * h) q) ρ).submatrix E.symm E.symm) =
      ((1 - p : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire ((j : ℝ) * h) (0 : Fin 1)) τ +
        (p : ℂ) • r8_unitConj (r8_rotOnWire (((j : ℝ) + 1) * h) (0 : Fin 1)) τ := by
    ext p₁ p₂
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hrot_sub ((j : ℝ) * h), ← hrot_sub (((j : ℝ) + 1) * h)]
    rfl
  rw [hsubm, hrot_sub]
  exact hc6

private noncomputable def r8_resetScratch {N : ℕ} :
    (k : ℕ) → (Fin k → Fin N) → AdaptiveCircuit CliffordTS N → AdaptiveCircuit CliffordTS N
  | 0, _, cont => cont
  | k + 1, w, cont =>
      r8s2_resetWireCirc (w (Fin.last k)) (r8_resetScratch k (fun r => w r.castSucc) cont)

private theorem r8_resetScratch_maxCountIn_tGate {N : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (cont : AdaptiveCircuit CliffordTS N),
      (r8_resetScratch k w cont).maxCountIn {tGate} = cont.maxCountIn {tGate}
  | 0, _, cont => by simp [r8_resetScratch]
  | k + 1, w, cont => by
      dsimp only [r8_resetScratch]
      rw [r8s2_resetWireCirc_maxCountIn_tGate, r8_resetScratch_maxCountIn_tGate k]

private noncomputable def r8_traceAndSetAll {N m_ref : ℕ} :
    (k : ℕ) → (Fin k → Fin N) → (Bool → ℂ) →
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ
  | 0, _, _, σ => σ
  | k + 1, w, v, σ =>
      r8_traceAndSetAll k (fun r => w r.castSucc) v (r8_traceAndSetWire (w (Fin.last k)) v σ)

private theorem r8_resetScratch_channelRef {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (cont : AdaptiveCircuit CliffordTS N)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r8_resetScratch k w cont).channelRef m_ref σ =
        cont.channelRef m_ref (r8_traceAndSetAll k w (basisVec false) σ)
  | 0, _, _, _ => rfl
  | k + 1, w, cont, σ => by
      dsimp only [r8_resetScratch, r8_traceAndSetAll]
      rw [r8s2_resetWireCirc_channelRef, r8_resetScratch_channelRef k]

private theorem r8_traceAndSetAll_submatrix {k_emb N m_ref : ℕ} (emb : Fin k_emb ↪ Fin N) :
    ∀ (k : ℕ) (w : Fin k → Fin k_emb) (v : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r8_traceAndSetAll k (fun r => emb (w r)) v σ).submatrix
          (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm =
        r8_traceAndSetAll k w v
          (σ.submatrix (r8_idxEquiv m_ref emb).symm (r8_idxEquiv m_ref emb).symm)
  | 0, _, _, _ => rfl
  | k + 1, w, v, σ => by
      dsimp only [r8_traceAndSetAll]
      rw [r8_traceAndSetAll_submatrix emb k (fun r => w r.castSucc) v
          (r8_traceAndSetWire (emb (w (Fin.last k))) v σ),
        r8_traceAndSetWire_submatrix emb (w (Fin.last k)) v σ]

private theorem r8_traceAndSetAll_add {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r8_traceAndSetAll k w v (σ₁ + σ₂) =
        r8_traceAndSetAll k w v σ₁ + r8_traceAndSetAll k w v σ₂
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, σ₁, σ₂ => by
      dsimp only [r8_traceAndSetAll]
      rw [r8s2_traceAndSetWire_add, r8_traceAndSetAll_add k]

private theorem r8_traceAndSetAll_smul {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ) (c : ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r8_traceAndSetAll k w v (c • σ) = c • r8_traceAndSetAll k w v σ
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, c, σ => by
      dsimp only [r8_traceAndSetAll]
      rw [r8s2_traceAndSetWire_smul, r8_traceAndSetAll_smul k]

private theorem r8_traceAndSetAll_comm_wire {N m_ref : ℕ} {q : Fin N} (uvec : Bool → ℂ) :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (_hq : ∀ r : Fin k, q ≠ w r)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r8_traceAndSetAll k w v (r8_traceAndSetWire q uvec σ) =
        r8_traceAndSetWire q uvec (r8_traceAndSetAll k w v σ)
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, hq, σ => by
      dsimp only [r8_traceAndSetAll]
      rw [r8s2_traceAndSetWire_comm (hq (Fin.last k)).symm,
        r8_traceAndSetAll_comm_wire uvec k (fun r => w r.castSucc) v
          (fun r => hq r.castSucc)]

private theorem r8_traceAndSetAll_of_hasPureWire {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (∀ r : Fin k, r8_HasPureWire (w r) v σ) →
      r8_traceAndSetAll k w v σ = σ
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, σ, hp => by
      dsimp only [r8_traceAndSetAll]
      rw [hp (Fin.last k), r8_traceAndSetAll_of_hasPureWire k _ v σ (fun r => hp r.castSucc)]

open Classical in
private lemma r8_traceAndSetAll_natAdd_aux {n a m_ref : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ a)
      (τ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ)
      (R₁ R₂ : Fin m_ref) (y₁ y₂ : Qubits (n + a)),
      r8_traceAndSetAll k (fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩)
        (basisVec false) τ (R₁, y₁) (R₂, y₂) =
      if (∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false ∧
          y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false) then
        ∑ j : Qubits k,
          τ (R₁, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
              then j (Classical.choose h) else y₁ q)
            (R₂, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
              then j (Classical.choose h) else y₂ q)
      else 0
  | 0, hk, τ, R₁, R₂, y₁, y₂ => by
      simp only [r8_traceAndSetAll, Fin.forall_fin_zero, ↓reduceIte]
      rw [Fintype.sum_subsingleton _ (fun r : Fin 0 => Fin.elim0 r)]
      have hnone : ∀ (y : Qubits (n + a)),
          (fun q => if h : ∃ r : Fin 0, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
            then (fun r : Fin 0 => Fin.elim0 r) (Classical.choose h) else y q) = y := by
        intro y; funext q
        have hnot : ¬ ∃ r : Fin 0, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q :=
          fun ⟨r, _⟩ => Fin.elim0 r
        simp
      rw [hnone y₁, hnone y₂]
  | k + 1, hk, τ, R₁, R₂, y₁, y₂ => by
      dsimp only [r8_traceAndSetAll]
      let q_last : Fin (n + a) := Fin.natAdd n ⟨k, hk⟩
      have hk' : k ≤ a := Nat.le_of_succ_le hk
      change r8_traceAndSetAll k (fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩)
          (basisVec false) (r8_traceAndSetWire q_last (basisVec false) τ) (R₁, y₁) (R₂, y₂) = _
      rw [r8_traceAndSetAll_natAdd_aux k hk' (r8_traceAndSetWire q_last (basisVec false) τ) R₁ R₂ y₁ y₂]
      have hiff_all :
          (∀ r : Fin (k + 1), y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false ∧
            y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false) ↔
          ((∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false ∧
            y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false) ∧
            (y₁ q_last = false ∧ y₂ q_last = false)) := by
        rw [Fin.forall_fin_succ']
        rfl
      have hsum_term : ∀ j : Qubits k,
          let f := fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩
          let y₁' := fun q => if h : ∃ r : Fin k, f r = q then j (Classical.choose h) else y₁ q
          let y₂' := fun q => if h : ∃ r : Fin k, f r = q then j (Classical.choose h) else y₂ q
          r8_traceAndSetWire q_last (basisVec false) τ (R₁, y₁') (R₂, y₂') =
            if y₁ q_last = false ∧ y₂ q_last = false then
              ∑ b : Bool,
                τ (R₁, r8_setWire q_last b y₁') (R₂, r8_setWire q_last b y₂')
            else 0 := by
        intro j f y₁' y₂'
        have hnot1 : ¬ ∃ r : Fin k, f r = q_last := by
          rintro ⟨r, hr⟩
          have hv := congrArg Fin.val hr
          simp only [f, q_last, Fin.val_natAdd] at hv
          have hrlt := r.2; omega
        have hy₁'_last : y₁' q_last = y₁ q_last := by simp [y₁', hnot1]
        have hy₂'_last : y₂' q_last = y₂ q_last := by simp [y₂', hnot1]
        simp only [r8_traceAndSetWire, Matrix.of_apply, hy₁'_last, hy₂'_last]
        by_cases hy1 : y₁ q_last = false <;> by_cases hy2 : y₂ q_last = false <;>
          simp [basisVec, hy1, hy2]
      by_cases hprev : ∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false ∧
          y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false
      · rw [if_pos hprev]
        by_cases hlast : y₁ q_last = false ∧ y₂ q_last = false
        · rw [if_pos (hiff_all.mpr ⟨hprev, hlast⟩)]
          have hsum_congr :
              (∑ j : Qubits k,
                r8_traceAndSetWire q_last (basisVec false) τ
                  (R₁, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₁ q)
                  (R₂, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₂ q)) =
              ∑ j : Qubits k, ∑ b : Bool,
                τ (R₁, r8_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₁ q))
                  (R₂, r8_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₂ q)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsum_term j, if_pos hlast]
          rw [hsum_congr]
          let snocE : Qubits k × Bool ≃ Qubits (k + 1) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
              left_inv := fun ⟨j, b⟩ => Prod.ext
                (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
              right_inv := fun f => funext fun i => by
                induction i using Fin.lastCases with
                | last => simp [Fin.snoc_last]
                | cast r => simp [Fin.snoc_castSucc] }
          let g₀ : Qubits (k + 1) → ℂ := fun j' =>
            τ (R₁, fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then j' (Classical.choose h) else y₁ q)
              (R₂, fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then j' (Classical.choose h) else y₂ q)
          have hsum_eq := Fintype.sum_equiv snocE (fun p => g₀ (snocE p)) g₀ (fun _ => rfl)
          dsimp only [g₀, snocE, Equiv.coe_fn_mk] at hsum_eq
          rw [← hsum_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          have hpatch : ∀ (y : Qubits (n + a)),
              r8_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                then j (Classical.choose h) else y q) =
              fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then (Fin.snoc j b : Qubits (k + 1)) (Classical.choose h) else y q := by
            intro y; funext q
            by_cases hql : q = q_last
            · subst hql
              rw [r8s2_setWire_self]
              have hex : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q_last :=
                ⟨Fin.last k, rfl⟩
              rw [dif_pos hex]
              have hch : Classical.choose hex = Fin.last k := by
                have hspec := congrArg Fin.val (Classical.choose_spec hex)
                change n + (Classical.choose hex).1 = n + k at hspec
                ext; exact Nat.add_left_cancel hspec
              rw [hch, Fin.snoc_last]
            · rw [r8s2_setWire_of_ne hql]
              by_cases hexk : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
              · have hexk1 : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q := by
                  rcases hexk with ⟨r, hr⟩
                  exact ⟨r.castSucc, hr⟩
                rw [dif_pos hexk, dif_pos hexk1]
                have hch : Classical.choose hexk1 = (Classical.choose hexk).castSucc := by
                  have h1 := congrArg Fin.val (Classical.choose_spec hexk1)
                  have h2 := congrArg Fin.val (Classical.choose_spec hexk)
                  simp only [Fin.val_natAdd] at h1 h2
                  ext; simp only [Fin.val_castSucc]; omega
                rw [hch, Fin.snoc_castSucc]
              · have hnotk1 : ¬ ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q := by
                  rintro ⟨r, hr⟩
                  induction r using Fin.lastCases with
                  | last => exact hql hr.symm
                  | cast r₀ => exact hexk ⟨r₀, hr⟩
                rw [dif_neg hexk, dif_neg hnotk1]
          rw [hpatch y₁, hpatch y₂]
        · rw [if_neg (fun h => hlast (hiff_all.mp h).2)]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hsum_term j, if_neg hlast]
      · rw [if_neg hprev, if_neg (fun h => hprev (hiff_all.mp h).1)]

private theorem r8_traceAndSetAll_natAdd_eq {n a m_ref : ℕ}
    (τ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_traceAndSetAll a (Fin.natAdd n) (basisVec false) τ =
      r8_tensorAncVec (r8_ket0Anc a) (r8_partialTraceAnc τ) := by
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  have h := r8_traceAndSetAll_natAdd_aux (n := n) a le_rfl τ R₁ R₂ y₁ y₂
  have hfun : (fun r : Fin a => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 le_rfl⟩) = Fin.natAdd n := rfl
  rw [hfun] at h
  rw [h]
  simp only [r8_tensorAncVec, r8_partialTraceAnc, r8_ket0Anc, Matrix.of_apply]
  have hiff : (∀ r : Fin a, y₁ (Fin.natAdd n r) = false ∧ y₂ (Fin.natAdd n r) = false) ↔
      ((fun r : Fin a => y₁ (Fin.natAdd n r)) = (fun _ => false) ∧
       (fun r : Fin a => y₂ (Fin.natAdd n r)) = (fun _ => false)) := by
    constructor
    · intro h'; exact ⟨funext fun r => (h' r).1, funext fun r => (h' r).2⟩
    · rintro ⟨h1, h2⟩ r; exact ⟨congrFun h1 r, congrFun h2 r⟩
  by_cases h0 : ∀ r : Fin a, y₁ (Fin.natAdd n r) = false ∧ y₂ (Fin.natAdd n r) = false
  · have h0' := hiff.mp h0
    rw [if_pos h0, if_pos h0'.1, if_pos h0'.2, mul_one, star_one, mul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpatch : ∀ (y : Qubits (n + a)),
        (fun q => if h : ∃ r : Fin a, Fin.natAdd n r = q then j (Classical.choose h) else y q) =
        Fin.append (fun i : Fin n => y (Fin.castAdd a i)) j := by
      intro y; funext q
      induction q using Fin.addCases with
      | left i =>
          have hnot : ¬ ∃ r : Fin a, Fin.natAdd n r = Fin.castAdd a i := by
            rintro ⟨r, hr⟩
            have hv := congrArg Fin.val hr
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          rw [dif_neg hnot, Fin.append_left]
      | right r =>
          have hex : ∃ r' : Fin a, Fin.natAdd n r' = Fin.natAdd n r := ⟨r, rfl⟩
          rw [dif_pos hex, Fin.append_right]
          exact congrArg j (Fin.natAdd_injective a n (Classical.choose_spec hex))
    rw [hpatch y₁, hpatch y₂]
  · rw [if_neg h0]
    by_cases h1 : (fun r : Fin a => y₁ (Fin.natAdd n r)) = (fun _ => false)
    · have h2 : (fun r : Fin a => y₂ (Fin.natAdd n r)) ≠ (fun _ => false) :=
        fun h2 => h0 (hiff.mpr ⟨h1, h2⟩)
      rw [if_neg h2, star_zero, mul_zero]
    · rw [if_neg h1, mul_zero, zero_mul]

private lemma r8_partialTraceAnc_hasPureWire_last {m_ref : ℕ} (a : ℕ)
    (τ : Matrix (Fin m_ref × Qubits (4 + a)) (Fin m_ref × Qubits (4 + a)) ℂ)
    (h3 : r8_HasPureWire (Fin.castAdd a (3 : Fin 4)) (basisVec false) τ) :
    r8_HasPureWire (3 : Fin 4) (basisVec false) (r8_partialTraceAnc τ) := by
  ext ⟨R₁, x₁⟩ ⟨R₂, x₂⟩
  simp only [r8_traceAndSetWire, r8_partialTraceAnc, Matrix.of_apply]
  conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := congrFun (congrFun h3 (R₁, Fin.append x₁ j)) (R₂, Fin.append x₂ j)
  simp only [r8_traceAndSetWire, Matrix.of_apply, Fin.append_left] at h1
  have happ : ∀ (x : Qubits 4) (b : Bool),
      Fin.append (r8_setWire 3 b x) j = r8_setWire (Fin.castAdd a 3) b (Fin.append x j) := by
    intro x b; funext q
    induction q using Fin.addCases with
    | left i =>
        rw [Fin.append_left]
        by_cases hi : i = 3
        · subst hi; simp [r8s2_setWire_self]
        · have hne : Fin.castAdd a i ≠ Fin.castAdd a 3 := fun h => hi (Fin.castAdd_injective 4 a h)
          rw [r8s2_setWire_of_ne hi, r8s2_setWire_of_ne hne, Fin.append_left]
    | right r =>
        have hne : Fin.natAdd 4 r ≠ Fin.castAdd a 3 := by
          intro h; have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        rw [Fin.append_right, r8s2_setWire_of_ne hne, Fin.append_right]
  simp_rw [happ]
  exact h1

private lemma r8_zeroLast_eq_of_hasPureWire {m_ref : ℕ}
    (ρ₄ : Matrix (Fin m_ref × Qubits 4) (Fin m_ref × Qubits 4) ℂ)
    (h3 : r8_HasPureWire (3 : Fin 4) (basisVec false) ρ₄) :
    let ρ₃ : Matrix (Fin m_ref × Qubits 3) (Fin m_ref × Qubits 3) ℂ :=
      Matrix.of fun p₁ p₂ => ρ₄ (p₁.1, Fin.snoc p₁.2 false) (p₂.1, Fin.snoc p₂.2 false)
    zeroLast ρ₃ = ρ₄ := by
  intro ρ₃
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  simp only [zeroLast, ρ₃, Matrix.of_apply]
  have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hlast]
  by_cases hy : y₁ 3 = false ∧ y₂ 3 = false
  · rw [if_pos hy]
    have hsnoc : ∀ (y : Qubits 4), y 3 = false →
        Fin.snoc (fun i : Fin 3 => y i.castSucc) false = y := by
      intro y hy3; funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy3.symm
      | cast i₀ => simp [Fin.snoc_castSucc]
    rw [hsnoc y₁ hy.1, hsnoc y₂ hy.2]
  · rw [if_neg hy]
    have hzero := congrFun (congrFun h3 (R₁, y₁)) (R₂, y₂)
    simp only [r8_traceAndSetWire, Matrix.of_apply] at hzero
    rw [← hzero]
    by_cases hy1 : y₁ 3 = false
    · have hy2 : y₂ 3 ≠ false := fun h => hy ⟨hy1, h⟩
      simp [basisVec, hy2]
    · simp [basisVec, hy1]

private lemma r8_tensorAncVec_ket0_unitConj_embedOp {a m_ref : ℕ}
    (U : Matrix (Qubits 4) (Qubits 4) ℂ)
    (ρ₄ : Matrix (Fin m_ref × Qubits 4) (Fin m_ref × Qubits 4) ℂ) :
    r8_tensorAncVec (r8_ket0Anc a) (r8_unitConj U ρ₄) =
      r8_unitConj (embedOp U ⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩)
        (r8_tensorAncVec (r8_ket0Anc a) ρ₄) := by
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  rw [r8s2_unitConj_apply]
  simp only [r8_tensorAncVec, Matrix.of_apply, r8s2_unitConj_apply]
  have hemb : ∀ (y x : Qubits (4 + a)),
      embedOp U ⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ y x =
        if (fun r : Fin a => y (Fin.natAdd 4 r)) = (fun r : Fin a => x (Fin.natAdd 4 r)) then
          U (fun i => y (Fin.castAdd a i)) (fun i => x (Fin.castAdd a i))
        else 0 := by
    intro y x
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ q : Fin (4 + a),
        q ∉ Set.range (⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ : Fin 4 ↪ Fin (4 + a)) →
        y q = x q) ↔
        (fun r : Fin a => y (Fin.natAdd 4 r)) = (fun r : Fin a => x (Fin.natAdd 4 r)) := by
      constructor
      · intro h; funext r; apply h
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        dsimp at hv
        have hilt := i.2; omega
      · intro h q hq
        induction q using Fin.addCases with
        | left i => exact False.elim (hq ⟨i, rfl⟩)
        | right r => exact congrFun h r
    by_cases h1 : ∀ q : Fin (4 + a),
        q ∉ Set.range (⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ : Fin 4 ↪ Fin (4 + a)) →
        y q = x q
    · rw [if_pos h1, if_pos (hiff.mp h1)]; rfl
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  simp only [hemb]
  have hsplit : ∀ (f : Qubits (4 + a) → ℂ),
      (∑ x : Qubits (4 + a), f x) =
        ∑ z : Qubits 4, ∑ w : Qubits a, f (Fin.append z w) := by
    intro f
    let eqv : Qubits 4 × Qubits a ≃ Qubits (4 + a) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun x => (fun i => x (Fin.castAdd a i), fun r => x (Fin.natAdd 4 r))
        left_inv := fun p => Prod.ext (funext fun i => Fin.append_left _ _ i)
          (funext fun r => Fin.append_right _ _ r)
        right_inv := fun x => funext fun q => Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun r => Fin.append_right _ _ r) q }
    rw [← Fintype.sum_equiv eqv (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)]
    exact Fintype.sum_prod_type _
  rw [hsplit]
  have h1 : ∀ z₁ : Qubits 4, ∀ w₁ : Qubits a,
      (∑ x₂ : Qubits (4 + a),
        (if (fun r => y₁ (Fin.natAdd 4 r)) = (fun r => (Fin.append z₁ w₁) (Fin.natAdd 4 r))
         then U (fun i => y₁ (Fin.castAdd a i)) (fun i => (Fin.append z₁ w₁) (Fin.castAdd a i)) else 0) *
        (ρ₄ (R₁, fun i => (Fin.append z₁ w₁) (Fin.castAdd a i)) (R₂, fun i => x₂ (Fin.castAdd a i)) *
          r8_ket0Anc a (fun r => (Fin.append z₁ w₁) (Fin.natAdd 4 r)) *
          star (r8_ket0Anc a (fun r => x₂ (Fin.natAdd 4 r)))) *
        star (if (fun r => y₂ (Fin.natAdd 4 r)) = (fun r => x₂ (Fin.natAdd 4 r))
              then U (fun i => y₂ (Fin.castAdd a i)) (fun i => x₂ (Fin.castAdd a i)) else 0)) =
      if w₁ = (fun _ => false) ∧ (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false) ∧
          (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false) then
        ∑ z₂ : Qubits 4,
          U (fun i => y₁ (Fin.castAdd a i)) z₁ * ρ₄ (R₁, z₁) (R₂, z₂) *
            star (U (fun i => y₂ (Fin.castAdd a i)) z₂)
      else 0 := by
    intro z₁ w₁
    rw [hsplit]
    have hleft1 : (fun i : Fin 4 => Fin.append z₁ w₁ (Fin.castAdd a i)) = z₁ :=
      funext fun i => Fin.append_left z₁ w₁ i
    have hright1 : (fun r : Fin a => Fin.append z₁ w₁ (Fin.natAdd 4 r)) = w₁ :=
      funext fun r => Fin.append_right z₁ w₁ r
    rw [hleft1, hright1]
    by_cases hw1 : w₁ = (fun _ => false)
    · subst hw1
      by_cases hy1 : (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false)
      · rw [if_pos hy1]
        have hket1 : r8_ket0Anc a (fun _ : Fin a => false) = 1 := by simp [r8_ket0Anc]
        rw [hket1]
        simp only [mul_one]
        by_cases hy2 : (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false)
        · simp only [hy1, hy2, and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin a => false)]
          · have hleft2 : (fun i : Fin 4 => Fin.append z₂ (fun _ => false) (Fin.castAdd a i)) = z₂ :=
              funext fun i => Fin.append_left _ _ i
            have hright2 : (fun r : Fin a => Fin.append z₂ (fun _ => false) (Fin.natAdd 4 r)) =
                fun _ => false := funext fun r => Fin.append_right _ _ r
            rw [hleft2, hright2, hket1, if_pos rfl, star_one, mul_one]
          · intro w₂ _ hw₂
            have hright2 : (fun r : Fin a => Fin.append z₂ w₂ (Fin.natAdd 4 r)) = w₂ :=
              funext fun r => Fin.append_right z₂ w₂ r
            rw [hright2]
            have hket0 : r8_ket0Anc a w₂ = 0 := by simp [r8_ket0Anc, hw₂]
            rw [hket0, star_zero, mul_zero, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (fun h => hy2 h.2.2)]
          refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun w₂ _ => ?_
          have hright2 : (fun r : Fin a => Fin.append z₂ w₂ (Fin.natAdd 4 r)) = w₂ :=
            funext fun r => Fin.append_right z₂ w₂ r
          rw [hright2]
          by_cases hw2 : w₂ = (fun _ => false)
          · subst hw2; simp [hy2]
          · have hket0 : r8_ket0Anc a w₂ = 0 := by simp [r8_ket0Anc, hw2]
            simp [hket0]
      · rw [if_neg hy1]
        conv_rhs => rw [if_neg (fun h => hy1 h.2.1)]
        simp
    · conv_rhs => rw [if_neg (fun h => hw1 h.1)]
      refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun w₂ _ => ?_
      have hket0 : r8_ket0Anc a w₁ = 0 := by simp [r8_ket0Anc, hw1]
      simp [hket0]
  simp_rw [h1]
  by_cases hy1 : (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false)
  · by_cases hy2 : (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false)
    · simp only [hy1, hy2, and_self, and_true, r8_ket0Anc, ↓reduceIte, star_one, mul_one]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single (fun _ : Fin a => false)]
      · simp
      · intro w₁ _ hw₁; simp [hw₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hy2, r8_ket0Anc]
  · simp [hy1, r8_ket0Anc]

private theorem r8_phaseHalving_wrapper
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    {N m_ref : ℕ} (emb : Fin (4 + a_P) ↪ Fin N) (θ : ℝ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (h0 : r8_HasPureWire (emb 0) (resourceVec θ) σ)
    (h2 : r8_HasPureWire (emb 2) plusVec σ)
    (h3 : r8_HasPureWire (emb 3) (basisVec false) σ)
    (hscr : ∀ r : Fin a_P, r8_HasPureWire (emb (Fin.natAdd 4 r)) (basisVec false) σ) :
    r8_traceAndSetAll a_P (fun r => emb (Fin.natAdd 4 r)) (basisVec false)
      ((r8_liftAdaptiveUniv emb (P.run θ)).channelRef m_ref σ) =
    r8_unitConj (r8_rotOnWire θ (emb 1))
      (r8_traceAndSetWire (emb 2) (resourceVec θ) σ) := by
  let E := r8_idxEquiv m_ref emb
  let M_ref := r8_refCard m_ref emb
  let emb_c : Fin 4 ↪ Fin (4 + a_P) := ⟨Fin.castAdd a_P, Fin.castAdd_injective 4 a_P⟩
  let emb4 : Fin 4 ↪ Fin N := emb_c.trans emb
  have hsub_inj : ∀ A B : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ,
      A.submatrix E.symm E.symm = B.submatrix E.symm E.symm → A = B := by
    intro A B h
    ext p₁ p₂
    have h' := congrFun (congrFun h (E p₁)) (E p₂)
    simpa [E, Matrix.submatrix_apply] using h'
  apply hsub_inj
  rw [r8_traceAndSetAll_submatrix emb a_P (Fin.natAdd 4) (basisVec false),
    r8_liftAdaptiveUniv_channelRef_submatrix]
  rw [r8_traceAndSetAll_natAdd_eq]
  let τ : Matrix (Fin M_ref × Qubits (4 + a_P)) (Fin M_ref × Qubits (4 + a_P)) ℂ :=
    σ.submatrix E.symm E.symm
  have hτ_scr : ∀ r : Fin a_P, r8_HasPureWire (Fin.natAdd 4 r) (basisVec false) τ := by
    intro r
    dsimp only [τ, r8_HasPureWire]
    rw [← r8_traceAndSetWire_submatrix emb (Fin.natAdd 4 r) (basisVec false) σ, hscr r]
  have hτ_eq : τ = r8_tensorAncVec (r8_ket0Anc a_P) (r8_partialTraceAnc τ) := by
    rw [← r8_traceAndSetAll_natAdd_eq]
    exact (r8_traceAndSetAll_of_hasPureWire a_P (Fin.natAdd 4) (basisVec false) τ hτ_scr).symm
  let ρ₄ : Matrix (Fin M_ref × Qubits 4) (Fin M_ref × Qubits 4) ℂ := r8_partialTraceAnc τ
  have hρ4_3 : r8_HasPureWire (3 : Fin 4) (basisVec false) ρ₄ := by
    refine r8_partialTraceAnc_hasPureWire_last a_P τ ?_
    dsimp only [τ, r8_HasPureWire]
    have h3_eq : Fin.castAdd a_P (3 : Fin 4) = (3 : Fin (4 + a_P)) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + a_P)])
    rw [h3_eq, ← r8_traceAndSetWire_submatrix emb 3 (basisVec false) σ, h3]
  let ρ₃ : Matrix (Fin M_ref × Qubits 3) (Fin M_ref × Qubits 3) ℂ :=
    Matrix.of fun p₁ p₂ => ρ₄ (p₁.1, Fin.snoc p₁.2 false) (p₂.1, Fin.snoc p₂.2 false)
  have hzero : zeroLast ρ₃ = ρ₄ := r8_zeroLast_eq_of_hasPureWire ρ₄ hρ4_3
  have hdata_eq : r8_partialTraceAnc ((P.run θ).channelRef M_ref τ) =
      r8_unitConj (phaseHalving θ).unitary ρ₄ := by
    calc r8_partialTraceAnc ((P.run θ).channelRef M_ref τ)
        = r8_partialTraceAnc ((P.run θ).channelRef M_ref (r8_tensorAncVec (r8_ket0Anc a_P) (zeroLast ρ₃))) := by
            rw [hτ_eq, hzero]
      _ = AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) M_ref (zeroLast ρ₃) :=
            (r8s1_dataChannelRef_eq (P.run θ) M_ref (zeroLast ρ₃)).symm
      _ = (asAdaptive (phaseHalving θ)).channelRef M_ref (zeroLast ρ₃) :=
            hP_eq θ M_ref ρ₃
      _ = r8_unitConj (phaseHalving θ).unitary ρ₄ := by
            rw [hzero]
            change (r8_prependCircuit (phaseHalving θ) .done).channelRef M_ref ρ₄ = _
            rw [r8s2_channelRef_prependCircuit]
            simp [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  rw [hdata_eq, r8_tensorAncVec_ket0_unitConj_embedOp, ← hτ_eq]
  change (r8_unitConj (embedOp (phaseHalving θ).unitary emb_c) (σ.submatrix E.symm E.symm)) = _
  rw [← r8_unitConj_embedOp_submatrix emb_c emb (phaseHalving θ).unitary σ]
  have hemb4_0 : emb4 0 = emb 0 := rfl
  have hemb4_1 : emb4 1 = emb 1 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 1 < 4 + a_P)]))
  have hemb4_2 : emb4 2 = emb 2 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 2 < 4 + a_P)]))
  have hemb4_3 : emb4 3 = emb 3 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + a_P)]))
  have h_ph := r8s2_phaseHalving_on_embed4 N m_ref emb4 θ σ
    (by rw [hemb4_0]; exact h0)
    (by rw [hemb4_2]; exact h2)
    (by rw [hemb4_3]; exact h3)
  rw [hemb4_1, hemb4_2] at h_ph
  rw [h_ph]

private noncomputable def r8_inlineQuery {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N) :
    AdaptiveCircuit CliffordTS N :=
  match Q with
  | .stop => cont c bank
  | .gate g rest =>
      .gate ⟨g.gate, g.mem, g.wires.trans emb⟩ (r8_inlineQuery rest emb oracleFn c bank cont)
  | .oracle w rest =>
      oracleFn (emb w) c bank (fun c' bank' => r8_inlineQuery rest emb oracleFn c' bank' cont)
  | .measure w rest =>
      .measure (emb w) (fun b => r8_inlineQuery (rest b) emb oracleFn c bank cont)

open Classical in
private theorem r8_inlineQuery_budget0_maxCountIn {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N) :
    ∀ (t : ℕ), Q.budget 0 t →
      (r8_inlineQuery Q emb oracleFn c bank cont).maxCountIn {tGate} ≤
        t + (cont c bank).maxCountIn {tGate} := by
  induction Q with
  | stop =>
      intro t _
      simp [r8_inlineQuery]
  | gate g rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hmem : g.gate ∈ ({tGate} : Set Gate) := hg
        rw [if_pos hmem]
        have hih := ih (t - 1) hbud.2
        omega
      · rw [if_neg hg] at hbud
        have hnmem : g.gate ∉ ({tGate} : Set Gate) := hg
        rw [if_neg hnmem]
        have hih := ih t hbud
        omega
  | oracle w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      exact False.elim (Nat.not_lt_zero 0 hbud.1)
  | measure w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      exact max_le (ih false t (hbud false)) (ih true t (hbud true))

private theorem r8_inlineQuery_budget0_channelRef {k N m_ref : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (θ : ℝ) :
    ∀ (t : ℕ), Q.budget 0 t →
      ∀ (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r8_inlineQuery Q emb oracleFn c bank cont).channelRef m_ref σ =
        (cont c bank).channelRef m_ref
          ((r8_liftAdaptiveUniv emb (Q.run θ)).channelRef m_ref σ) := by
  induction Q with
  | stop =>
      intro t _ σ
      simp [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv,
        AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  | gate g rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv]
      rw [r8s2_channelRef_gate, r8s2_channelRef_gate]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        exact ih (t - 1) hbud.2 _
      · rw [if_neg hg] at hbud
        exact ih t hbud _
  | oracle w rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      exact False.elim (Nat.not_lt_zero 0 hbud.1)
  | measure w rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv]
      rw [r8s2_channelRef_measure, r8s2_channelRef_measure, r8s1_channelRef_add]
      rw [ih false t (hbud false), ih true t (hbud true)]

private theorem r8_inlineQuery_budget1_maxCountIn {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (pot : ℕ → Bank → ℕ)
    (horac : ∀ w (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N) (T_rem : ℕ),
      (∀ c' b', (k₀ c' b').maxCountIn {tGate} ≤ T_rem + pot c' b') →
      (oracleFn w c bank k₀).maxCountIn {tGate} ≤ T_rem + pot c bank) :
    ∀ (t : ℕ) (T_rem : ℕ), Q.budget 1 t →
      (∀ c' b', (cont c' b').maxCountIn {tGate} ≤ T_rem + pot c' b') →
      (r8_inlineQuery Q emb oracleFn c bank cont).maxCountIn {tGate} ≤
        t + T_rem + pot c bank := by
  induction Q with
  | stop =>
      intro t _ hbud _
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hmem : g.gate ∈ ({tGate} : Set Gate) := hg
        rw [if_pos hmem]
        have hih := ih (t - 1) T_rem hbud.2 hcont
        omega
      · rw [if_neg hg] at hbud
        have hnmem : g.gate ∉ ({tGate} : Set Gate) := hg
        rw [if_neg hnmem]
        have hih := ih t T_rem hbud hcont
        omega
  | oracle w rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery]
      have hk0 : ∀ c' b', (r8_inlineQuery rest emb oracleFn c' b' cont).maxCountIn {tGate} ≤
          (t + T_rem) + pot c' b' := by
        intro c' b'
        have h0 := r8_inlineQuery_budget0_maxCountIn rest emb oracleFn c' b' cont t hbud.2
        have hc := hcont c' b'
        omega
      exact horac (emb w) _ (t + T_rem) hk0
  | measure w rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      exact max_le (ih false t T_rem (hbud false) hcont) (ih true t T_rem (hbud true) hcont)

private lemma r8_sync_comm_liftAdaptiveUniv {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (sync : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
      Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (hadd : ∀ X Y, sync (X + Y) = sync X + sync Y)
    (hgate : ∀ {r : ℕ} (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin k) X,
      sync (r8_unitConj (embedOp M (w.trans emb)) X) =
        r8_unitConj (embedOp M (w.trans emb)) (sync X))
    (hproj : ∀ (q : Fin k) (b : Bool) X,
      sync (r8_unitConj (AdaptiveCircuit.proj (emb q) b) X) =
        r8_unitConj (AdaptiveCircuit.proj (emb q) b) (sync X))
    (B : AdaptiveCircuit Set.univ k)
    (X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r8_liftAdaptiveUniv emb B).channelRef m_ref (sync X) =
      sync ((r8_liftAdaptiveUniv emb B).channelRef m_ref X) := by
  induction B generalizing X with
  | done => simp [r8_liftAdaptiveUniv, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  | gate g next ih =>
      dsimp only [r8_liftAdaptiveUniv]
      rw [r8s2_channelRef_gate, r8s2_channelRef_gate, ← hgate g.gate.mat g.wires X]
      exact ih _
  | measure q next ih =>
      dsimp only [r8_liftAdaptiveUniv]
      rw [r8s2_channelRef_measure, r8s2_channelRef_measure]
      rw [← hproj q false X, ← hproj q true X, ih false _, ih true _, ← hadd]

private lemma r8_isDensityOperator_convex_comb {ι : Type} [Fintype ι] [DecidableEq ι]
    {pf pt : ℝ} (hpf : 0 ≤ pf) (hpt : 0 ≤ pt) (hpft : pf + pt = 1)
    {σf σt : Matrix ι ι ℂ}
    (hσf : WildeQIT.IsDensityOperator σf) (hσt : WildeQIT.IsDensityOperator σt) :
    WildeQIT.IsDensityOperator ((pf : ℂ) • σf + (pt : ℂ) • σt) := by
  refine ⟨?_, ?_⟩
  · have hpfC : (0 : ℂ) ≤ (pf : ℂ) := Complex.nonneg_iff.mpr ⟨hpf, rfl⟩
    have hptC : (0 : ℂ) ≤ (pt : ℂ) := Complex.nonneg_iff.mpr ⟨hpt, rfl⟩
    exact (hσf.1.smul hpfC).add (hσt.1.smul hptC)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, hσf.2, hσt.2, mul_one, mul_one, ← Complex.ofReal_add, hpft,
      Complex.ofReal_one]

private lemma r8_list_map_sum_add {α M : Type*} [AddCommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      abel_nf

private lemma r8_list_sum_map_smul {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (l : List α) (c : ℂ) (f : α → M) :
    c • (l.map f).sum = (l.map fun x => c • f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

open Classical in
private theorem r8_inlineQuery_budget1_decomp {k N m_ref : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (θ : ℝ)
    (p_abort : ℝ) (D : List (ℝ × ℕ × Bank))
    (sync : Bank → Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
      Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (hsync_add : ∀ b' X Y, sync b' (X + Y) = sync b' X + sync b' Y)
    (hsync_smul : ∀ b' (a : ℂ) X, sync b' (a • X) = a • sync b' X)
    (hsync_gate : ∀ b' {r : ℕ} (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin k) X,
      sync b' (r8_unitConj (embedOp M (w.trans emb)) X) =
        r8_unitConj (embedOp M (w.trans emb)) (sync b' X))
    (hsync_proj : ∀ b' (q : Fin k) (b : Bool) X,
      sync b' (r8_unitConj (AdaptiveCircuit.proj (emb q) b) X) =
        r8_unitConj (AdaptiveCircuit.proj (emb q) b) (sync b' X))
    (Inv : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ → Prop)
    (hInv_gate : ∀ (g : GateApp CliffordTS k) X, Inv X →
      Inv (r8_unitConj (embedOp g.gate.mat (g.wires.trans emb)) X))
    (hInv_proj : ∀ (q : Fin k) (b : Bool) (p : ℝ) X Y,
      p ≠ 0 → Inv X → r8_unitConj (AdaptiveCircuit.proj (emb q) b) X = (p : ℂ) • Y → Inv Y)
    (horac : ∀ (w : Fin k) (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      WildeQIT.IsDensityOperator σ → Inv σ →
      ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
        (oracleFn (emb w) c bank k₀).channelRef m_ref σ =
          (p_abort : ℂ) • σ_err +
            (D.map fun e => (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
              (r8_unitConj (r8_rotOnWire (2 * θ) (emb w)) (sync e.2.2 σ))).sum) :
    ∀ (t : ℕ), Q.budget 1 t →
      ∀ (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        WildeQIT.IsDensityOperator σ → Inv σ →
        ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
          (r8_inlineQuery Q emb oracleFn c bank cont).channelRef m_ref σ =
            (p_abort : ℂ) • σ_err +
              (D.map fun e => (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                (sync e.2.2 ((r8_liftAdaptiveUniv emb (Q.run θ)).channelRef m_ref σ))).sum := by
  induction Q with
  | stop =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv]
      rw [r8s2_channelRef_gate, r8s2_channelRef_gate]
      have hU : embedOp g.gate.mat (g.wires.trans emb) ∈ Matrix.unitaryGroup (Qubits N) ℂ :=
        r8s1_embedOp_isUnitary (r8s1_cliffordTS_isUnitary g.gate g.mem) (g.wires.trans emb)
      let σ' := r8_unitConj (embedOp g.gate.mat (g.wires.trans emb)) σ
      have hσ' : WildeQIT.IsDensityOperator σ' := r8s2_unitConj_isDensityOperator hU hσ
      have hInv' : Inv σ' := hInv_gate g σ hInv
      have ht' : rest.budget 1 (if g.gate = tGate then t - 1 else t) := by
        by_cases hg : g.gate = tGate
        · rw [if_pos hg] at hbud ⊢; exact hbud.2
        · rw [if_neg hg] at hbud ⊢; exact hbud
      exact ih _ ht' σ' hσ' hInv'
  | oracle w rest _ =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv]
      obtain ⟨σ_err, hσ_err, hdec⟩ :=
        horac w (fun c' bank' => r8_inlineQuery rest emb oracleFn c' bank' cont) σ hσ hInv
      refine ⟨σ_err, hσ_err, ?_⟩
      rw [hdec]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      congr 1
      rw [r8_inlineQuery_budget0_channelRef rest emb oracleFn e.2.1 e.2.2 cont θ t hbud.2]
      rw [r8s2_channelRef_gate]
      congr 1
      have hcomm := r8_sync_comm_liftAdaptiveUniv emb (sync e.2.2) (hsync_add e.2.2)
        (hsync_gate e.2.2) (hsync_proj e.2.2) (rest.run θ)
        (r8_unitConj (r8_rotOnWire (2 * θ) (emb w)) σ)
      have hgate_rot :
          r8_unitConj (embedOp (app1 (rot (2 * θ)) (Set.mem_univ _) w).gate.mat
            ((app1 (rot (2 * θ)) (Set.mem_univ _) w).wires.trans emb)) σ =
          r8_unitConj (r8_rotOnWire (2 * θ) (emb w)) σ := rfl
      rw [hgate_rot, ← hcomm]
      congr 1
      exact (hsync_gate e.2.2 (r := 1) (Gate.ofMatrix1 (rot (2 * θ))).mat
        ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩ σ).symm
  | measure w rest ih =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, HalvingQuery.run, r8_liftAdaptiveUniv]
      rcases r8s1_proj_decomp_density (emb w) hσ with
        ⟨pf, pt, σf, σt, hpf0, hpt0, hpft, hσf, hσt, hdecf, hdect⟩
      change r8_unitConj (AdaptiveCircuit.proj (emb w) false) σ = (pf : ℂ) • σf at hdecf
      change r8_unitConj (AdaptiveCircuit.proj (emb w) true) σ = (pt : ℂ) • σt at hdect
      have hbr : ∀ (b : Bool) (p : ℝ) (σb : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
          WildeQIT.IsDensityOperator σb →
          r8_unitConj (AdaptiveCircuit.proj (emb w) b) σ = (p : ℂ) • σb →
          ∃ σ_err_b, WildeQIT.IsDensityOperator σ_err_b ∧
            (r8_inlineQuery (rest b) emb oracleFn c bank cont).channelRef m_ref ((p : ℂ) • σb) =
              (p : ℂ) • ((p_abort : ℂ) • σ_err_b +
                (D.map fun e => (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                  (sync e.2.2 ((r8_liftAdaptiveUniv emb ((rest b).run θ)).channelRef m_ref σb))).sum) := by
        intro b p σb hσb hdecb
        by_cases hp0 : p = 0
        · refine ⟨σ, hσ, ?_⟩
          rw [hp0]
          simp [AdaptiveCircuit.channelRef]
        · have hInvb : Inv σb := hInv_proj w b p σ σb hp0 hInv hdecb
          obtain ⟨σ_err_b, hσ_err_b, hih⟩ := ih b t (hbud b) σb hσb hInvb
          refine ⟨σ_err_b, hσ_err_b, ?_⟩
          rw [r8s2_channelRef_smul, hih]
      obtain ⟨σ_err_f, hσ_err_f, hres_f⟩ := hbr false pf σf hσf hdecf
      obtain ⟨σ_err_t, hσ_err_t, hres_t⟩ := hbr true pt σt hσt hdect
      refine ⟨(pf : ℂ) • σ_err_f + (pt : ℂ) • σ_err_t,
        r8_isDensityOperator_convex_comb hpf0 hpt0 hpft hσ_err_f hσ_err_t, ?_⟩
      rw [r8s2_channelRef_measure, hdecf, hdect, hres_f, hres_t]
      rw [smul_add, smul_add, smul_comm (pf : ℂ) (p_abort : ℂ) σ_err_f,
        smul_comm (pt : ℂ) (p_abort : ℂ) σ_err_t,
        r8_list_sum_map_smul, r8_list_sum_map_smul]
      have hadd_main :
          ((p_abort : ℂ) • ((pf : ℂ) • σ_err_f) +
            (D.map fun e => (pf : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r8_liftAdaptiveUniv emb ((rest false).run θ)).channelRef m_ref σf)))).sum) +
          ((p_abort : ℂ) • ((pt : ℂ) • σ_err_t) +
            (D.map fun e => (pt : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r8_liftAdaptiveUniv emb ((rest true).run θ)).channelRef m_ref σt)))).sum) =
          (p_abort : ℂ) • ((pf : ℂ) • σ_err_f + (pt : ℂ) • σ_err_t) +
            ((D.map fun e => (pf : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r8_liftAdaptiveUniv emb ((rest false).run θ)).channelRef m_ref σf)))).sum +
             (D.map fun e => (pt : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r8_liftAdaptiveUniv emb ((rest true).run θ)).channelRef m_ref σt)))).sum) := by
        rw [smul_add]
        abel
      rw [hadd_main, r8_list_map_sum_add]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      rw [smul_comm (pf : ℂ) (e.1 : ℂ), smul_comm (pt : ℂ) (e.1 : ℂ), ← smul_add]
      congr 1
      rw [← r8s2_channelRef_smul, ← r8s2_channelRef_smul, ← r8s1_channelRef_add,
        ← hsync_smul, ← hsync_smul, ← hsync_add,
        ← r8s2_channelRef_smul, ← r8s2_channelRef_smul,
        ← hdecf, ← hdect]
      congr 2
      symm
      exact r8s2_channelRef_measure (emb w) (fun b => r8_liftAdaptiveUniv emb ((rest b).run θ)) m_ref σ

end Remark8Step3Halving
section Remark8Step4Grid

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### 2-adic depth and grid angles on Fin (2 ^ b) -/

def r8_pow2Div : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (k + 1) % 2 = 0 then r8_pow2Div ((k + 1) / 2) + 1 else 0

theorem r8_pow2Div_dvd : ∀ k : ℕ, 2 ^ r8_pow2Div k ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => simp [r8_pow2Div]
      | succ m =>
          by_cases he : (m + 1) % 2 = 0
          · rw [r8_pow2Div, if_pos he]
            have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
            have hsub := ih ((m + 1) / 2) hlt
            rw [pow_succ']
            have hm : m + 1 = 2 * ((m + 1) / 2) := by omega
            conv_rhs => rw [hm]
            exact Nat.mul_dvd_mul_left 2 hsub
          · rw [r8_pow2Div, if_neg he, pow_zero]
            exact one_dvd _

theorem r8_not_pow2Div_succ_dvd : ∀ {k : ℕ}, k ≠ 0 → ¬ 2 ^ (r8_pow2Div k + 1) ∣ k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => exact absurd rfl hk
      | succ m =>
          by_cases he : (m + 1) % 2 = 0
          · rw [r8_pow2Div, if_pos he]
            have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
            have hne : (m + 1) / 2 ≠ 0 := by omega
            have hsub := ih ((m + 1) / 2) hlt hne
            have hm : m + 1 = 2 * ((m + 1) / 2) := by omega
            intro hdvd
            rw [pow_succ'] at hdvd
            conv_rhs at hdvd => rw [hm]
            exact hsub ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd)
          · rw [r8_pow2Div, if_neg he, zero_add, pow_one]
            omega

theorem r8_pow2Div_eq_iff {k r : ℕ} (hk : k ≠ 0) :
    r8_pow2Div k = r ↔ 2 ^ r ∣ k ∧ ¬ 2 ^ (r + 1) ∣ k := by
  constructor
  · rintro rfl
    exact ⟨r8_pow2Div_dvd k, r8_not_pow2Div_succ_dvd hk⟩
  · rintro ⟨hd1, hd2⟩
    rcases lt_trichotomy (r8_pow2Div k) r with hlt | heq | hgt
    · have hle : r8_pow2Div k + 1 ≤ r := hlt
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 hle) hd1) (r8_not_pow2Div_succ_dvd hk)
    · exact heq
    · have hle : r + 1 ≤ r8_pow2Div k := hgt
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 hle) (r8_pow2Div_dvd k)) hd2

theorem r8_dvd_mod_iff {a b c : ℕ} (hab : a ∣ b) : a ∣ c % b ↔ a ∣ c := by
  have hdiv : c % b + b * (c / b) = c := Nat.mod_add_div c b
  constructor
  · intro h
    rw [← hdiv]
    exact Nat.dvd_add h (dvd_mul_of_dvd_left hab _)
  · intro h
    have hmul : a ∣ b * (c / b) := dvd_mul_of_dvd_left hab _
    exact (Nat.dvd_add_left hmul).mp (by rwa [hdiv])

def r8_dbl (b : ℕ) (j : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨(2 * j.1) % 2 ^ b, Nat.mod_lt _ (pow_pos (by omega) b)⟩

def r8_depth (b : ℕ) (j : Fin (2 ^ b)) : ℕ :=
  if 2 ^ (b - 2) ∣ j.1 then 0 else (b - 2) - r8_pow2Div j.1

theorem r8_depth_le (b : ℕ) (j : Fin (2 ^ b)) : r8_depth b j ≤ b - 2 := by
  dsimp only [r8_depth]
  split_ifs <;> omega

theorem r8_depth_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) (j : Fin (2 ^ b)) :
    r8_depth b j = 0 ↔ 2 ^ (b - 2) ∣ j.1 := by
  dsimp only [r8_depth]
  constructor
  · intro h
    by_cases hd : 2 ^ (b - 2) ∣ j.1
    · exact hd
    · rw [if_neg hd] at h
      have hj0 : j.1 ≠ 0 := by intro hz; rw [hz] at hd; exact hd (dvd_zero _)
      have hle : b - 2 ≤ r8_pow2Div j.1 := by omega
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 hle) (r8_pow2Div_dvd j.1)) hd
  · intro hd
    rw [if_pos hd]

theorem r8_depth_lt_of_ne_zero {b : ℕ} (_hb : 2 ≤ b) {j : Fin (2 ^ b)} (hnd : ¬ 2 ^ (b - 2) ∣ j.1) :
    r8_pow2Div j.1 < b - 2 := by
  by_contra hge
  push Not at hge
  exact hnd (dvd_trans (Nat.pow_dvd_pow 2 hge) (r8_pow2Div_dvd j.1))

theorem r8_depth_dbl_eq_pred {b : ℕ} (hb : 2 ≤ b) {j : Fin (2 ^ b)} {r' : ℕ}
    (hr : r8_depth b j = r' + 1) :
    r8_depth b (r8_dbl b j) = r' := by
  have hnd : ¬ 2 ^ (b - 2) ∣ j.1 := by
    rw [← r8_depth_eq_zero_iff hb j, hr]
    omega
  have hj0 : j.1 ≠ 0 := by intro hz; rw [hz] at hnd; exact hnd (dvd_zero _)
  have hs_lt : r8_pow2Div j.1 < b - 2 := r8_depth_lt_of_ne_zero hb hnd
  have hr_eq : (b - 2) - r8_pow2Div j.1 = r' + 1 := by
    simpa [r8_depth, hnd] using hr
  by_cases hd2 : 2 ^ (b - 2) ∣ (r8_dbl b j).1
  · have hmod := (r8_dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : b - 2 ≤ b))).mp hd2
    have hm1 : ¬ 2 ^ (r8_pow2Div j.1 + 2) ∣ 2 * j.1 := by
      rw [pow_succ']
      intro hd
      exact r8_not_pow2Div_succ_dvd hj0 ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd)
    have hle : r8_pow2Div j.1 + 1 ≤ b - 2 := by omega
    have hlt2 : ¬ b - 2 ≥ r8_pow2Div j.1 + 2 := by
      intro hge
      exact hm1 (dvd_trans (Nat.pow_dvd_pow 2 hge) hmod)
    have hs1 : r8_pow2Div j.1 + 1 = b - 2 := by omega
    have hr0 : r' = 0 := by omega
    rw [hr0, r8_depth_eq_zero_iff hb]
    exact hd2
  · have hm_ne : (r8_dbl b j).1 ≠ 0 := by
      intro hz; rw [hz] at hd2; exact hd2 (dvd_zero _)
    have hs1_dvd : 2 ^ (r8_pow2Div j.1 + 1) ∣ (r8_dbl b j).1 := by
      rw [r8_dbl, r8_dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : r8_pow2Div j.1 + 1 ≤ b))]
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 (r8_pow2Div_dvd j.1)
    have hs2_ndvd : ¬ 2 ^ (r8_pow2Div j.1 + 2) ∣ (r8_dbl b j).1 := by
      rw [r8_dbl, r8_dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : r8_pow2Div j.1 + 2 ≤ b))]
      rw [pow_succ']
      intro hd
      exact r8_not_pow2Div_succ_dvd hj0 ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd)
    have hpow : r8_pow2Div (r8_dbl b j).1 = r8_pow2Div j.1 + 1 :=
      (r8_pow2Div_eq_iff hm_ne).mpr ⟨hs1_dvd, hs2_ndvd⟩
    dsimp only [r8_depth]
    rw [if_neg hd2, hpow]
    omega

noncomputable def r8_θgrid (b : ℕ) (j : Fin (2 ^ b)) : ℝ :=
  (j.1 : ℝ) * (2 * Real.pi / ((2 ^ b : ℕ) : ℝ))

theorem r8_rot_two_θgrid (b : ℕ) (j : Fin (2 ^ b)) :
    rot (2 * r8_θgrid b j) = rot (r8_θgrid b (r8_dbl b j)) := by
  have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hdiv : (2 * j.1) % 2 ^ b + 2 ^ b * ((2 * j.1) / 2 ^ b) = 2 * j.1 := Nat.mod_add_div _ _
  have hdivR : (((2 * j.1) % 2 ^ b : ℕ) : ℝ) + (2 : ℝ) ^ b * (((2 * j.1) / 2 ^ b : ℕ) : ℝ) =
      2 * (j.1 : ℝ) := by
    have h0 : (((2 * j.1) % 2 ^ b : ℕ) : ℝ) + ((2 ^ b : ℕ) : ℝ) * (((2 * j.1) / 2 ^ b : ℕ) : ℝ) =
        2 * (j.1 : ℝ) := by exact_mod_cast hdiv
    simpa using h0
  have hEq : 2 * r8_θgrid b j = r8_θgrid b (r8_dbl b j) +
      2 * Real.pi * (((((2 * j.1) / 2 ^ b : ℕ) : ℤ) : ℝ)) := by
    rw [Int.cast_natCast]
    calc 2 * r8_θgrid b j
        = (2 * (j.1 : ℝ)) * (2 * Real.pi / (2 : ℝ) ^ b) := by
          dsimp only [r8_θgrid]; push_cast; ring
      _ = ((((2 * j.1) % 2 ^ b : ℕ) : ℝ) + (2 : ℝ) ^ b * (((2 * j.1) / 2 ^ b : ℕ) : ℝ)) *
            (2 * Real.pi / (2 : ℝ) ^ b) := by
          rw [hdivR]
      _ = r8_θgrid b (r8_dbl b j) + 2 * Real.pi * (((2 * j.1) / 2 ^ b : ℕ) : ℝ) := by
          dsimp only [r8_θgrid, r8_dbl]; push_cast; field_simp [h2b_ne]
  exact r8s2_rot_eq_of_sub_two_pi_int _ hEq

theorem r8_rotOnWire_two_θgrid {N : ℕ} (b : ℕ) (j : Fin (2 ^ b)) (q : Fin N) :
    r8_rotOnWire (2 * r8_θgrid b j) q = r8_rotOnWire (r8_θgrid b (r8_dbl b j)) q := by
  unfold r8_rotOnWire
  rw [r8_rot_two_θgrid]

theorem r8_θgrid_base_eq {b : ℕ} (hb : 2 ≤ b) {j : Fin (2 ^ b)}
    (hdvd : 2 ^ (b - 2) ∣ j.1) :
    r8_θgrid b j = ((j.1 / 2 ^ (b - 2) : ℕ) : ℝ) * (Real.pi / 2) := by
  have hpow : 2 ^ b = 2 ^ (b - 2) * 4 := by
    have hsub : b = (b - 2) + 2 := by omega
    conv_lhs => rw [hsub, pow_add]
    norm_num
  have hj : j.1 = 2 ^ (b - 2) * (j.1 / 2 ^ (b - 2)) := (Nat.mul_div_cancel' hdvd).symm
  have hpowR : ((2 ^ b : ℕ) : ℝ) = ((2 ^ (b - 2) : ℕ) : ℝ) * 4 := by exact_mod_cast hpow
  have hjR : (j.1 : ℝ) = ((2 ^ (b - 2) : ℕ) : ℝ) * ((j.1 / 2 ^ (b - 2) : ℕ) : ℝ) := by
    exact_mod_cast hj
  have hpow_ne : ((2 ^ (b - 2) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (pow_pos (by omega : 0 < 2) (b - 2)).ne'
  dsimp only [r8_θgrid]
  rw [hpowR, hjR]
  field_simp [hpow_ne]
  ring

/-! ### Bank layout and wire embeddings -/

def r8_L (b : ℕ) : ℕ := 2 ^ b + 2 ^ b
def r8_M (b a_P : ℕ) : ℕ := 2 ^ b * (1 + a_P) + 3
def r8_a (b a_P : ℕ) : ℕ := r8_L b + r8_M b a_P
abbrev r8_N (n b a_P : ℕ) : ℕ := n + r8_a b a_P

theorem r8_L_pos (b : ℕ) : 1 ≤ r8_L b := by
  have hp : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
  unfold r8_L; omega

theorem r8_two_le_M (b a_P : ℕ) : 2 ≤ r8_M b a_P := by
  unfold r8_M; omega

def r8_dataWire {n b a_P : ℕ} (q : Fin n) : Fin (r8_N n b a_P) :=
  Fin.castAdd (r8_a b a_P) q

def r8_catAnc (b a_P : ℕ) (v : Fin (2 ^ b)) : Fin (r8_a b a_P) :=
  Fin.castAdd (r8_M b a_P) (Fin.castAdd (2 ^ b) v)

def r8_spareAnc (b a_P : ℕ) (v : Fin (2 ^ b)) : Fin (r8_a b a_P) :=
  Fin.castAdd (r8_M b a_P) (Fin.natAdd (2 ^ b) v)

def r8_scratchAnc (b a_P : ℕ) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) : Fin (r8_a b a_P) :=
  ⟨r8_L b + (v.1 * (1 + a_P) + k.1), by
    have hv : v.1 + 1 ≤ 2 ^ b := v.2
    have hk : k.1 < 1 + a_P := k.2
    have hmul : v.1 * (1 + a_P) + (1 + a_P) ≤ 2 ^ b * (1 + a_P) := by
      calc v.1 * (1 + a_P) + (1 + a_P)
          = (v.1 + 1) * (1 + a_P) := by ring
        _ ≤ 2 ^ b * (1 + a_P) := Nat.mul_le_mul_right _ hv
    unfold r8_a r8_M; omega⟩

def r8_coinAnc (b a_P : ℕ) : Fin (r8_a b a_P) :=
  ⟨r8_L b + 2 ^ b * (1 + a_P), by unfold r8_a r8_M; omega⟩

def r8_catWire (n b a_P : ℕ) (v : Fin (2 ^ b)) : Fin (r8_N n b a_P) :=
  Fin.natAdd n (r8_catAnc b a_P v)

def r8_spareWire (n b a_P : ℕ) (v : Fin (2 ^ b)) : Fin (r8_N n b a_P) :=
  Fin.natAdd n (r8_spareAnc b a_P v)

def r8_scratchWire (n b a_P : ℕ) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) : Fin (r8_N n b a_P) :=
  Fin.natAdd n (r8_scratchAnc b a_P v k)

def r8_coinWire (n b a_P : ℕ) : Fin (r8_N n b a_P) :=
  Fin.natAdd n (r8_coinAnc b a_P)

@[simp] theorem r8_dataWire_val {n b a_P : ℕ} (q : Fin n) :
    (r8_dataWire (b := b) (a_P := a_P) q).1 = q.1 := rfl

@[simp] theorem r8_catWire_val (n b a_P : ℕ) (v : Fin (2 ^ b)) :
    (r8_catWire n b a_P v).1 = n + v.1 := rfl

@[simp] theorem r8_spareWire_val (n b a_P : ℕ) (v : Fin (2 ^ b)) :
    (r8_spareWire n b a_P v).1 = n + 2 ^ b + v.1 := by
  change n + (2 ^ b + v.1) = n + 2 ^ b + v.1; omega

@[simp] theorem r8_scratchWire_val (n b a_P : ℕ) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    (r8_scratchWire n b a_P v k).1 = n + r8_L b + (v.1 * (1 + a_P) + k.1) := by
  change n + (r8_L b + (v.1 * (1 + a_P) + k.1)) = _; omega

@[simp] theorem r8_coinWire_val (n b a_P : ℕ) :
    (r8_coinWire n b a_P).1 = n + r8_L b + 2 ^ b * (1 + a_P) := by
  change n + (r8_L b + 2 ^ b * (1 + a_P)) = _; omega

theorem r8_catWire_inj {n b a_P : ℕ} {v₁ v₂ : Fin (2 ^ b)}
    (h : r8_catWire n b a_P v₁ = r8_catWire n b a_P v₂) : v₁ = v₂ := by
  have hv := congrArg Fin.val h; simp only [r8_catWire_val] at hv
  exact Fin.ext (by omega)

theorem r8_spareWire_inj {n b a_P : ℕ} {v₁ v₂ : Fin (2 ^ b)}
    (h : r8_spareWire n b a_P v₁ = r8_spareWire n b a_P v₂) : v₁ = v₂ := by
  have hv := congrArg Fin.val h; simp only [r8_spareWire_val] at hv
  exact Fin.ext (by omega)

theorem r8_scratchWire_inj {n b a_P : ℕ} {v₁ v₂ : Fin (2 ^ b)} {k₁ k₂ : Fin (1 + a_P)}
    (h : r8_scratchWire n b a_P v₁ k₁ = r8_scratchWire n b a_P v₂ k₂) : v₁ = v₂ ∧ k₁ = k₂ := by
  have hv := congrArg Fin.val h; simp only [r8_scratchWire_val] at hv
  have hk1 : k₁.1 < 1 + a_P := k₁.2
  have hk2 : k₂.1 < 1 + a_P := k₂.2
  have heq : v₁.1 * (1 + a_P) + k₁.1 = v₂.1 * (1 + a_P) + k₂.1 := by omega
  have hv_eq : v₁.1 = v₂.1 := by nlinarith
  have hk_eq : k₁.1 = k₂.1 := by rw [hv_eq] at heq; omega
  exact ⟨Fin.ext hv_eq, Fin.ext hk_eq⟩

theorem r8_scratchWire_lt_coin (n b a_P : ℕ) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    (r8_scratchWire n b a_P v k).1 < (r8_coinWire n b a_P).1 := by
  have hv : v.1 + 1 ≤ 2 ^ b := v.2
  have hk : k.1 < 1 + a_P := k.2
  have hmul : v.1 * (1 + a_P) + (1 + a_P) ≤ 2 ^ b * (1 + a_P) := by
    calc v.1 * (1 + a_P) + (1 + a_P) = (v.1 + 1) * (1 + a_P) := by ring
      _ ≤ 2 ^ b * (1 + a_P) := Nat.mul_le_mul_right _ hv
  simp only [r8_scratchWire_val, r8_coinWire_val]; omega

theorem r8_dataWire_ne_cat (n b a_P : ℕ) (q : Fin n) (v : Fin (2 ^ b)) :
    r8_dataWire (b := b) (a_P := a_P) q ≠ r8_catWire n b a_P v := by
  intro h; have := congrArg Fin.val h; have := q.2
  simp only [r8_dataWire_val, r8_catWire_val] at *; omega

theorem r8_dataWire_ne_spare (n b a_P : ℕ) (q : Fin n) (v : Fin (2 ^ b)) :
    r8_dataWire (b := b) (a_P := a_P) q ≠ r8_spareWire n b a_P v := by
  intro h; have := congrArg Fin.val h; have := q.2
  simp only [r8_dataWire_val, r8_spareWire_val] at *; omega

theorem r8_dataWire_ne_scratch (n b a_P : ℕ) (q : Fin n) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    r8_dataWire (b := b) (a_P := a_P) q ≠ r8_scratchWire n b a_P v k := by
  intro h; have := congrArg Fin.val h; have := q.2
  simp only [r8_dataWire_val, r8_scratchWire_val] at *; omega

theorem r8_dataWire_ne_coin (n b a_P : ℕ) (q : Fin n) :
    r8_dataWire (b := b) (a_P := a_P) q ≠ r8_coinWire n b a_P := by
  intro h; have := congrArg Fin.val h; have := q.2
  simp only [r8_dataWire_val, r8_coinWire_val] at *; omega

theorem r8_catWire_ne_spare (n b a_P : ℕ) (v₁ v₂ : Fin (2 ^ b)) :
    r8_catWire n b a_P v₁ ≠ r8_spareWire n b a_P v₂ := by
  intro h; have := congrArg Fin.val h; have := v₁.2
  simp only [r8_catWire_val, r8_spareWire_val] at *; omega

theorem r8_catWire_ne_scratch (n b a_P : ℕ) (v₁ v₂ : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    r8_catWire n b a_P v₁ ≠ r8_scratchWire n b a_P v₂ k := by
  intro h; have := congrArg Fin.val h; have := v₁.2
  simp only [r8_catWire_val, r8_scratchWire_val, r8_L] at *; omega

theorem r8_catWire_ne_coin (n b a_P : ℕ) (v : Fin (2 ^ b)) :
    r8_catWire n b a_P v ≠ r8_coinWire n b a_P := by
  intro h; have := congrArg Fin.val h; have := v.2
  simp only [r8_catWire_val, r8_coinWire_val, r8_L] at *; omega

theorem r8_spareWire_ne_scratch (n b a_P : ℕ) (v₁ v₂ : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    r8_spareWire n b a_P v₁ ≠ r8_scratchWire n b a_P v₂ k := by
  intro h; have := congrArg Fin.val h; have := v₁.2
  simp only [r8_spareWire_val, r8_scratchWire_val, r8_L] at *; omega

theorem r8_spareWire_ne_coin (n b a_P : ℕ) (v : Fin (2 ^ b)) :
    r8_spareWire n b a_P v ≠ r8_coinWire n b a_P := by
  intro h; have := congrArg Fin.val h; have := v.2
  simp only [r8_spareWire_val, r8_coinWire_val, r8_L] at *; omega

theorem r8_scratchWire_ne_coin (n b a_P : ℕ) (v : Fin (2 ^ b)) (k : Fin (1 + a_P)) :
    r8_scratchWire n b a_P v k ≠ r8_coinWire n b a_P := by
  intro h
  have hlt := r8_scratchWire_lt_coin n b a_P v k
  rw [h] at hlt; exact lt_irrefl _ hlt

def r8_ValidTarget (n b a_P r : ℕ) (w : Fin (r8_N n b a_P)) : Prop :=
  (∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r →
    w ≠ r8_catWire n b a_P v ∧
    w ≠ r8_spareWire n b a_P v ∧
    ∀ k : Fin (1 + a_P), w ≠ r8_scratchWire n b a_P v k) ∧
  w ≠ r8_coinWire n b a_P

theorem r8_validTarget_mono {n b a_P r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {w : Fin (r8_N n b a_P)} (hw : r8_ValidTarget n b a_P r₂ w) :
    r8_ValidTarget n b a_P r₁ w :=
  ⟨fun v hv1 hv2 => hw.1 v hv1 (le_trans hv2 hle), hw.2⟩

theorem r8_validTarget_dataWire (n b a_P r : ℕ) (q : Fin n) :
    r8_ValidTarget n b a_P r (r8_dataWire q) :=
  ⟨fun v _ _ => ⟨r8_dataWire_ne_cat n b a_P q v,
    r8_dataWire_ne_spare n b a_P q v,
    fun k => r8_dataWire_ne_scratch n b a_P q v k⟩,
   r8_dataWire_ne_coin n b a_P q⟩

def r8_emb4P (n b a_P : ℕ) (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P))
    (htarg : target ≠ r8_catWire n b a_P j ∧
             target ≠ r8_spareWire n b a_P j ∧
             ∀ k : Fin (1 + a_P), target ≠ r8_scratchWire n b a_P j k) :
    Fin (4 + a_P) ↪ Fin (r8_N n b a_P) where
  toFun i :=
    if h0 : i.1 = 0 then r8_catWire n b a_P j
    else if h1 : i.1 = 1 then target
    else if h2 : i.1 = 2 then r8_spareWire n b a_P j
    else if h3 : i.1 = 3 then r8_scratchWire n b a_P j ⟨0, by omega⟩
    else r8_scratchWire n b a_P j ⟨i.1 - 3, by have := i.2; omega⟩
  inj' i₁ i₂ h := by
    rcases i₁ with ⟨n₁, hn₁⟩
    rcases i₂ with ⟨n₂, hn₂⟩
    dsimp at h
    rcases n₁ with _ | _ | _ | _ | k₁ <;> rcases n₂ with _ | _ | _ | _ | k₂ <;> simp at h
    · rfl
    · exact absurd h htarg.1.symm
    · exact absurd h (r8_catWire_ne_spare n b a_P j j)
    · exact absurd h (r8_catWire_ne_scratch n b a_P j j _)
    · exact absurd h (r8_catWire_ne_scratch n b a_P j j _)
    · exact absurd h htarg.1
    · rfl
    · exact absurd h htarg.2.1
    · exact absurd h (htarg.2.2 _)
    · exact absurd h (htarg.2.2 _)
    · exact absurd h.symm (r8_catWire_ne_spare n b a_P j j)
    · exact absurd h htarg.2.1.symm
    · rfl
    · exact absurd h (r8_spareWire_ne_scratch n b a_P j j _)
    · exact absurd h (r8_spareWire_ne_scratch n b a_P j j _)
    · exact absurd h.symm (r8_catWire_ne_scratch n b a_P j j _)
    · exact absurd h.symm (htarg.2.2 _)
    · exact absurd h.symm (r8_spareWire_ne_scratch n b a_P j j _)
    · rfl
    · have hv : (0 : ℕ) = k₂ + 1 := congrArg Fin.val (r8_scratchWire_inj h).2
      omega
    · exact absurd h.symm (r8_catWire_ne_scratch n b a_P j j _)
    · exact absurd h.symm (htarg.2.2 _)
    · exact absurd h.symm (r8_spareWire_ne_scratch n b a_P j j _)
    · have hv : k₁ + 1 = 0 := congrArg Fin.val (r8_scratchWire_inj h).2
      omega
    · have hv : k₁ + 1 = k₂ + 1 := congrArg Fin.val (r8_scratchWire_inj h).2
      exact Fin.ext (show k₁ + 1 + 1 + 1 + 1 = k₂ + 1 + 1 + 1 + 1 by omega)

theorem r8_emb4P_0 {n b a_P : ℕ} (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P)) (htarg) :
    r8_emb4P n b a_P j target htarg (0 : Fin (4 + a_P)) = r8_catWire n b a_P j := rfl

theorem r8_emb4P_1 {n b a_P : ℕ} (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P)) (htarg) :
    r8_emb4P n b a_P j target htarg ⟨1, by omega⟩ = target := rfl

theorem r8_emb4P_2 {n b a_P : ℕ} (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P)) (htarg) :
    r8_emb4P n b a_P j target htarg ⟨2, by omega⟩ = r8_spareWire n b a_P j := rfl

theorem r8_emb4P_3 {n b a_P : ℕ} (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P)) (htarg) :
    r8_emb4P n b a_P j target htarg ⟨3, by omega⟩ =
      r8_scratchWire n b a_P j ⟨0, by omega⟩ := rfl

theorem r8_emb4P_natAdd4 {n b a_P : ℕ} (j : Fin (2 ^ b)) (target : Fin (r8_N n b a_P)) (htarg)
    (r : Fin a_P) :
    r8_emb4P n b a_P j target htarg (Fin.natAdd 4 r) =
      r8_scratchWire n b a_P j ⟨r.1 + 1, by omega⟩ := by
  change (if h0 : (4 + r.1) = 0 then r8_catWire n b a_P j
    else if h1 : (4 + r.1) = 1 then target
    else if h2 : (4 + r.1) = 2 then r8_spareWire n b a_P j
    else if h3 : (4 + r.1) = 3 then r8_scratchWire n b a_P j ⟨0, by omega⟩
    else r8_scratchWire n b a_P j ⟨(4 + r.1) - 3, by omega⟩) = _
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  exact congrArg (r8_scratchWire n b a_P j) (Fin.ext (by simp; omega))

theorem r8_validTarget_emb4P {n b a_P r' : ℕ} {j : Fin (2 ^ b)}
    (hj : r8_depth b j = r' + 1) {target : Fin (r8_N n b a_P)}
    (htarg_v : r8_ValidTarget n b a_P (r' + 1) target)
    (htarg : target ≠ r8_catWire n b a_P j ∧
             target ≠ r8_spareWire n b a_P j ∧
             ∀ k : Fin (1 + a_P), target ≠ r8_scratchWire n b a_P j k) :
    ∀ w : Fin (4 + a_P), r8_ValidTarget n b a_P r' (r8_emb4P n b a_P j target htarg w) := by
  intro w
  rcases w with ⟨m, hm⟩
  rcases m with _ | _ | _ | _ | m'
  · refine ⟨fun v _ hv2 => ?_, r8_catWire_ne_coin n b a_P j⟩
    have hvne : j ≠ v := by intro heq; subst heq; omega
    exact ⟨fun h => hvne (r8_catWire_inj h),
      r8_catWire_ne_spare n b a_P j v,
      fun k => r8_catWire_ne_scratch n b a_P j v k⟩
  · exact r8_validTarget_mono (Nat.le_succ r') htarg_v
  · refine ⟨fun v _ hv2 => ?_, r8_spareWire_ne_coin n b a_P j⟩
    have hvne : j ≠ v := by intro heq; subst heq; omega
    exact ⟨(r8_catWire_ne_spare n b a_P v j).symm,
      fun h => hvne (r8_spareWire_inj h),
      fun k => r8_spareWire_ne_scratch n b a_P j v k⟩
  · refine ⟨fun v _ hv2 => ?_, r8_scratchWire_ne_coin n b a_P j _⟩
    have hvne : j ≠ v := by intro heq; subst heq; omega
    exact ⟨(r8_catWire_ne_scratch n b a_P v j _).symm,
      (r8_spareWire_ne_scratch n b a_P v j _).symm,
      fun k h => hvne (r8_scratchWire_inj h).1⟩
  · refine ⟨fun v _ hv2 => ?_, r8_scratchWire_ne_coin n b a_P j _⟩
    have hvne : j ≠ v := by intro heq; subst heq; omega
    exact ⟨(r8_catWire_ne_scratch n b a_P v j _).symm,
      (r8_spareWire_ne_scratch n b a_P v j _).symm,
      fun k h => hvne (r8_scratchWire_inj h).1⟩

/-! ### Bank invariants, emptyCount, and bank synchronization -/

noncomputable def r8_spareVec (b : ℕ) (bank : Fin (2 ^ b) → Bool) (v : Fin (2 ^ b)) : Bool → ℂ :=
  if bank v then resourceVec (r8_θgrid b v) else plusVec

theorem r8_norm_sq_spareVec (b : ℕ) (bank : Fin (2 ^ b) → Bool) (v : Fin (2 ^ b)) :
    ‖r8_spareVec b bank v false‖ ^ 2 + ‖r8_spareVec b bank v true‖ ^ 2 = 1 := by
  dsimp only [r8_spareVec]
  split_ifs
  · exact r8s2_norm_sq_resourceVec _
  · exact r8s2_norm_sq_plusVec

def r8_HasAncStateLe (n b a_P r m_ref : ℕ) (bank : Fin (2 ^ b) → Bool)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
      (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) : Prop :=
  (∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r →
    r8_HasPureWire (r8_catWire n b a_P v) (resourceVec (r8_θgrid b v)) σ) ∧
  (∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r →
    r8_HasPureWire (r8_spareWire n b a_P v) (r8_spareVec b bank v) σ) ∧
  (∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r →
    ∀ k : Fin (1 + a_P), r8_HasPureWire (r8_scratchWire n b a_P v k) (basisVec false) σ) ∧
  r8_HasPureWire (r8_coinWire n b a_P) (basisVec false) σ

theorem r8_hasAncStateLe_mono {n b a_P r₁ r₂ m_ref : ℕ} (hle : r₁ ≤ r₂)
    {bank : Fin (2 ^ b) → Bool}
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (h : r8_HasAncStateLe n b a_P r₂ m_ref bank σ) :
    r8_HasAncStateLe n b a_P r₁ m_ref bank σ :=
  ⟨fun v h1 h2 => h.1 v h1 (le_trans h2 hle),
   fun v h1 h2 => h.2.1 v h1 (le_trans h2 hle),
   fun v h1 h2 => h.2.2.1 v h1 (le_trans h2 hle),
   h.2.2.2⟩

theorem r8_hasAncStateLe_unitConj_of_valid {n b a_P r m_ref k : ℕ}
    {bank : Fin (2 ^ b) → Bool}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin (r8_N n b a_P))
    (hw : ∀ i : Fin k, r8_ValidTarget n b a_P r (w i))
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P r m_ref bank σ) :
    r8_HasAncStateLe n b a_P r m_ref bank (r8_unitConj (embedOp M w) σ) := by
  have hnot_cat : ∀ v, 1 ≤ r8_depth b v → r8_depth b v ≤ r →
      r8_catWire n b a_P v ∉ Set.range w := by
    rintro v h1 h2 ⟨i, hi⟩; exact ((hw i).1 v h1 h2).1 hi
  have hnot_spare : ∀ v, 1 ≤ r8_depth b v → r8_depth b v ≤ r →
      r8_spareWire n b a_P v ∉ Set.range w := by
    rintro v h1 h2 ⟨i, hi⟩; exact ((hw i).1 v h1 h2).2.1 hi
  have hnot_scr : ∀ v, 1 ≤ r8_depth b v → r8_depth b v ≤ r → ∀ k',
      r8_scratchWire n b a_P v k' ∉ Set.range w := by
    rintro v h1 h2 k' ⟨i, hi⟩; exact ((hw i).1 v h1 h2).2.2 k' hi
  have hnot_coin : r8_coinWire n b a_P ∉ Set.range w := by
    rintro ⟨i, hi⟩; exact (hw i).2 hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h1 h2
    dsimp only [r8_HasPureWire]
    rw [← r8s2_traceAndSetWire_unitConj_embedOp M w (hnot_cat v h1 h2), hσ.1 v h1 h2]
  · intro v h1 h2
    dsimp only [r8_HasPureWire]
    rw [← r8s2_traceAndSetWire_unitConj_embedOp M w (hnot_spare v h1 h2), hσ.2.1 v h1 h2]
  · intro v h1 h2 k'
    dsimp only [r8_HasPureWire]
    rw [← r8s2_traceAndSetWire_unitConj_embedOp M w (hnot_scr v h1 h2 k'), hσ.2.2.1 v h1 h2 k']
  · dsimp only [r8_HasPureWire]
    rw [← r8s2_traceAndSetWire_unitConj_embedOp M w hnot_coin, hσ.2.2.2]

theorem r8_hasAncStateLe_proj_of_valid {n b a_P r m_ref : ℕ}
    {bank : Fin (2 ^ b) → Bool} {q : Fin (r8_N n b a_P)}
    (hq : r8_ValidTarget n b a_P r q) (b' : Bool) (p : ℝ) (hp : p ≠ 0)
    {σ τ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P r m_ref bank σ)
    (hdec : r8_unitConj (AdaptiveCircuit.proj q b') σ = (p : ℂ) • τ) :
    r8_HasAncStateLe n b a_P r m_ref bank τ := by
  have hpres : ∀ {w : Fin (r8_N n b a_P)} (hw : w ≠ q) (u : Bool → ℂ),
      r8_HasPureWire w u σ → r8_HasPureWire w u τ := by
    intro w hw u hu
    have hc : (p : ℂ) • r8_traceAndSetWire w u τ = (p : ℂ) • τ := by
      rw [← r8s2_traceAndSetWire_smul, ← hdec,
        ← r8s2_traceAndSetWire_unitConj_proj hw b' u σ, hu]
    exact (smul_right_inj (Complex.ofReal_ne_zero.mpr hp)).mp hc
  exact ⟨fun v h1 h2 => hpres ((hq.1 v h1 h2).1.symm) _ (hσ.1 v h1 h2),
    fun v h1 h2 => hpres ((hq.1 v h1 h2).2.1.symm) _ (hσ.2.1 v h1 h2),
    fun v h1 h2 k => hpres ((hq.1 v h1 h2).2.2 k).symm _ (hσ.2.2.1 v h1 h2 k),
    hpres hq.2.symm _ hσ.2.2.2⟩

theorem r8_hasAncStateLe_update_spare {n b a_P r m_ref : ℕ}
    {bank : Fin (2 ^ b) → Bool} (j : Fin (2 ^ b)) (val : Bool)
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P r m_ref bank σ) :
    r8_HasAncStateLe n b a_P r m_ref (Function.update bank j val)
      (r8_traceAndSetWire (r8_spareWire n b a_P j)
        (r8_spareVec b (Function.update bank j val) j) σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h1 h2
    exact r8s2_hasPureWire_traceAndSet_other (r8_catWire_ne_spare n b a_P v j).symm _ _
      (hσ.1 v h1 h2)
  · intro v h1 h2
    by_cases hvj : v = j
    · subst hvj
      exact r8s2_hasPureWire_traceAndSet_self _ _ (r8_norm_sq_spareVec b _ v) σ
    · have hupd : Function.update bank j val v = bank v := Function.update_of_ne hvj val bank
      have hvec : r8_spareVec b (Function.update bank j val) v = r8_spareVec b bank v := by
        simp [r8_spareVec, hupd]
      rw [hvec]
      exact r8s2_hasPureWire_traceAndSet_other
        (fun h => hvj (r8_spareWire_inj h).symm) _ _ (hσ.2.1 v h1 h2)
  · intro v h1 h2 k
    exact r8s2_hasPureWire_traceAndSet_other (r8_spareWire_ne_scratch n b a_P j v k) _ _
      (hσ.2.2.1 v h1 h2 k)
  · exact r8s2_hasPureWire_traceAndSet_other (r8_spareWire_ne_coin n b a_P j) _ _ hσ.2.2.2

def r8_AgreeOutside (b r : ℕ) (bank b' : Fin (2 ^ b) → Bool) : Prop :=
  ∀ v : Fin (2 ^ b), (r8_depth b v = 0 ∨ r < r8_depth b v) → b' v = bank v

theorem r8_agreeOutside_refl (b r : ℕ) (bank : Fin (2 ^ b) → Bool) :
    r8_AgreeOutside b r bank bank := fun _ _ => rfl

theorem r8_agreeOutside_trans {b r : ℕ} {b₁ b₂ b₃ : Fin (2 ^ b) → Bool}
    (h12 : r8_AgreeOutside b r b₁ b₂) (h23 : r8_AgreeOutside b r b₂ b₃) :
    r8_AgreeOutside b r b₁ b₃ :=
  fun v hv => (h23 v hv).trans (h12 v hv)

theorem r8_agreeOutside_update {b r : ℕ} (bank : Fin (2 ^ b) → Bool)
    {j : Fin (2 ^ b)} (hj : r8_depth b j = r) (val : Bool) (hr_pos : 1 ≤ r) :
    r8_AgreeOutside b r bank (Function.update bank j val) := by
  intro v hv
  have hvj : v ≠ j := by
    rintro rfl
    rcases hv with h0 | hlt <;> omega
  exact Function.update_of_ne hvj val bank

theorem r8_agreeOutside_mono {b r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {bank b' : Fin (2 ^ b) → Bool} (h : r8_AgreeOutside b r₁ bank b') :
    r8_AgreeOutside b r₂ bank b' := by
  intro v hv
  apply h v
  rcases hv with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt hle hlt)

theorem r8_agreeOutside_at_pred {b r' : ℕ} {j : Fin (2 ^ b)} (hj : r8_depth b j = r' + 1)
    {bank b' : Fin (2 ^ b) → Bool} (h : r8_AgreeOutside b r' bank b') :
    b' j = bank j :=
  h j (Or.inr (by omega))

open Classical in
def r8_emptyCount {D : ℕ} (bank : Fin D → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin D => bank v = false).card

open Classical in
theorem r8_emptyCount_update_false {D : ℕ} (bank : Fin D → Bool) (j : Fin D)
    (hj : bank j = true) :
    r8_emptyCount (Function.update bank j false) = r8_emptyCount bank + 1 := by
  dsimp only [r8_emptyCount]
  have hdisj : j ∉ Finset.univ.filter (fun v : Fin D => bank v = false) := by
    simp [hj]
  have hfilt : Finset.univ.filter (fun v : Fin D => Function.update bank j false v = false) =
      insert j (Finset.univ.filter (fun v : Fin D => bank v = false)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = j
    · subst hv; simp
    · simp [hv]
  rw [hfilt, Finset.card_insert_of_notMem hdisj]

open Classical in
theorem r8_emptyCount_update_true {D : ℕ} (bank : Fin D → Bool) (j : Fin D)
    (hj : bank j = false) :
    r8_emptyCount (Function.update bank j true) + 1 = r8_emptyCount bank := by
  dsimp only [r8_emptyCount]
  have hmem : j ∈ Finset.univ.filter (fun v : Fin D => bank v = false) := by
    simp [hj]
  have hfilt : Finset.univ.filter (fun v : Fin D => bank v = false) =
      insert j (Finset.univ.filter (fun v : Fin D => Function.update bank j true v = false)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = j
    · subst hv; simp [hj]
    · simp [hv]
  have hnot : j ∉ Finset.univ.filter (fun v : Fin D => Function.update bank j true v = false) := by
    simp
  rw [hfilt, Finset.card_insert_of_notMem hnot]

open Classical in
theorem r8_emptyCount_const_true (D : ℕ) : r8_emptyCount (fun _ : Fin D => true) = 0 := by
  simp [r8_emptyCount]

noncomputable def r8_syncBankList (n b a_P m_ref : ℕ) (bank : Fin (2 ^ b) → Bool) :
    List (Fin (2 ^ b)) →
    Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ →
    Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ
  | [], σ => σ
  | v :: vs, σ =>
      r8_traceAndSetWire (r8_spareWire n b a_P v) (r8_spareVec b bank v)
        (r8_syncBankList n b a_P m_ref bank vs σ)

theorem r8_syncBankList_add (n b a_P m_ref : ℕ) (bank : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b)))
      (X Y : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      r8_syncBankList n b a_P m_ref bank vs (X + Y) =
        r8_syncBankList n b a_P m_ref bank vs X + r8_syncBankList n b a_P m_ref bank vs Y
  | [], _, _ => rfl
  | v :: vs, X, Y => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_add n b a_P m_ref bank vs X Y, r8s2_traceAndSetWire_add]

theorem r8_syncBankList_smul (n b a_P m_ref : ℕ) (bank : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b))) (c : ℂ)
      (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      r8_syncBankList n b a_P m_ref bank vs (c • X) =
        c • r8_syncBankList n b a_P m_ref bank vs X
  | [], _, _ => rfl
  | v :: vs, c, X => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_smul n b a_P m_ref bank vs c X, r8s2_traceAndSetWire_smul]

theorem r8_syncBankList_comm_unitConj_embedOp {n b a_P m_ref r : ℕ}
    (bank : Fin (2 ^ b) → Bool) (M : Matrix (Qubits r) (Qubits r) ℂ)
    (w : Fin r ↪ Fin (r8_N n b a_P)) :
    ∀ (vs : List (Fin (2 ^ b))),
      (∀ v ∈ vs, r8_spareWire n b a_P v ∉ Set.range w) →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_syncBankList n b a_P m_ref bank vs (r8_unitConj (embedOp M w) X) =
          r8_unitConj (embedOp M w) (r8_syncBankList n b a_P m_ref bank vs X)
  | [], _, _ => rfl
  | v :: vs, hdisj, X => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_comm_unitConj_embedOp bank M w vs
        (fun v' hv' => hdisj v' (List.mem_cons_of_mem v hv')) X]
      exact (r8s2_traceAndSetWire_unitConj_embedOp M w
        (hdisj v List.mem_cons_self) _ _).symm

theorem r8_syncBankList_comm_proj {n b a_P m_ref : ℕ}
    (bank : Fin (2 ^ b) → Bool) (q : Fin (r8_N n b a_P)) (b' : Bool) :
    ∀ (vs : List (Fin (2 ^ b))),
      (∀ v ∈ vs, r8_spareWire n b a_P v ≠ q) →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_syncBankList n b a_P m_ref bank vs (r8_unitConj (AdaptiveCircuit.proj q b') X) =
          r8_unitConj (AdaptiveCircuit.proj q b') (r8_syncBankList n b a_P m_ref bank vs X)
  | [], _, _ => rfl
  | v :: vs, hdisj, X => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_comm_proj bank q b' vs
        (fun v' hv' => hdisj v' (List.mem_cons_of_mem v hv')) X]
      exact (r8s2_traceAndSetWire_unitConj_proj (hdisj v List.mem_cons_self) b' _ _).symm

theorem r8_syncBankList_comm_traceAndSetWire {n b a_P m_ref : ℕ}
    (bank : Fin (2 ^ b) → Bool) (q : Fin (r8_N n b a_P)) (u : Bool → ℂ) :
    ∀ (vs : List (Fin (2 ^ b))),
      (∀ v ∈ vs, r8_spareWire n b a_P v ≠ q) →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_syncBankList n b a_P m_ref bank vs (r8_traceAndSetWire q u X) =
          r8_traceAndSetWire q u (r8_syncBankList n b a_P m_ref bank vs X)
  | [], _, _ => rfl
  | v :: vs, hdisj, X => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_comm_traceAndSetWire bank q u vs
        (fun v' hv' => hdisj v' (List.mem_cons_of_mem v hv')) X]
      exact r8s2_traceAndSetWire_comm (hdisj v List.mem_cons_self) _ _ _

theorem r8_syncBankList_perm {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    {l₁ l₂ : List (Fin (2 ^ b))} (hp : l₁.Perm l₂) :
    ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      r8_syncBankList n b a_P m_ref bank l₁ X = r8_syncBankList n b a_P m_ref bank l₂ X := by
  induction hp with
  | nil => intro X; rfl
  | @cons v l₁ l₂ _ ih =>
      intro X
      dsimp only [r8_syncBankList]
      rw [ih X]
  | @swap x y l =>
      intro X
      dsimp only [r8_syncBankList]
      by_cases hxy : x = y
      · subst hxy; rfl
      · exact r8s2_traceAndSetWire_comm
          (fun h => hxy (r8_spareWire_inj h).symm)
          (r8_spareVec b bank y) (r8_spareVec b bank x)
          (r8_syncBankList n b a_P m_ref bank l X)
  | trans _ _ ih1 ih2 =>
      intro X
      exact (ih1 X).trans (ih2 X)

theorem r8_syncBankList_hasPureWire_other {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    (q : Fin (r8_N n b a_P)) (u : Bool → ℂ) :
    ∀ (vs : List (Fin (2 ^ b))),
      (∀ v ∈ vs, r8_spareWire n b a_P v ≠ q) →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_HasPureWire q u X →
        r8_HasPureWire q u (r8_syncBankList n b a_P m_ref bank vs X)
  | [], _, _, hX => hX
  | v :: vs, hdisj, X, hX => by
      dsimp only [r8_syncBankList]
      exact r8s2_hasPureWire_traceAndSet_other (hdisj v List.mem_cons_self) _ _
        (r8_syncBankList_hasPureWire_other bank q u vs
          (fun v' hv' => hdisj v' (List.mem_cons_of_mem v hv')) X hX)

theorem r8_syncBankList_hasPureWire_mem {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    {v : Fin (2 ^ b)} :
    ∀ (vs : List (Fin (2 ^ b))), v ∈ vs →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_HasPureWire (r8_spareWire n b a_P v) (r8_spareVec b bank v)
          (r8_syncBankList n b a_P m_ref bank vs X)
  | [], hv, _ => False.elim (List.not_mem_nil hv)
  | hd :: vs, hv, X => by
      dsimp only [r8_syncBankList]
      rcases List.mem_cons.mp hv with rfl | hv_tail
      · exact r8s2_hasPureWire_traceAndSet_self (r8_spareWire n b a_P v) (r8_spareVec b bank v)
          (r8_norm_sq_spareVec b bank v) (r8_syncBankList n b a_P m_ref bank vs X)
      · by_cases hvhd : v = hd
        · subst hvhd
          exact r8s2_hasPureWire_traceAndSet_self (r8_spareWire n b a_P v) (r8_spareVec b bank v)
            (r8_norm_sq_spareVec b bank v) (r8_syncBankList n b a_P m_ref bank vs X)
        · exact r8s2_hasPureWire_traceAndSet_other (fun h => hvhd (r8_spareWire_inj h).symm)
            (r8_spareVec b bank hd) (r8_spareVec b bank v)
            (r8_syncBankList_hasPureWire_mem bank vs hv_tail X)

theorem r8_syncBankList_filter_of_hasPureWire {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    (p : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b))), vs.Nodup →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        (∀ v ∈ vs, p v = false → r8_HasPureWire (r8_spareWire n b a_P v) (r8_spareVec b bank v) X) →
        r8_syncBankList n b a_P m_ref bank vs X =
          r8_syncBankList n b a_P m_ref bank (vs.filter p) X
  | [], _, _, _ => rfl
  | v :: vs, hnd, X, hp => by
      have hnd_pair := List.nodup_cons.mp hnd
      have hv_not : v ∉ vs := hnd_pair.1
      have hih := r8_syncBankList_filter_of_hasPureWire bank p vs hnd_pair.2 X
        (fun v' hv' hp' => hp v' (List.mem_cons_of_mem v hv') hp')
      dsimp only [r8_syncBankList, List.filter]
      cases hpv : p v
      · dsimp only
        rw [hih]
        have hdisj : ∀ v' ∈ vs.filter p, r8_spareWire n b a_P v' ≠ r8_spareWire n b a_P v := by
          intro v' hv' heq
          have hv_eq : v' = v := r8_spareWire_inj heq
          subst hv_eq
          exact hv_not (List.mem_filter.mp hv').1
        exact r8_syncBankList_hasPureWire_other bank (r8_spareWire n b a_P v) (r8_spareVec b bank v)
          (vs.filter p) hdisj X (hp v List.mem_cons_self hpv)
      · dsimp only [r8_syncBankList]
        rw [hih]

theorem r8_syncBankList_partialTraceAnc {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b)))
      (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      r8_partialTraceAnc (n := n) (a := r8_a b a_P) (r8_syncBankList n b a_P m_ref bank vs X) =
        r8_partialTraceAnc (n := n) (a := r8_a b a_P) X
  | [], _ => rfl
  | v :: vs, X => by
      dsimp only [r8_syncBankList]
      let Y : Matrix (Fin m_ref × Qubits (n + r8_a b a_P))
          (Fin m_ref × Qubits (n + r8_a b a_P)) ℂ :=
        r8_syncBankList n b a_P m_ref bank vs X
      change r8_partialTraceAnc (r8_traceAndSetWire (Fin.natAdd n (r8_spareAnc b a_P v))
        (r8_spareVec b bank v) Y) = _
      rw [r8s2_partialTraceAnc_traceAndSetWire (r8_spareAnc b a_P v) (r8_spareVec b bank v)
        (r8_norm_sq_spareVec b bank v) Y]
      exact r8_syncBankList_partialTraceAnc bank vs X

open Classical in
private lemma r8_not_mem_erase_of_nodup {α : Type*} (a : α) :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => List.not_mem_nil
  | y :: ys, hnd => by
      have h := List.nodup_cons.mp hnd
      dsimp only [List.erase]
      cases hay : (y == a)
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · simp at hay
        · exact r8_not_mem_erase_of_nodup a h.2 htail
      · have heq : y = a := eq_of_beq hay
        subst heq; exact h.1

open Classical in
theorem r8_perm_of_nodup {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], y :: l₂, _, _, h => by
      have : y ∈ ([] : List α) := (h y).mpr List.mem_cons_self
      exact False.elim (List.not_mem_nil this)
  | x :: l₁, l₂, hnd1, hnd2, h => by
      have h1 := List.nodup_cons.mp hnd1
      have hx2 : x ∈ l₂ := (h x).mp List.mem_cons_self
      have hperm_l2 : (x :: l₂.erase x).Perm l₂ := (List.perm_cons_erase hx2).symm
      have hnd_e : (l₂.erase x).Nodup := hnd2.erase x
      have heq_mem : ∀ z, z ∈ l₁ ↔ z ∈ l₂.erase x := by
        intro z
        by_cases hzx : z = x
        · constructor
          · intro hz1; rw [hzx] at hz1; exact absurd hz1 h1.1
          · intro hz2; rw [hzx] at hz2; exact absurd hz2 (r8_not_mem_erase_of_nodup x hnd2)
        · rw [List.mem_erase_of_ne hzx, ← h z]
          simp [hzx]
      have ih := r8_perm_of_nodup h1.2 hnd_e heq_mem
      exact (List.Perm.cons x ih).trans hperm_l2

def r8_depthListLe (b r : ℕ) : List (Fin (2 ^ b)) :=
  (List.finRange (2 ^ b)).filter fun v => decide (1 ≤ r8_depth b v ∧ r8_depth b v ≤ r)

theorem r8_depthListLe_nodup (b r : ℕ) : (r8_depthListLe b r).Nodup :=
  (List.nodup_finRange (2 ^ b)).filter _

theorem r8_mem_depthListLe {b r : ℕ} {v : Fin (2 ^ b)} :
    v ∈ r8_depthListLe b r ↔ 1 ≤ r8_depth b v ∧ r8_depth b v ≤ r := by
  simp [r8_depthListLe, List.mem_filter, List.mem_finRange]

noncomputable def r8_syncBankBelow (n b a_P r m_ref : ℕ) (bank : Fin (2 ^ b) → Bool)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ :=
  r8_syncBankList n b a_P m_ref bank (r8_depthListLe b r) σ

theorem r8_syncBankBelow_zero (n b a_P m_ref : ℕ) (bank : Fin (2 ^ b) → Bool)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P 0 m_ref bank σ = σ := by
  have hempty : r8_depthListLe b 0 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    have := r8_mem_depthListLe.mp hv
    omega
  simp [r8_syncBankBelow, hempty, r8_syncBankList]

theorem r8_syncBankBelow_add (n b a_P r m_ref : ℕ) (bank : Fin (2 ^ b) → Bool)
    (X Y : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P r m_ref bank (X + Y) =
      r8_syncBankBelow n b a_P r m_ref bank X + r8_syncBankBelow n b a_P r m_ref bank Y :=
  r8_syncBankList_add n b a_P m_ref bank (r8_depthListLe b r) X Y

theorem r8_syncBankBelow_smul (n b a_P r m_ref : ℕ) (bank : Fin (2 ^ b) → Bool) (c : ℂ)
    (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P r m_ref bank (c • X) =
      c • r8_syncBankBelow n b a_P r m_ref bank X :=
  r8_syncBankList_smul n b a_P m_ref bank (r8_depthListLe b r) c X

theorem r8_syncBankBelow_comm_unitConj_embedOp {n b a_P r m_ref k : ℕ}
    (bank : Fin (2 ^ b) → Bool) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin (r8_N n b a_P))
    (hw : ∀ i : Fin k, r8_ValidTarget n b a_P r (w i))
    (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P r m_ref bank (r8_unitConj (embedOp M w) X) =
      r8_unitConj (embedOp M w) (r8_syncBankBelow n b a_P r m_ref bank X) :=
  r8_syncBankList_comm_unitConj_embedOp bank M w (r8_depthListLe b r) (fun v hv => by
    have hmem := r8_mem_depthListLe.mp hv
    rintro ⟨i, hi⟩
    exact ((hw i).1 v hmem.1 hmem.2).2.1 hi) X

theorem r8_syncBankBelow_comm_proj {n b a_P r m_ref : ℕ}
    (bank : Fin (2 ^ b) → Bool) {q : Fin (r8_N n b a_P)}
    (hq : r8_ValidTarget n b a_P r q) (b' : Bool)
    (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P r m_ref bank (r8_unitConj (AdaptiveCircuit.proj q b') X) =
      r8_unitConj (AdaptiveCircuit.proj q b') (r8_syncBankBelow n b a_P r m_ref bank X) :=
  r8_syncBankList_comm_proj bank q b' (r8_depthListLe b r) (fun v hv => by
    have hmem := r8_mem_depthListLe.mp hv
    exact ((hq.1 v hmem.1 hmem.2).2.1).symm) X

theorem r8_syncBankBelow_comm_traceAndSetWire {n b a_P r m_ref : ℕ}
    (bank : Fin (2 ^ b) → Bool) {q : Fin (r8_N n b a_P)}
    (hq : ∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r → q ≠ r8_spareWire n b a_P v)
    (u : Bool → ℂ)
    (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_syncBankBelow n b a_P r m_ref bank (r8_traceAndSetWire q u X) =
      r8_traceAndSetWire q u (r8_syncBankBelow n b a_P r m_ref bank X) :=
  r8_syncBankList_comm_traceAndSetWire bank q u (r8_depthListLe b r) (fun v hv => by
    have hmem := r8_mem_depthListLe.mp hv
    exact (hq v hmem.1 hmem.2).symm) X

theorem r8_syncBankBelow_partialTraceAnc {n b a_P r m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_partialTraceAnc (n := n) (a := r8_a b a_P) (r8_syncBankBelow n b a_P r m_ref bank X) =
      r8_partialTraceAnc (n := n) (a := r8_a b a_P) X :=
  r8_syncBankList_partialTraceAnc bank (r8_depthListLe b r) X

theorem r8_syncBankBelow_hasAncStateLe {n b a_P r R m_ref : ℕ} (_hr : r ≤ R)
    {bank b' : Fin (2 ^ b) → Bool} (hagree : r8_AgreeOutside b r bank b')
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P R m_ref bank σ) :
    r8_HasAncStateLe n b a_P R m_ref b' (r8_syncBankBelow n b a_P r m_ref b' σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h1 h2
    exact r8_syncBankList_hasPureWire_other b' _ _ (r8_depthListLe b r)
      (fun v' _ => (r8_catWire_ne_spare n b a_P v v').symm) σ (hσ.1 v h1 h2)
  · intro v h1 h2
    by_cases hv_le : r8_depth b v ≤ r
    · exact r8_syncBankList_hasPureWire_mem b' (r8_depthListLe b r)
        (r8_mem_depthListLe.mpr ⟨h1, hv_le⟩) σ
    · have hgt : r < r8_depth b v := lt_of_not_ge hv_le
      have hbv : b' v = bank v := hagree v (Or.inr hgt)
      have hvec : r8_spareVec b b' v = r8_spareVec b bank v := by simp [r8_spareVec, hbv]
      rw [hvec]
      exact r8_syncBankList_hasPureWire_other b' _ _ (r8_depthListLe b r)
        (fun v' hv' heq => by
          have hv'_eq : v' = v := r8_spareWire_inj heq
          subst hv'_eq
          exact hv_le (r8_mem_depthListLe.mp hv').2)
        σ (hσ.2.1 v h1 h2)
  · intro v h1 h2 k
    exact r8_syncBankList_hasPureWire_other b' _ _ (r8_depthListLe b r)
      (fun v' _ => r8_spareWire_ne_scratch n b a_P v' v k) σ (hσ.2.2.1 v h1 h2 k)
  · exact r8_syncBankList_hasPureWire_other b' _ _ (r8_depthListLe b r)
      (fun v' _ => r8_spareWire_ne_coin n b a_P v') σ hσ.2.2.2

theorem r8_syncBankBelow_succ_eq_traceAndSet {n b a_P r' m_ref : ℕ}
    {j : Fin (2 ^ b)} (hj : r8_depth b j = r' + 1)
    {bank b' : Fin (2 ^ b) → Bool}
    (hagree_rest : ∀ v : Fin (2 ^ b), r8_depth b v = r' + 1 → v ≠ j → b' v = bank v)
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P (r' + 1) m_ref bank σ) :
    r8_syncBankBelow n b a_P (r' + 1) m_ref b' σ =
      r8_traceAndSetWire (r8_spareWire n b a_P j) (r8_spareVec b b' j)
        (r8_syncBankBelow n b a_P r' m_ref b' σ) := by
  let p : Fin (2 ^ b) → Bool := fun v =>
    decide (v = j ∨ (1 ≤ r8_depth b v ∧ r8_depth b v ≤ r'))
  have hfilt : r8_syncBankBelow n b a_P (r' + 1) m_ref b' σ =
      r8_syncBankList n b a_P m_ref b' ((r8_depthListLe b (r' + 1)).filter p) σ := by
    apply r8_syncBankList_filter_of_hasPureWire b' p (r8_depthListLe b (r' + 1))
      (r8_depthListLe_nodup b (r' + 1)) σ
    intro v hv hpv
    have hmem := r8_mem_depthListLe.mp hv
    have hv_not : ¬ (v = j ∨ (1 ≤ r8_depth b v ∧ r8_depth b v ≤ r')) := by
      simpa [p] using hpv
    have hvnj : v ≠ j := fun h => hv_not (Or.inl h)
    have hv_eq : r8_depth b v = r' + 1 := by
      have : ¬ r8_depth b v ≤ r' := fun hle => hv_not (Or.inr ⟨hmem.1, hle⟩)
      omega
    have hbv : b' v = bank v := hagree_rest v hv_eq hvnj
    have hvec : r8_spareVec b b' v = r8_spareVec b bank v := by simp [r8_spareVec, hbv]
    rw [hvec]
    exact hσ.2.1 v hmem.1 hmem.2
  rw [hfilt]
  have hj_not : j ∉ r8_depthListLe b r' := by
    intro hmem
    have := (r8_mem_depthListLe.mp hmem).2
    omega
  have hnodup_rhs : (j :: r8_depthListLe b r').Nodup :=
    List.nodup_cons.mpr ⟨hj_not, r8_depthListLe_nodup b r'⟩
  have hnodup_lhs : ((r8_depthListLe b (r' + 1)).filter p).Nodup :=
    (r8_depthListLe_nodup b (r' + 1)).filter p
  have hperm : ((r8_depthListLe b (r' + 1)).filter p).Perm (j :: r8_depthListLe b r') := by
    refine r8_perm_of_nodup hnodup_lhs hnodup_rhs (fun v => ?_)
    simp only [List.mem_filter, r8_mem_depthListLe, List.mem_cons, p, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, rfl | ⟨h3, h4⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · exact ⟨⟨h1, by omega⟩, Or.inr ⟨h1, h2⟩⟩
  rw [r8_syncBankList_perm b' hperm σ]
  rfl

theorem r8_partialTraceAnc_unitConj_castAdd {n a k m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r8_partialTraceAnc
        (r8_unitConj (embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩)) σ) =
      r8_unitConj (embedOp M w) (r8_partialTraceAnc σ) := by
  let emb : Fin k ↪ Fin (n + a) := w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩
  let eqv : Qubits n × Qubits a ≃ Qubits (n + a) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd a i), fun r => x (Fin.natAdd n r))
      left_inv := fun p => Prod.ext (funext fun i => Fin.append_left _ _ i)
        (funext fun r => Fin.append_right _ _ r)
      right_inv := fun x => funext fun q => Fin.addCases (fun i => Fin.append_left _ _ i)
        (fun r => Fin.append_right _ _ r) q }
  have hemb : ∀ (p : Qubits n) (j : Qubits a) (z : Qubits n) (u : Qubits a),
      embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩)
          (Fin.append p j) (Fin.append z u) =
        if u = j then embedOp M w p z else 0 := by
    intro p j z u
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ q : Fin (n + a), q ∉ Set.range emb →
        Fin.append p j q = Fin.append z u q) ↔
        (u = j ∧ ∀ i : Fin n, i ∉ Set.range w → p i = z i) := by
      constructor
      · intro h
        refine ⟨funext fun r => ?_, fun i hi => ?_⟩
        · have hnr : Fin.natAdd n r ∉ Set.range emb := by
            rintro ⟨t, ht⟩
            have hv := congrArg Fin.val ht
            simp only [emb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
              Fin.val_castAdd, Fin.val_natAdd] at hv
            have hilt := (w t).2; omega
          have hq := h (Fin.natAdd n r) hnr
          simpa [Fin.append_right] using hq.symm
        · have hni : Fin.castAdd a i ∉ Set.range emb := by
            rintro ⟨t, ht⟩
            apply hi
            refine ⟨t, Fin.castAdd_injective n a ?_⟩
            exact ht
          have hq := h (Fin.castAdd a i) hni
          simpa [Fin.append_left] using hq
      · rintro ⟨rfl, hw⟩ q hq
        induction q using Fin.addCases with
        | left i =>
            rw [Fin.append_left, Fin.append_left]
            apply hw i
            rintro ⟨t, ht⟩
            apply hq
            exact ⟨t, congrArg (Fin.castAdd a) ht⟩
        | right r =>
            rw [Fin.append_right, Fin.append_right]
    by_cases h1 : ∀ q : Fin (n + a), q ∉ Set.range emb →
        Fin.append p j q = Fin.append z u q
    · have h2 := hiff.mp h1
      rw [if_pos h1, if_pos h2.1, if_pos h2.2]
      congr 1 <;> funext t <;> exact Fin.append_left _ _ (w t)
    · rw [if_neg h1]
      by_cases hu : u = j
      · rw [if_pos hu]
        have hnw : ¬ ∀ i : Fin n, i ∉ Set.range w → p i = z i := fun hw =>
          h1 (hiff.mpr ⟨hu, hw⟩)
        rw [if_neg hnw]
      · rw [if_neg hu]
  ext ⟨R₁, p₁⟩ ⟨R₂, p₂⟩
  simp only [r8_partialTraceAnc, Matrix.of_apply, r8s2_unitConj_apply]
  have hsum_split : ∀ (j : Qubits a),
      (∑ x₁ : Qubits (n + a), ∑ x₂ : Qubits (n + a),
        embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩) (Fin.append p₁ j) x₁ *
          σ (R₁, x₁) (R₂, x₂) *
          star (embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩)
            (Fin.append p₂ j) x₂)) =
      ∑ z₁ : Qubits n, ∑ z₂ : Qubits n,
        embedOp M w p₁ z₁ * σ (R₁, Fin.append z₁ j) (R₂, Fin.append z₂ j) *
          star (embedOp M w p₂ z₂) := by
    intro j
    have hs1 : ∀ (f : Qubits (n + a) → ℂ),
        (∑ x : Qubits (n + a), f x) = ∑ z : Qubits n, ∑ u : Qubits a, f (Fin.append z u) := by
      intro f
      rw [← Fintype.sum_equiv eqv (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)]
      exact Fintype.sum_prod_type _
    rw [hs1]
    simp_rw [hs1]
    simp_rw [hemb]
    have hinner1 : ∀ z₁ : Qubits n,
        (∑ u₁ : Qubits a, ∑ z₂ : Qubits n, ∑ u₂ : Qubits a,
          (if u₁ = j then embedOp M w p₁ z₁ else 0) *
            σ (R₁, Fin.append z₁ u₁) (R₂, Fin.append z₂ u₂) *
            star (if u₂ = j then embedOp M w p₂ z₂ else 0)) =
        ∑ z₂ : Qubits n,
          embedOp M w p₁ z₁ * σ (R₁, Fin.append z₁ j) (R₂, Fin.append z₂ j) *
            star (embedOp M w p₂ z₂) := by
      intro z₁
      rw [Finset.sum_eq_single j (fun u₁ _ hu₁ => by simp [hu₁]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_eq_single j (fun u₂ _ hu₂ => by simp [hu₂]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hinner1]
  simp_rw [hsum_split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem r8_partialTraceAnc_unitConj_rotOnWire_data {n b a_P m_ref : ℕ}
    (θ : ℝ) (q : Fin n)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
      (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_partialTraceAnc (n := n) (a := r8_a b a_P)
        (r8_unitConj (r8_rotOnWire θ (r8_dataWire q)) σ) =
      r8_unitConj (r8_rotOnWire θ q) (r8_partialTraceAnc σ) := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ => q, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
  change r8_partialTraceAnc
      (r8_unitConj (embedOp (Gate.ofMatrix1 (rot θ)).mat
        (w.trans ⟨Fin.castAdd (r8_a b a_P), Fin.castAdd_injective n (r8_a b a_P)⟩)) σ) =
    r8_unitConj (embedOp (Gate.ofMatrix1 (rot θ)).mat w) (r8_partialTraceAnc σ)
  exact r8_partialTraceAnc_unitConj_castAdd (Gate.ofMatrix1 (rot θ)).mat w σ

end Remark8Step4Grid

section Remark8Step5Compile

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### Auxiliary lemmas for bank sync, emptyCountGt, and budget-1 inlining -/

theorem r8_syncBankBelow_of_hasAncStateLe {n b a_P r m_ref : ℕ}
    (bank : Fin (2 ^ b) → Bool)
    {σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hσ : r8_HasAncStateLe n b a_P r m_ref bank σ) :
    r8_syncBankBelow n b a_P r m_ref bank σ = σ := by
  dsimp only [r8_syncBankBelow]
  rw [r8_syncBankList_filter_of_hasPureWire bank (fun _ => false) (r8_depthListLe b r)
    (r8_depthListLe_nodup b r) σ (fun v hv _ => by
      have hmem := r8_mem_depthListLe.mp hv
      exact hσ.2.1 v hmem.1 hmem.2)]
  have hempty : (r8_depthListLe b r).filter (fun _ => false) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    simp at hv
  rw [hempty]
  rfl

theorem r8_syncBankList_congr {n b a_P m_ref : ℕ} (b₁ b₂ : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b))), (∀ v ∈ vs, b₁ v = b₂ v) →
      ∀ (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_syncBankList n b a_P m_ref b₁ vs X = r8_syncBankList n b a_P m_ref b₂ vs X
  | [], _, _ => rfl
  | v :: vs, heq, X => by
      dsimp only [r8_syncBankList]
      rw [r8_syncBankList_congr b₁ b₂ vs (fun v' hv' => heq v' (List.mem_cons_of_mem v hv')) X]
      have hv : b₁ v = b₂ v := heq v List.mem_cons_self
      have hvec : r8_spareVec b b₁ v = r8_spareVec b b₂ v := by simp [r8_spareVec, hv]
      rw [hvec]

theorem r8_syncBankList_isDensityOperator {n b a_P m_ref : ℕ} (bank : Fin (2 ^ b) → Bool) :
    ∀ (vs : List (Fin (2 ^ b)))
      {X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ},
      WildeQIT.IsDensityOperator X →
      WildeQIT.IsDensityOperator (r8_syncBankList n b a_P m_ref bank vs X)
  | [], _, hX => hX
  | v :: vs, _, hX => by
      dsimp only [r8_syncBankList]
      exact r8s2_traceAndSetWire_isDensityOperator (r8_spareWire n b a_P v) (r8_spareVec b bank v)
        (r8_norm_sq_spareVec b bank v) (r8_syncBankList_isDensityOperator bank vs hX)

theorem r8_syncBankBelow_isDensityOperator {n b a_P r m_ref : ℕ} (bank : Fin (2 ^ b) → Bool)
    {X : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ}
    (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (r8_syncBankBelow n b a_P r m_ref bank X) :=
  r8_syncBankList_isDensityOperator bank (r8_depthListLe b r) hX

private lemma r8_list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma r8_list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem r8_partialTraceAnc_unitConj_proj_data {n b a_P m_ref : ℕ}
    (q : Fin n) (b' : Bool)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ) :
    r8_partialTraceAnc (n := n) (a := r8_a b a_P)
        (r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) b') σ) =
      r8_unitConj (AdaptiveCircuit.proj q b') (r8_partialTraceAnc σ) := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ => q, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
  let M : Matrix (Qubits 1) (Qubits 1) ℂ :=
    Matrix.diagonal fun z : Qubits 1 => if z 0 = b' then 1 else 0
  have hL : AdaptiveCircuit.proj (r8_dataWire (b := b) (a_P := a_P) q) b' =
      embedOp M (w.trans ⟨Fin.castAdd (r8_a b a_P), Fin.castAdd_injective n (r8_a b a_P)⟩) :=
    r8s2_proj_eq_embedOp (r8_dataWire q) b'
  have hR : AdaptiveCircuit.proj q b' = embedOp M w :=
    r8s2_proj_eq_embedOp q b'
  rw [hL, hR]
  exact r8_partialTraceAnc_unitConj_castAdd M w σ

open Classical in
def r8_emptyCountGt (b r : ℕ) (bank : Fin (2 ^ b) → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin (2 ^ b) => r < r8_depth b v ∧ bank v = false).card

open Classical in
theorem r8_emptyCountGt_le_emptyCount (b r : ℕ) (bank : Fin (2 ^ b) → Bool) :
    r8_emptyCountGt b r bank ≤ r8_emptyCount bank := by
  refine Finset.card_le_card (fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.2

open Classical in
theorem r8_emptyCountGt_succ_le_of_false {b r' : ℕ} {j : Fin (2 ^ b)}
    (hj : r8_depth b j = r' + 1) (bank : Fin (2 ^ b) → Bool) (hbf : bank j = false) :
    r8_emptyCountGt b (r' + 1) bank + 1 ≤ r8_emptyCountGt b r' bank := by
  dsimp only [r8_emptyCountGt]
  have hj_not : j ∉ Finset.univ.filter
      (fun v : Fin (2 ^ b) => r' + 1 < r8_depth b v ∧ bank v = false) := by
    simp [hj]
  rw [← Finset.card_insert_of_notMem hj_not]
  refine Finset.card_le_card (fun v hv => ?_)
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with rfl | ⟨hlt, hb⟩
  · exact ⟨by omega, hbf⟩
  · exact ⟨by omega, hb⟩

open Classical in
theorem r8_emptyCountGt_succ_le_update_false {b r' : ℕ} {j : Fin (2 ^ b)}
    (hj : r8_depth b j = r' + 1) (bank : Fin (2 ^ b) → Bool) :
    r8_emptyCountGt b (r' + 1) bank + 1 ≤
      r8_emptyCountGt b r' (Function.update bank j false) := by
  dsimp only [r8_emptyCountGt]
  have hj_not : j ∉ Finset.univ.filter
      (fun v : Fin (2 ^ b) => r' + 1 < r8_depth b v ∧ bank v = false) := by
    simp [hj]
  rw [← Finset.card_insert_of_notMem hj_not]
  refine Finset.card_le_card (fun v hv => ?_)
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with rfl | ⟨hlt, hb⟩
  · exact ⟨by omega, by simp⟩
  · have hvnj : v ≠ j := by rintro rfl; omega
    exact ⟨by omega, by simp [hvnj, hb]⟩

open Classical in
private theorem r8_inlineQuery_budget1_maxCountIn_acc {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (InvB : Bank → Prop) (B d₀ : ℕ) (pot : ℕ → Bank → ℕ)
    (horac : ∀ (w : Fin N) (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N) (d : ℕ),
      d ≤ 4 →
      (∀ c' b', InvB b' → (k₀ c' b').maxCountIn {tGate} + 4 + (d₀ + d) ≤ B + pot c' b') →
      InvB bank → (oracleFn w c bank k₀).maxCountIn {tGate} + (d₀ + d) ≤ B + pot c bank) :
    ∀ (t d : ℕ), t + d ≤ 4 → Q.budget 1 t → InvB bank →
      (∀ c' b', InvB b' → (cont c' b').maxCountIn {tGate} + 8 + d₀ ≤ B + pot c' b') →
      (r8_inlineQuery Q emb oracleFn c bank cont).maxCountIn {tGate} + (d₀ + d) ≤ B + pot c bank := by
  induction Q with
  | stop =>
      intro t d _ hbud _ _
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t d htd hbud hInv hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hmem : g.gate ∈ ({tGate} : Set Gate) := hg
        rw [if_pos hmem]
        have hih := ih (t - 1) (d + 1) (by omega) hbud.2 hInv hcont
        omega
      · rw [if_neg hg] at hbud
        have hnmem : g.gate ∉ ({tGate} : Set Gate) := hg
        rw [if_neg hnmem]
        have hih := ih t d htd hbud hInv hcont
        omega
  | oracle w rest _ =>
      intro t d htd hbud hInv hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery]
      refine horac (emb w) _ d (by omega) (fun c' b' hb' => ?_) hInv
      have h0 := r8_inlineQuery_budget0_maxCountIn rest emb oracleFn c' b' cont t hbud.2
      have hc := hcont c' b' hb'
      omega
  | measure w rest ih =>
      intro t d htd hbud hInv hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r8_inlineQuery, AdaptiveCircuit.maxCountIn]
      have hfl := ih false t d htd (hbud false) hInv hcont
      have htr := ih true t d htd (hbud true) hInv hcont
      have hm := max_le (by omega : (r8_inlineQuery (rest false) emb oracleFn c bank cont).maxCountIn {tGate} ≤
          B + pot c bank - (d₀ + d))
        (by omega : (r8_inlineQuery (rest true) emb oracleFn c bank cont).maxCountIn {tGate} ≤
          B + pot c bank - (d₀ + d))
      omega

/-! ### Grid rotation compiler, T-count, and binomial error analysis -/

noncomputable def r8_compileGridRot
    (n b a_P : ℕ) (P : HalvingQuery (4 + a_P)) :
    (r : ℕ) → Fin (2 ^ b) → ℕ → (Fin (2 ^ b) → Bool) → Fin (r8_N n b a_P) →
    (ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P)) →
    AdaptiveCircuit CliffordTS (r8_N n b a_P)
  | 0, j, f, bank, target, cont =>
      r8_applyS (j.1 / 2 ^ (b - 2)) target (cont f bank)
  | _ + 1, _, 0, _, _, _ => .done
  | r' + 1, j, f' + 1, bank, target, cont =>
      if bank j = true then
        if hne : target ≠ r8_spareWire n b a_P j then
          let w1_bank : Fin 1 ↪ Fin (r8_N n b a_P) :=
            ⟨fun _ => r8_spareWire n b a_P j, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
          let bank₁ := Function.update bank j false
          .gate (cnotApp r8s2_cnot_mem_cliffordTS target (r8_spareWire n b a_P j) hne)
            (.measure (r8_spareWire n b a_P j) fun out =>
              match out with
              | false =>
                  r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetFalseCirc)
                    (cont (f' + 1) bank₁)
              | true =>
                  r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetTrueCirc)
                    (r8_compileGridRot n b a_P P r' (r8_dbl b j) f' bank₁ target cont))
        else .done
      else
        if hvalid : target ≠ r8_catWire n b a_P j ∧
            target ≠ r8_spareWire n b a_P j ∧
            ∀ k : Fin (1 + a_P), target ≠ r8_scratchWire n b a_P j k then
          let emb := r8_emb4P n b a_P j target hvalid
          let oracleFn : Fin (r8_N n b a_P) → ℕ → (Fin (2 ^ b) → Bool) →
              (ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P)) →
              AdaptiveCircuit CliffordTS (r8_N n b a_P) :=
            fun w' f'' b'' k₀ =>
              r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' w' k₀
          let cont' : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P) :=
            fun f'' b'' =>
              r8_resetScratch a_P (fun r => emb (Fin.natAdd 4 r))
                (r8s2_resetWireCirc (emb ⟨3, by omega⟩)
                  (cont f'' (Function.update b'' j true)))
          r8_inlineQuery P emb oracleFn (f' + 1) bank cont'
        else .done

open Classical in
theorem r8_compileGridRot_maxCountIn
    (n b a_P : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)), r8_depth b j = r →
      ∀ (f : ℕ) (bank : Fin (2 ^ b) → Bool) (target : Fin (r8_N n b a_P))
        (T_top d : ℕ),
        d ≤ T_top + 4 * r8_emptyCountGt b r bank →
        ∀ (cont : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P)),
          (∀ f' b', r8_AgreeOutside b r bank b' →
            (cont f' b').maxCountIn {tGate} + 4 + d ≤ T_top + 4 * (f' + r8_emptyCount b')) →
          (r8_compileGridRot n b a_P P r j f bank target cont).maxCountIn {tGate} + d ≤
            T_top + 4 * (f + r8_emptyCount bank)
  | 0, j, _, f, bank, target, T_top, d, _, cont, hcont => by
      dsimp only [r8_compileGridRot]
      rw [r8_applyS_maxCountIn_tGate]
      have h0 := hcont f bank (r8_agreeOutside_refl b 0 bank)
      omega
  | r' + 1, j, _, 0, bank, target, T_top, d, hd, cont, _ => by
      dsimp only [r8_compileGridRot, AdaptiveCircuit.maxCountIn]
      have hle := r8_emptyCountGt_le_emptyCount b (r' + 1) bank
      omega
  | r' + 1, j, hj, f' + 1, bank, target, T_top, d, hd, cont, hcont => by
      dsimp only [r8_compileGridRot]
      by_cases hbank : bank j = true
      · rw [if_pos hbank]
        by_cases hne : target ≠ r8_spareWire n b a_P j
        · rw [dif_pos hne]
          let w1_bank : Fin 1 ↪ Fin (r8_N n b a_P) :=
            ⟨fun _ => r8_spareWire n b a_P j, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
          let bank₁ := Function.update bank j false
          have he_upd : r8_emptyCount bank₁ = r8_emptyCount bank + 1 :=
            r8_emptyCount_update_false bank j hbank
          have hagr_step : r8_AgreeOutside b (r' + 1) bank bank₁ :=
            r8_agreeOutside_update bank hj false (by omega)
          have hfl_disj : ∀ g ∈ r8_liftCircuit w1_bank r8s2_resetFalseCirc,
              g.gate ∉ ({tGate} : Set Gate) := by
            intro g hg
            simp only [r8_liftCircuit, List.mem_map] at hg
            rcases hg with ⟨g₀, hg₀, rfl⟩
            exact r8s2_resetFalseCirc_no_tGate g₀ hg₀
          have htr_disj : ∀ g ∈ r8_liftCircuit w1_bank r8s2_resetTrueCirc,
              g.gate ∉ ({tGate} : Set Gate) := by
            intro g hg
            simp only [r8_liftCircuit, List.mem_map] at hg
            rcases hg with ⟨g₀, hg₀, rfl⟩
            exact r8s2_resetTrueCirc_no_tGate g₀ hg₀
          have hfl : (r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetFalseCirc)
              (cont (f' + 1) bank₁)).maxCountIn {tGate} + d ≤
              T_top + 4 * (f' + 1 + r8_emptyCount bank) := by
            rw [r8_prependCircuit_maxCountIn_of_disj {tGate} _ hfl_disj]
            have hc := hcont (f' + 1) bank₁ hagr_step
            rw [he_upd] at hc
            omega
          have hd₁ : d ≤ T_top + 4 * r8_emptyCountGt b r' bank₁ := by
            have hle : r8_emptyCountGt b (r' + 1) bank + 1 ≤ r8_emptyCountGt b r' bank₁ :=
              r8_emptyCountGt_succ_le_update_false hj bank
            omega
          have hcont₁ : ∀ f'' b'', r8_AgreeOutside b r' bank₁ b'' →
              (cont f'' b'').maxCountIn {tGate} + 4 + d ≤ T_top + 4 * (f'' + r8_emptyCount b'') := by
            intro f'' b'' h12
            exact hcont f'' b'' (r8_agreeOutside_trans hagr_step
              (r8_agreeOutside_mono (Nat.le_succ r') h12))
          have hih := r8_compileGridRot_maxCountIn n b a_P hb P hP_budget r' (r8_dbl b j)
            (r8_depth_dbl_eq_pred hb hj) f' bank₁ target T_top d hd₁ cont hcont₁
          have htr : (r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetTrueCirc)
              (r8_compileGridRot n b a_P P r' (r8_dbl b j) f' bank₁ target cont)).maxCountIn {tGate} + d ≤
              T_top + 4 * (f' + 1 + r8_emptyCount bank) := by
            rw [r8_prependCircuit_maxCountIn_of_disj {tGate} _ htr_disj]
            rw [he_upd] at hih
            omega
          dsimp only [AdaptiveCircuit.maxCountIn]
          rw [if_neg (by simpa [cnotApp] using r8s2_cnot_ne_tGate), zero_add]
          rcases le_total
              ((r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetFalseCirc)
                (cont (f' + 1) bank₁)).maxCountIn {tGate})
              ((r8_prependCircuit (r8_liftCircuit w1_bank r8s2_resetTrueCirc)
                (r8_compileGridRot n b a_P P r' (r8_dbl b j) f' bank₁ target cont)).maxCountIn {tGate})
            with hm | hm
          · rw [max_eq_right hm]; exact htr
          · rw [max_eq_left hm]; exact hfl
        · rw [dif_neg hne]
          dsimp only [AdaptiveCircuit.maxCountIn]
          have hle := r8_emptyCountGt_le_emptyCount b (r' + 1) bank
          omega
      · rw [if_neg hbank]
        have hbf : bank j = false := Bool.eq_false_of_not_eq_true hbank
        by_cases hvalid : target ≠ r8_catWire n b a_P j ∧
            target ≠ r8_spareWire n b a_P j ∧
            ∀ k : Fin (1 + a_P), target ≠ r8_scratchWire n b a_P j k
        · rw [dif_pos hvalid]
          let emb := r8_emb4P n b a_P j target hvalid
          let oracleFn : Fin (r8_N n b a_P) → ℕ → (Fin (2 ^ b) → Bool) →
              (ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P)) →
              AdaptiveCircuit CliffordTS (r8_N n b a_P) :=
            fun w' f'' b'' k₀ =>
              r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' w' k₀
          let cont' : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P) :=
            fun f'' b'' =>
              r8_resetScratch a_P (fun r => emb (Fin.natAdd 4 r))
                (r8s2_resetWireCirc (emb ⟨3, by omega⟩)
                  (cont f'' (Function.update b'' j true)))
          have hcont' : ∀ f'' b'', r8_AgreeOutside b r' bank b'' →
              (cont' f'' b'').maxCountIn {tGate} + 8 + d ≤
                T_top + 4 * (f'' + r8_emptyCount b'') := by
            intro f'' b'' h12
            dsimp only [cont']
            rw [r8_resetScratch_maxCountIn_tGate, r8s2_resetWireCirc_maxCountIn_tGate]
            have hbj'' : b'' j = false := (r8_agreeOutside_at_pred hj h12).trans hbf
            have he_tr : r8_emptyCount (Function.update b'' j true) + 1 = r8_emptyCount b'' :=
              r8_emptyCount_update_true b'' j hbj''
            have hagr_out : r8_AgreeOutside b (r' + 1) bank (Function.update b'' j true) :=
              r8_agreeOutside_trans
                (r8_agreeOutside_mono (Nat.le_succ r') h12)
                (r8_agreeOutside_update b'' hj true (by omega))
            have hc := hcont f'' (Function.update b'' j true) hagr_out
            omega
          have horac : ∀ (w' : Fin (r8_N n b a_P))
              (k₀ : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
              (d_iq : ℕ),
              d_iq ≤ 4 →
              (∀ f'' b'', r8_AgreeOutside b r' bank b'' →
                (k₀ f'' b'').maxCountIn {tGate} + 4 + (d + d_iq) ≤
                  T_top + 4 * (f'' + r8_emptyCount b'')) →
              r8_AgreeOutside b r' bank bank →
              (oracleFn w' (f' + 1) bank k₀).maxCountIn {tGate} + (d + d_iq) ≤
                T_top + 4 * (f' + 1 + r8_emptyCount bank) := by
            intro w' k₀ d_iq hd_iq hk₀ _
            have hd_gt : d + d_iq ≤ T_top + 4 * r8_emptyCountGt b r' bank := by
              have hle := r8_emptyCountGt_succ_le_of_false hj bank hbf
              omega
            exact r8_compileGridRot_maxCountIn n b a_P hb P hP_budget r' (r8_dbl b j)
              (r8_depth_dbl_eq_pred hb hj) (f' + 1) bank w' T_top (d + d_iq) hd_gt k₀ hk₀
          exact r8_inlineQuery_budget1_maxCountIn_acc P emb oracleFn (f' + 1) bank cont'
            (r8_AgreeOutside b r' bank) T_top d (fun c' b' => 4 * (c' + r8_emptyCount b'))
            horac 4 0 (by omega) hP_budget (r8_agreeOutside_refl b r' bank) hcont'
        · rw [dif_neg hvalid]
          dsimp only [AdaptiveCircuit.maxCountIn]
          have hle := r8_emptyCountGt_le_emptyCount b (r' + 1) bank
          omega

noncomputable def r8_rotOutcome (b : ℕ) :
    (r : ℕ) → Fin (2 ^ b) → ℕ → (Fin (2 ^ b) → Bool) →
    List (ℝ × ℕ × (Fin (2 ^ b) → Bool))
  | 0, _, f, bank => [(1, f, bank)]
  | _ + 1, _, 0, _ => []
  | r' + 1, j, f' + 1, bank =>
      if bank j = true then
        let bank₁ := Function.update bank j false
        ((1 / 2 : ℝ), f' + 1, bank₁) ::
          ((r8_rotOutcome b r' (r8_dbl b j) f' bank₁).map fun e => ((1 / 2 : ℝ) * e.1, e.2))
      else
        (r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map fun e =>
          (e.1, e.2.1, Function.update e.2.2 j true)

noncomputable def r8_abortProb (b : ℕ) :
    (r : ℕ) → Fin (2 ^ b) → ℕ → (Fin (2 ^ b) → Bool) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 1
  | r' + 1, j, f' + 1, bank =>
      if bank j = true then
        (1 / 2 : ℝ) * r8_abortProb b r' (r8_dbl b j) f' (Function.update bank j false)
      else
        r8_abortProb b r' (r8_dbl b j) (f' + 1) bank

theorem r8_rotOutcome_nonneg (b : ℕ) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)) (f : ℕ) (bank : Fin (2 ^ b) → Bool)
      (e : ℝ × ℕ × (Fin (2 ^ b) → Bool)), e ∈ r8_rotOutcome b r j f bank → 0 ≤ e.1
  | 0, _, f, bank, e, he => by
      simp only [r8_rotOutcome, List.mem_singleton] at he
      subst he; norm_num
  | _ + 1, _, 0, _, _, he => by
      simp [r8_rotOutcome] at he
  | r' + 1, j, f' + 1, bank, e, he => by
      dsimp only [r8_rotOutcome] at he
      split_ifs at he
      · rcases List.mem_cons.mp he with rfl | he_tl
        · norm_num
        · rcases List.mem_map.mp he_tl with ⟨e₀, he₀, rfl⟩
          exact mul_nonneg (by norm_num)
            (r8_rotOutcome_nonneg b r' (r8_dbl b j) f' (Function.update bank j false) e₀ he₀)
      · rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        exact r8_rotOutcome_nonneg b r' (r8_dbl b j) (f' + 1) bank e₀ he₀

theorem r8_abortProb_nonneg (b : ℕ) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)) (f : ℕ) (bank : Fin (2 ^ b) → Bool),
      0 ≤ r8_abortProb b r j f bank
  | 0, _, _, _ => by simp [r8_abortProb]
  | _ + 1, _, 0, _ => by simp [r8_abortProb]
  | r' + 1, j, f' + 1, bank => by
      dsimp only [r8_abortProb]
      split_ifs
      · exact mul_nonneg (by norm_num)
          (r8_abortProb_nonneg b r' (r8_dbl b j) f' (Function.update bank j false))
      · exact r8_abortProb_nonneg b r' (r8_dbl b j) (f' + 1) bank

theorem r8_abortProb_add_sum_weights (b : ℕ) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)) (f : ℕ) (bank : Fin (2 ^ b) → Bool),
      r8_abortProb b r j f bank + ((r8_rotOutcome b r j f bank).map Prod.fst).sum = 1
  | 0, _, _, _ => by simp [r8_abortProb, r8_rotOutcome]
  | _ + 1, _, 0, _ => by simp [r8_abortProb, r8_rotOutcome]
  | r' + 1, j, f' + 1, bank => by
      dsimp only [r8_abortProb, r8_rotOutcome]
      split_ifs
      · simp only [List.map_cons, List.sum_cons, List.map_map]
        have hmap : ((r8_rotOutcome b r' (r8_dbl b j) f' (Function.update bank j false)).map
            (Prod.fst ∘ fun e => ((1 / 2 : ℝ) * e.1, e.2))).sum =
            (1 / 2 : ℝ) * ((r8_rotOutcome b r' (r8_dbl b j) f' (Function.update bank j false)).map
              Prod.fst).sum := by
          rw [r8_list_sum_map_mul_left]
          rfl
        rw [hmap]
        have ih := r8_abortProb_add_sum_weights b r' (r8_dbl b j) f' (Function.update bank j false)
        linarith
      · have hmap : (((r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map fun e =>
            (e.1, e.2.1, Function.update e.2.2 j true)).map Prod.fst).sum =
            ((r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map Prod.fst).sum := by
          rw [List.map_map]
          rfl
        rw [hmap]
        exact r8_abortProb_add_sum_weights b r' (r8_dbl b j) (f' + 1) bank

theorem r8_rotOutcome_agreeOutside (b : ℕ) (hb : 2 ≤ b) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)), r8_depth b j = r →
      ∀ (f : ℕ) (bank : Fin (2 ^ b) → Bool) (e : ℝ × ℕ × (Fin (2 ^ b) → Bool)),
        e ∈ r8_rotOutcome b r j f bank → r8_AgreeOutside b r bank e.2.2
  | 0, _, _, f, bank, e, he => by
      simp only [r8_rotOutcome, List.mem_singleton] at he
      subst he
      exact r8_agreeOutside_refl b 0 bank
  | _ + 1, _, _, 0, _, _, he => by
      simp [r8_rotOutcome] at he
  | r' + 1, j, hj, f' + 1, bank, e, he => by
      dsimp only [r8_rotOutcome] at he
      split_ifs at he
      · have hstep := r8_agreeOutside_update bank hj false (by omega)
        rcases List.mem_cons.mp he with rfl | he_tl
        · exact hstep
        · rcases List.mem_map.mp he_tl with ⟨e₀, he₀, rfl⟩
          have ih := r8_rotOutcome_agreeOutside b hb r' (r8_dbl b j)
            (r8_depth_dbl_eq_pred hb hj) f' (Function.update bank j false) e₀ he₀
          exact r8_agreeOutside_trans hstep (r8_agreeOutside_mono (Nat.le_succ r') ih)
      · rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        have ih := r8_rotOutcome_agreeOutside b hb r' (r8_dbl b j)
          (r8_depth_dbl_eq_pred hb hj) (f' + 1) bank e₀ he₀
        exact r8_agreeOutside_trans (r8_agreeOutside_mono (Nat.le_succ r') ih)
          (r8_agreeOutside_update e₀.2.2 hj true (by omega))

noncomputable def r8_binomErr (m N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), if m ≤ k then (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N else 0

theorem r8_binomErr_nonneg (m N : ℕ) : 0 ≤ r8_binomErr m N := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> positivity

theorem r8_binomErr_zero (N : ℕ) : r8_binomErr 0 N = 1 := by
  dsimp only [r8_binomErr]
  simp only [Nat.zero_le, ite_true, ← Finset.sum_mul]
  have hsum : (∑ x ∈ Finset.range (N + 1), (N.choose x : ℝ)) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [hsum]
  have hpow : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  exact hpow

theorem r8_binomErr_le_one (m N : ℕ) : r8_binomErr m N ≤ 1 := by
  rw [← r8_binomErr_zero N]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : m ≤ k
  · simp [hk]
  · simp [hk]

theorem r8_binomErr_le_of_le {m₁ m₂ N : ℕ} (hm : m₁ ≤ m₂) :
    r8_binomErr m₂ N ≤ r8_binomErr m₁ N := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h2 : m₂ ≤ k
  · simp [h2, le_trans hm h2]
  · by_cases h1 : m₁ ≤ k
    · simp [h2, h1]
    · simp [h2, h1]

theorem r8_binomErr_succ_rec {m N : ℕ} (hm : 1 ≤ m) :
    r8_binomErr m (N + 1) =
      (1 / 2 : ℝ) * r8_binomErr m N + (1 / 2 : ℝ) * r8_binomErr (m - 1) N := by
  dsimp only [r8_binomErr]
  rw [Finset.sum_range_succ']
  have h0 : (if m ≤ 0 then ((N + 1).choose 0 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) else 0) = 0 := by
    rw [if_neg (by omega)]
  rw [h0, add_zero]
  have hsplit : (∑ k ∈ Finset.range (N + 1),
      if m ≤ k + 1 then ((N + 1).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (N + 1) else 0) =
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range (N + 1),
        if m ≤ k + 1 then (N.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ N else 0) +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range (N + 1),
        if m - 1 ≤ k then (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : m ≤ k + 1 ↔ m - 1 ≤ k := by omega
    by_cases hk : m ≤ k + 1
    · have hk' : m - 1 ≤ k := hiff.mp hk
      rw [if_pos hk, if_pos hk, if_pos hk', Nat.choose_succ_succ', Nat.cast_add, pow_succ']
      ring
    · have hk' : ¬ (m - 1 ≤ k) := mt hiff.mpr hk
      rw [if_neg hk, if_neg hk, if_neg hk']
      ring
  rw [hsplit]
  congr 2
  have hlhs : (∑ k ∈ Finset.range (N + 1),
      if m ≤ k + 1 then (N.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ N else 0) =
      ∑ k ∈ Finset.range N, if m ≤ k + 1 then (N.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ N else 0 := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, ite_self, add_zero]
  have hrhs : (∑ k ∈ Finset.range (N + 1),
      if m ≤ k then (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N else 0) =
      ∑ k ∈ Finset.range N, if m ≤ k + 1 then (N.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ N else 0 := by
    rw [Finset.sum_range_succ', if_neg (by omega : ¬ m ≤ 0), add_zero]
  rw [hlhs, hrhs]

theorem r8_binomErr_le_succ (m N : ℕ) : r8_binomErr m N ≤ r8_binomErr m (N + 1) := by
  by_cases hm : m = 0
  · subst hm; rw [r8_binomErr_zero, r8_binomErr_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [r8_binomErr_succ_rec hm1]
    have hle := r8_binomErr_le_of_le (N := N) (Nat.sub_le m 1)
    linarith

theorem r8_binomErr_le_add (m N₁ N₂ : ℕ) (hN : N₁ ≤ N₂) :
    r8_binomErr m N₁ ≤ r8_binomErr m N₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc]
      exact ih.trans (r8_binomErr_le_succ m (N₁ + k))

theorem r8_errBound_le_binomErr (b : ℕ) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)) (f R : ℕ) (bank : Fin (2 ^ b) → Bool),
      r8_abortProb b r j f bank +
        ((r8_rotOutcome b r j f bank).map fun e =>
          e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum ≤
      r8_binomErr f ((R + 1) + f)
  | 0, _, f, R, _ => by
      simp only [r8_abortProb, r8_rotOutcome, List.map_singleton, List.sum_singleton, one_mul,
        zero_add]
      have heq : (R + 1) + f = (R + f) + 1 := by omega
      rw [heq]
      exact r8_binomErr_le_succ f (R + f)
  | _ + 1, _, 0, R, _ => by
      simp only [r8_abortProb, r8_rotOutcome, List.map_nil, List.sum_nil, add_zero]
      rw [r8_binomErr_zero]
  | r' + 1, j, f' + 1, R, bank => by
      dsimp only [r8_abortProb, r8_rotOutcome]
      split_ifs
      · simp only [List.map_cons, List.sum_cons, List.map_map]
        have hmap : ((r8_rotOutcome b r' (r8_dbl b j) f' (Function.update bank j false)).map
            ((fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)) ∘
              fun e => ((1 / 2 : ℝ) * e.1, e.2))).sum =
            (1 / 2 : ℝ) * ((r8_rotOutcome b r' (r8_dbl b j) f'
              (Function.update bank j false)).map
              fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum := by
          rw [r8_list_sum_map_mul_left]
          refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
          simp [Function.comp_apply, mul_assoc]
        rw [hmap]
        have ih := r8_errBound_le_binomErr b r' (r8_dbl b j) f' R (Function.update bank j false)
        have hrec := r8_binomErr_succ_rec (m := f' + 1) (N := R + f' + 1) (by omega)
        have heq1 : R + 1 + (f' + 1) = (R + f' + 1) + 1 := by omega
        have heq2 : R + (f' + 1) = R + f' + 1 := by omega
        have heq3 : (R + 1) + f' = R + f' + 1 := by omega
        have hrec' : r8_binomErr (f' + 1) (R + 1 + (f' + 1)) =
            (1 / 2 : ℝ) * r8_binomErr (f' + 1) (R + (f' + 1)) +
              (1 / 2 : ℝ) * r8_binomErr f' ((R + 1) + f') := by
          rw [heq1, hrec, heq2, heq3]; simp
        rw [hrec']
        linarith
      · have hmap : (((r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map fun e =>
            (e.1, e.2.1, Function.update e.2.2 j true)).map
            fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum =
            ((r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map
              fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum := by
          rw [List.map_map]
          rfl
        rw [hmap]
        exact r8_errBound_le_binomErr b r' (r8_dbl b j) (f' + 1) R bank

open Classical in
private theorem r8_compileGridRot_decomp_true
    (n b a_P : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P))
    (r' : ℕ) (j : Fin (2 ^ b)) (hj : r8_depth b j = r' + 1)
    (f' : ℕ) (bank : Fin (2 ^ b) → Bool) (hbank : bank j = true)
    (target : Fin (r8_N n b a_P)) (htarg : r8_ValidTarget n b a_P (r' + 1) target)
    (cont : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
    (m_ref : ℕ)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ)
    (hσ : WildeQIT.IsDensityOperator σ)
    (hanc : r8_HasAncStateLe n b a_P (r' + 1) m_ref bank σ)
    (hrec_all : ∀ (f'' : ℕ) (b'' : Fin (2 ^ b) → Bool) (targ'' : Fin (r8_N n b a_P)),
      r8_ValidTarget n b a_P r' targ'' →
      ∀ (k₀ : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
        (σ'' : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
          (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        WildeQIT.IsDensityOperator σ'' → r8_HasAncStateLe n b a_P r' m_ref b'' σ'' →
        ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
          (r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' targ'' k₀).channelRef m_ref σ'' =
            (r8_abortProb b r' (r8_dbl b j) f'' b'' : ℂ) • σ_err +
              ((r8_rotOutcome b r' (r8_dbl b j) f'' b'').map fun e =>
                (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                  (r8_unitConj (r8_rotOnWire (r8_θgrid b (r8_dbl b j)) targ'')
                    (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ''))).sum) :
    ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
      (r8_compileGridRot n b a_P P (r' + 1) j (f' + 1) bank target cont).channelRef m_ref σ =
        (r8_abortProb b (r' + 1) j (f' + 1) bank : ℂ) • σ_err +
          ((r8_rotOutcome b (r' + 1) j (f' + 1) bank).map fun e =>
            (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
                (r8_syncBankBelow n b a_P (r' + 1) m_ref e.2.2 σ))).sum := by
  dsimp only [r8_compileGridRot]
  rw [if_pos hbank]
  have hne : target ≠ r8_spareWire n b a_P j :=
    (htarg.1 j (by omega) (by omega)).2.1
  rw [dif_pos hne]
  let w1_bank : Fin 1 ↪ Fin (r8_N n b a_P) :=
    ⟨fun _ => r8_spareWire n b a_P j, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩
  let bank₁ := Function.update bank j false
  have hpure_j : r8_HasPureWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ := by
    have h := hanc.2.1 j (by omega) (by omega)
    simpa [r8_spareVec, hbank] using h
  have hinj := r8s2_stateInjection_step (r8_N n b a_P) m_ref target
    (r8_spareWire n b a_P j) hne (r8_θgrid b j) σ hpure_j
  dsimp only at hinj
  have hfl_eq :
      r8_unitConj (embedOp r8s2_resetFalseCirc.unitary w1_bank)
        (r8_unitConj (AdaptiveCircuit.proj (r8_spareWire n b a_P j) false)
          (r8_unitConj (embedOp (cnotApp r8s2_cnot_mem_cliffordTS target
            (r8_spareWire n b a_P j) hne).gate.mat
            (cnotApp r8s2_cnot_mem_cliffordTS target
              (r8_spareWire n b a_P j) hne).wires) σ)) =
      ((1 / 2 : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
        (r8_traceAndSetWire (r8_spareWire n b a_P j) plusVec σ) := hinj.1
  have htr_eq :
      r8_unitConj (embedOp r8s2_resetTrueCirc.unitary w1_bank)
        (r8_unitConj (AdaptiveCircuit.proj (r8_spareWire n b a_P j) true)
          (r8_unitConj (embedOp (cnotApp r8s2_cnot_mem_cliffordTS target
            (r8_spareWire n b a_P j) hne).gate.mat
            (cnotApp r8s2_cnot_mem_cliffordTS target
              (r8_spareWire n b a_P j) hne).wires) σ)) =
      ((1 / 2 : ℝ) : ℂ) • r8_unitConj (r8_rotOnWire (-r8_θgrid b j) target)
        (r8_traceAndSetWire (r8_spareWire n b a_P j) plusVec σ) := hinj.2
  let σ_set : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
      (Fin m_ref × Qubits (r8_N n b a_P)) ℂ :=
    r8_traceAndSetWire (r8_spareWire n b a_P j) plusVec σ
  have hσ_set_dens : WildeQIT.IsDensityOperator σ_set :=
    r8s2_traceAndSetWire_isDensityOperator (r8_spareWire n b a_P j) plusVec
      r8s2_norm_sq_plusVec hσ
  have hanc_set : r8_HasAncStateLe n b a_P (r' + 1) m_ref bank₁ σ_set := by
    have h := r8_hasAncStateLe_update_spare j false hanc
    simpa [r8_spareVec, bank₁] using h
  let σ_neg : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
      (Fin m_ref × Qubits (r8_N n b a_P)) ℂ :=
    r8_unitConj (r8_rotOnWire (-r8_θgrid b j) target) σ_set
  have hσ_neg_dens : WildeQIT.IsDensityOperator σ_neg :=
    r8s2_unitConj_isDensityOperator
      (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _)
      hσ_set_dens
  have hanc_neg : r8_HasAncStateLe n b a_P r' m_ref bank₁ σ_neg := by
    refine r8_hasAncStateLe_unitConj_of_valid _ _ (fun _ =>
      r8_validTarget_mono (Nat.le_succ r') htarg) ?_
    exact r8_hasAncStateLe_mono (Nat.le_succ r') hanc_set
  obtain ⟨σ_err, hσ_err, hih⟩ := hrec_all f' bank₁ target
    (r8_validTarget_mono (Nat.le_succ r') htarg) cont σ_neg hσ_neg_dens hanc_neg
  refine ⟨σ_err, hσ_err, ?_⟩
  rw [r8s2_channelRef_gate, r8s2_channelRef_measure,
    r8s2_channelRef_prependCircuit, r8s2_channelRef_prependCircuit,
    r8s1_liftCircuit_unitary, r8s1_liftCircuit_unitary,
    hfl_eq, htr_eq, r8s2_channelRef_smul, r8s2_channelRef_smul, hih]
  have hanc_r_bank1 : r8_HasAncStateLe n b a_P r' m_ref bank₁ σ := by
    refine ⟨fun v h1 h2 => hanc.1 v h1 (le_trans h2 (Nat.le_succ r')),
      fun v h1 h2 => ?_,
      fun v h1 h2 k => hanc.2.2.1 v h1 (le_trans h2 (Nat.le_succ r')) k,
      hanc.2.2.2⟩
    have hvj : v ≠ j := by rintro rfl; omega
    have hupd : bank₁ v = bank v := Function.update_of_ne hvj false bank
    simpa [r8_spareVec, hupd] using hanc.2.1 v h1 (le_trans h2 (Nat.le_succ r'))
  have hsync_fl : r8_syncBankBelow n b a_P (r' + 1) m_ref bank₁ σ = σ_set := by
    rw [r8_syncBankBelow_succ_eq_traceAndSet hj
      (fun v _ hvn => Function.update_of_ne hvn false bank) hanc]
    rw [r8_syncBankBelow_of_hasAncStateLe bank₁ hanc_r_bank1]
    simp [σ_set, r8_spareVec]
  have hsync_tr : ∀ e ∈ r8_rotOutcome b r' (r8_dbl b j) f' bank₁,
      r8_unitConj (r8_rotOnWire (r8_θgrid b (r8_dbl b j)) target)
        (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ_neg) =
      r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
        (r8_syncBankBelow n b a_P (r' + 1) m_ref e.2.2 σ) := by
    intro e he
    have he_agr := r8_rotOutcome_agreeOutside b hb r' (r8_dbl b j)
      (r8_depth_dbl_eq_pred hb hj) f' bank₁ e he
    have hcomm : r8_syncBankBelow n b a_P r' m_ref e.2.2 σ_neg =
        r8_unitConj (r8_rotOnWire (-r8_θgrid b j) target)
          (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ_set) := by
      dsimp only [σ_neg, r8_rotOnWire]
      exact r8_syncBankBelow_comm_unitConj_embedOp e.2.2 _ _
        (fun _ => r8_validTarget_mono (Nat.le_succ r') htarg) σ_set
    rw [hcomm, ← r8s2_unitConj_mul, ← r8_rotOnWire_two_θgrid, ← r8s2_rotOnWire_add]
    have h2m : 2 * r8_θgrid b j + -r8_θgrid b j = r8_θgrid b j := by ring
    rw [h2m]
    congr 1
    have hej : e.2.2 j = false := (r8_agreeOutside_at_pred hj he_agr).trans (by simp [bank₁])
    have hsucc := r8_syncBankBelow_succ_eq_traceAndSet hj
      (fun v hv hvn => by
        have h1 := he_agr v (Or.inr (by omega))
        have h2 := Function.update_of_ne hvn false bank
        exact h1.trans h2) hanc
    rw [hsucc]
    have hvec : r8_spareVec b e.2.2 j = plusVec := by simp [r8_spareVec, hej]
    rw [hvec]
    exact r8_syncBankBelow_comm_traceAndSetWire (r := r') e.2.2
      (fun v _ hv => by
        intro hsp
        have hvj : v = j := (r8_spareWire_inj hsp).symm
        subst hvj; omega) plusVec σ
  simp only [r8_abortProb, r8_rotOutcome, if_pos hbank, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, Complex.ofReal_mul, smul_add, smul_smul]
  dsimp only [σ_set] at hsync_fl
  rw [← hsync_fl]
  have hmap_sum :
      ((1 / 2 : ℝ) : ℂ) •
        ((r8_rotOutcome b r' (r8_dbl b j) f' bank₁).map fun e =>
          (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
            (r8_unitConj (r8_rotOnWire (r8_θgrid b (r8_dbl b j)) target)
              (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ_neg))).sum =
      ((r8_rotOutcome b r' (r8_dbl b j) f' bank₁).map fun e =>
        (((1 / 2 : ℝ) : ℂ) * (e.1 : ℂ)) • (cont e.2.1 e.2.2).channelRef m_ref
          (r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
            (r8_syncBankBelow n b a_P (r' + 1) m_ref e.2.2 σ))).sum := by
    rw [r8_list_sum_map_smul]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    rw [smul_smul, hsync_tr e he]
  rw [hmap_sum]
  dsimp only [bank₁]
  abel

open Classical in
private theorem r8_compileGridRot_decomp_false
    (n b a_P : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    (r' : ℕ) (j : Fin (2 ^ b)) (hj : r8_depth b j = r' + 1)
    (f' : ℕ) (bank : Fin (2 ^ b) → Bool) (hbank : bank j ≠ true)
    (target : Fin (r8_N n b a_P)) (htarg : r8_ValidTarget n b a_P (r' + 1) target)
    (cont : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
    (m_ref : ℕ)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ)
    (hσ : WildeQIT.IsDensityOperator σ)
    (hanc : r8_HasAncStateLe n b a_P (r' + 1) m_ref bank σ)
    (hrec_all : ∀ (f'' : ℕ) (b'' : Fin (2 ^ b) → Bool) (targ'' : Fin (r8_N n b a_P)),
      r8_ValidTarget n b a_P r' targ'' →
      ∀ (k₀ : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
        (σ'' : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
          (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        WildeQIT.IsDensityOperator σ'' → r8_HasAncStateLe n b a_P r' m_ref b'' σ'' →
        ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
          (r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' targ'' k₀).channelRef m_ref σ'' =
            (r8_abortProb b r' (r8_dbl b j) f'' b'' : ℂ) • σ_err +
              ((r8_rotOutcome b r' (r8_dbl b j) f'' b'').map fun e =>
                (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                  (r8_unitConj (r8_rotOnWire (r8_θgrid b (r8_dbl b j)) targ'')
                    (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ''))).sum) :
    ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
      (r8_compileGridRot n b a_P P (r' + 1) j (f' + 1) bank target cont).channelRef m_ref σ =
        (r8_abortProb b (r' + 1) j (f' + 1) bank : ℂ) • σ_err +
          ((r8_rotOutcome b (r' + 1) j (f' + 1) bank).map fun e =>
            (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
                (r8_syncBankBelow n b a_P (r' + 1) m_ref e.2.2 σ))).sum := by
  dsimp only [r8_compileGridRot]
  rw [if_neg hbank]
  have hbf : bank j = false := Bool.eq_false_of_not_eq_true hbank
  have hvalid : target ≠ r8_catWire n b a_P j ∧
      target ≠ r8_spareWire n b a_P j ∧
      ∀ k : Fin (1 + a_P), target ≠ r8_scratchWire n b a_P j k :=
    htarg.1 j (by omega) (by omega)
  rw [dif_pos hvalid]
  let emb := r8_emb4P n b a_P j target hvalid
  let cont' : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P) :=
    fun f'' b'' =>
      r8_resetScratch a_P (fun r => emb (Fin.natAdd 4 r))
        (r8s2_resetWireCirc (emb ⟨3, by omega⟩)
          (cont f'' (Function.update b'' j true)))
  have hvalid_emb := r8_validTarget_emb4P hj htarg hvalid
  have horac_arg : ∀ (w : Fin (4 + a_P))
      (k₀ : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
      (σ' : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
        (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      WildeQIT.IsDensityOperator σ' → r8_HasAncStateLe n b a_P r' m_ref bank σ' →
      ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
        (r8_compileGridRot n b a_P P r' (r8_dbl b j) (f' + 1) bank (emb w) k₀).channelRef
            m_ref σ' =
          (r8_abortProb b r' (r8_dbl b j) (f' + 1) bank : ℂ) • σ_err +
            ((r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank).map fun e =>
              (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                (r8_unitConj (r8_rotOnWire (2 * r8_θgrid b j) (emb w))
                  (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ'))).sum := by
    intro w k₀ σ' hσ' hInv'
    obtain ⟨σ_e, hσ_e, hrec⟩ := hrec_all (f' + 1) bank (emb w) (hvalid_emb w) k₀ σ' hσ' hInv'
    refine ⟨σ_e, hσ_e, ?_⟩
    rw [hrec]
    exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun e _ => by
      rw [r8_rotOnWire_two_θgrid]))
  have hdecomp := r8_inlineQuery_budget1_decomp P emb
    (fun w' f'' b'' k₀ =>
      r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' w' k₀)
    (f' + 1) bank cont'
    (r8_θgrid b j)
    (r8_abortProb b r' (r8_dbl b j) (f' + 1) bank)
    (r8_rotOutcome b r' (r8_dbl b j) (f' + 1) bank)
    (fun b' X => r8_syncBankBelow n b a_P r' m_ref b' X)
    (fun b' X Y => r8_syncBankBelow_add n b a_P r' m_ref b' X Y)
    (fun b' a X => r8_syncBankBelow_smul n b a_P r' m_ref b' a X)
    (fun b' {r_g} M w X => r8_syncBankBelow_comm_unitConj_embedOp (r := r') b' M
      (w.trans emb) (fun i => hvalid_emb (w i)) X)
    (fun b' q b_m X => r8_syncBankBelow_comm_proj (r := r') b' (hvalid_emb q) b_m X)
    (fun X => r8_HasAncStateLe n b a_P r' m_ref bank X)
    (fun g X hX => r8_hasAncStateLe_unitConj_of_valid g.gate.mat (g.wires.trans emb)
      (fun i => hvalid_emb (g.wires i)) hX)
    (fun q b_m p X Y hp hX hdec => r8_hasAncStateLe_proj_of_valid (hvalid_emb q) b_m p hp hX hdec)
    horac_arg
    4 hP_budget σ hσ (r8_hasAncStateLe_mono (Nat.le_succ r') hanc)
  obtain ⟨σ_err, hσ_err, hdeq⟩ := hdecomp
  refine ⟨σ_err, hσ_err, ?_⟩
  dsimp only [r8_abortProb, r8_rotOutcome]
  rw [if_neg hbank, if_neg hbank, hdeq]
  congr 1
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  dsimp only [Function.comp_apply, cont']
  rw [r8_resetScratch_channelRef, r8s2_resetWireCirc_channelRef]
  have hdisj_scr : ∀ (q_scr : Fin (r8_N n b a_P)),
      (∃ k : Fin (1 + a_P), q_scr = r8_scratchWire n b a_P j k) →
      ∀ v : Fin (2 ^ b), 1 ≤ r8_depth b v → r8_depth b v ≤ r' →
        q_scr ≠ r8_spareWire n b a_P v := by
    rintro q_scr ⟨k, rfl⟩ v _ _
    exact (r8_spareWire_ne_scratch n b a_P v j k).symm
  have hcomm_3 : r8_traceAndSetWire (emb ⟨3, by omega⟩) (basisVec false)
      (r8_traceAndSetAll a_P (fun r => emb (Fin.natAdd 4 r)) (basisVec false)
        (r8_syncBankBelow n b a_P r' m_ref e.2.2
          ((r8_liftAdaptiveUniv emb (P.run (r8_θgrid b j))).channelRef m_ref σ))) =
      r8_syncBankBelow n b a_P r' m_ref e.2.2
        (r8_traceAndSetWire (emb ⟨3, by omega⟩) (basisVec false)
          (r8_traceAndSetAll a_P (fun r => emb (Fin.natAdd 4 r)) (basisVec false)
            ((r8_liftAdaptiveUniv emb (P.run (r8_θgrid b j))).channelRef m_ref σ))) := by
    have hcomm_a : ∀ (k : ℕ) (w : Fin k → Fin (r8_N n b a_P))
        (hw : ∀ r : Fin k, ∃ m : Fin (1 + a_P), w r = r8_scratchWire n b a_P j m)
        (X : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
          (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
        r8_traceAndSetAll k w (basisVec false) (r8_syncBankBelow n b a_P r' m_ref e.2.2 X) =
          r8_syncBankBelow n b a_P r' m_ref e.2.2 (r8_traceAndSetAll k w (basisVec false) X) := by
      intro k w hw X
      induction k generalizing X with
      | zero => rfl
      | succ k ih_k =>
          dsimp only [r8_traceAndSetAll]
          rw [← r8_syncBankBelow_comm_traceAndSetWire e.2.2
            (hdisj_scr _ (hw (Fin.last k))) (basisVec false) X]
          exact ih_k (fun r => w r.castSucc) (fun r => hw r.castSucc) _
    have hw3 : ∃ m : Fin (1 + a_P), emb ⟨3, by omega⟩ = r8_scratchWire n b a_P j m :=
      ⟨⟨0, by omega⟩, r8_emb4P_3 j target hvalid⟩
    have hw4 : ∀ r : Fin a_P, ∃ m : Fin (1 + a_P),
        emb (Fin.natAdd 4 r) = r8_scratchWire n b a_P j m := fun r =>
      ⟨⟨r.1 + 1, by omega⟩, r8_emb4P_natAdd4 j target hvalid r⟩
    rw [hcomm_a a_P _ hw4, r8_syncBankBelow_comm_traceAndSetWire e.2.2
      (hdisj_scr _ hw3) (basisVec false)]
  have h0 : r8_HasPureWire (emb 0) (resourceVec (r8_θgrid b j)) σ := by
    rw [r8_emb4P_0]
    exact hanc.1 j (by omega) (by omega)
  have h2 : r8_HasPureWire (emb 2) plusVec σ := by
    rw [show (2 : Fin (4 + a_P)) = ⟨2, by omega⟩ from
      Fin.ext (by change 2 % (4 + a_P) = 2; exact Nat.mod_eq_of_lt (by omega)), r8_emb4P_2]
    have h := hanc.2.1 j (by omega) (by omega)
    simpa [r8_spareVec, hbf] using h
  have h3 : r8_HasPureWire (emb 3) (basisVec false) σ := by
    rw [show (3 : Fin (4 + a_P)) = ⟨3, by omega⟩ from
      Fin.ext (by change 3 % (4 + a_P) = 3; exact Nat.mod_eq_of_lt (by omega)), r8_emb4P_3]
    exact hanc.2.2.1 j (by omega) (by omega) ⟨0, by omega⟩
  have hscr : ∀ r : Fin a_P,
      r8_HasPureWire (emb (Fin.natAdd 4 r)) (basisVec false) σ := fun r => by
    rw [r8_emb4P_natAdd4]
    exact hanc.2.2.1 j (by omega) (by omega) ⟨r.1 + 1, by omega⟩
  have hph := r8_phaseHalving_wrapper a_P P hP_eq emb (r8_θgrid b j) σ h0 h2 h3 hscr
  have h3_comm :
      r8_traceAndSetWire (emb ⟨3, by omega⟩) (basisVec false)
        (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (emb 1))
          (r8_traceAndSetWire (emb 2) (resourceVec (r8_θgrid b j)) σ)) =
      r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
        (r8_traceAndSetWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ) := by
    rw [show (1 : Fin (4 + a_P)) = ⟨1, by omega⟩ from
        Fin.ext (by change 1 % (4 + a_P) = 1; exact Nat.mod_eq_of_lt (by omega)),
      show (2 : Fin (4 + a_P)) = ⟨2, by omega⟩ from
        Fin.ext (by change 2 % (4 + a_P) = 2; exact Nat.mod_eq_of_lt (by omega)),
      r8_emb4P_1, r8_emb4P_2]
    have h3_ne_targ : r8_scratchWire n b a_P j ⟨0, by omega⟩ ≠ target :=
      (hvalid.2.2 ⟨0, by omega⟩).symm
    have h3_ne_sp : r8_scratchWire n b a_P j ⟨0, by omega⟩ ≠ r8_spareWire n b a_P j :=
      (r8_spareWire_ne_scratch n b a_P j j ⟨0, by omega⟩).symm
    have h3_eq := r8_emb4P_3 j target hvalid
    rw [h3_eq]
    have hrot_comm := r8s2_traceAndSetWire_unitConj_embedOp (Gate.ofMatrix1 (rot (r8_θgrid b j))).mat
      (⟨fun _ => target, fun i₁ i₂ _ => Subsingleton.elim i₁ i₂⟩ : Fin 1 ↪ Fin (r8_N n b a_P))
      (by rintro ⟨i, hi⟩; exact h3_ne_targ hi.symm)
      (basisVec false) (r8_traceAndSetWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ)
    dsimp only [r8_rotOnWire]
    rw [← hrot_comm, r8s2_traceAndSetWire_comm h3_ne_sp]
    have h3p := hanc.2.2.1 j (by omega) (by omega) ⟨0, by omega⟩
    dsimp only [r8_HasPureWire] at h3p
    rw [h3p]
  rw [hcomm_3, hph, h3_comm]
  have hcomm_rot : r8_syncBankBelow n b a_P r' m_ref e.2.2
      (r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
        (r8_traceAndSetWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ)) =
      r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
        (r8_syncBankBelow n b a_P r' m_ref e.2.2
          (r8_traceAndSetWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ)) := by
    dsimp only [r8_rotOnWire]
    exact r8_syncBankBelow_comm_unitConj_embedOp e.2.2 _ _
      (fun _ => r8_validTarget_mono (Nat.le_succ r') htarg) _
  rw [hcomm_rot]
  have he_agr := r8_rotOutcome_agreeOutside b hb r' (r8_dbl b j)
    (r8_depth_dbl_eq_pred hb hj) (f' + 1) bank e he
  have hsync_upd : r8_syncBankBelow n b a_P r' m_ref e.2.2
      (r8_traceAndSetWire (r8_spareWire n b a_P j) (resourceVec (r8_θgrid b j)) σ) =
      r8_syncBankBelow n b a_P (r' + 1) m_ref (Function.update e.2.2 j true) σ := by
    have hsucc := r8_syncBankBelow_succ_eq_traceAndSet (b' := Function.update e.2.2 j true) hj
      (fun v _ hvn => by
        rw [Function.update_of_ne hvn]
        exact he_agr v (Or.inr (by omega))) hanc
    rw [hsucc]
    have hvec : r8_spareVec b (Function.update e.2.2 j true) j = resourceVec (r8_θgrid b j) := by
      simp [r8_spareVec]
    rw [hvec]
    have hsync_eq : r8_syncBankBelow n b a_P r' m_ref (Function.update e.2.2 j true) σ =
        r8_syncBankBelow n b a_P r' m_ref e.2.2 σ := by
      refine r8_syncBankList_congr (Function.update e.2.2 j true) e.2.2 (r8_depthListLe b r')
        (fun v hv => ?_) σ
      have hv_le := (r8_mem_depthListLe.mp hv).2
      have hvj : v ≠ j := by intro heq; subst heq; omega
      exact Function.update_of_ne hvj true e.2.2
    rw [hsync_eq]
    exact r8_syncBankBelow_comm_traceAndSetWire (r := r') e.2.2
      (fun v _ hv => by
        intro hsp
        have hvj : v = j := (r8_spareWire_inj hsp).symm
        subst hvj; omega)
      (resourceVec (r8_θgrid b j)) σ
  rw [hsync_upd]

open Classical in
theorem r8_compileGridRot_decomp
    (n b a_P : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ)) :
    ∀ (r : ℕ) (j : Fin (2 ^ b)), r8_depth b j = r →
      ∀ (f : ℕ) (bank : Fin (2 ^ b) → Bool) (target : Fin (r8_N n b a_P)),
        r8_ValidTarget n b a_P r target →
        ∀ (cont : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
          (m_ref : ℕ)
          (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
            (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
          WildeQIT.IsDensityOperator σ →
          r8_HasAncStateLe n b a_P r m_ref bank σ →
          ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
            (r8_compileGridRot n b a_P P r j f bank target cont).channelRef m_ref σ =
              (r8_abortProb b r j f bank : ℂ) • σ_err +
                ((r8_rotOutcome b r j f bank).map fun e =>
                  (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                    (r8_unitConj (r8_rotOnWire (r8_θgrid b j) target)
                      (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))).sum := by
  intro r
  induction r with
  | zero =>
      intro j hj f bank target _ cont m_ref σ hσ _
      refine ⟨σ, hσ, ?_⟩
      dsimp only [r8_compileGridRot, r8_abortProb, r8_rotOutcome]
      rw [Complex.ofReal_zero, zero_smul, zero_add, List.map_singleton, List.sum_singleton,
        Complex.ofReal_one, one_smul, r8_applyS_channelRef, r8_syncBankBelow_zero]
      have hdvd : 2 ^ (b - 2) ∣ j.1 := (r8_depth_eq_zero_iff hb j).mp hj
      rw [r8_θgrid_base_eq hb hdvd]
  | succ r' ih =>
      intro j hj f bank target htarg cont m_ref σ hσ hanc
      cases f with
      | zero =>
          refine ⟨σ, hσ, ?_⟩
          simp [r8_compileGridRot, r8_abortProb, r8_rotOutcome,
            AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
      | succ f' =>
          have hrec_all : ∀ (f'' : ℕ) (b'' : Fin (2 ^ b) → Bool) (targ'' : Fin (r8_N n b a_P)),
              r8_ValidTarget n b a_P r' targ'' →
              ∀ (k₀ : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
                (σ'' : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
                  (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
                WildeQIT.IsDensityOperator σ'' → r8_HasAncStateLe n b a_P r' m_ref b'' σ'' →
                ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
                  (r8_compileGridRot n b a_P P r' (r8_dbl b j) f'' b'' targ'' k₀).channelRef m_ref σ'' =
                    (r8_abortProb b r' (r8_dbl b j) f'' b'' : ℂ) • σ_err +
                      ((r8_rotOutcome b r' (r8_dbl b j) f'' b'').map fun e =>
                        (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                          (r8_unitConj (r8_rotOnWire (r8_θgrid b (r8_dbl b j)) targ'')
                            (r8_syncBankBelow n b a_P r' m_ref e.2.2 σ''))).sum :=
            fun f'' b'' targ'' htarg'' k₀ σ'' hσ'' hanc'' =>
              ih (r8_dbl b j) (r8_depth_dbl_eq_pred hb hj) f'' b'' targ'' htarg'' k₀ m_ref σ'' hσ'' hanc''
          by_cases hbank : bank j = true
          · exact r8_compileGridRot_decomp_true n b a_P hb P r' j hj f' bank hbank target htarg cont m_ref σ hσ hanc hrec_all
          · exact r8_compileGridRot_decomp_false n b a_P hb P hP_budget hP_eq r' j hj f' bank hbank target htarg cont m_ref σ hσ hanc hrec_all

open Classical in
theorem r8_compileGridRot_close
    (n b a_P : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    (r : ℕ) (j : Fin (2 ^ b)) (hj : r8_depth b j = r)
    (f : ℕ) (bank : Fin (2 ^ b) → Bool) (q : Fin n)
    (cont : ℕ → (Fin (2 ^ b) → Bool) → AdaptiveCircuit CliffordTS (r8_N n b a_P))
    (m_ref R : ℕ) (C_extra : ℝ) (hC_extra : 0 ≤ C_extra)
    (ideal_rest : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ →
      Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ)
    (hideal_dens : ∀ ρ, WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator (ideal_rest ρ))
    (hcont : ∀ f' b' τ, WildeQIT.IsDensityOperator τ →
      r8_HasAncStateLe n b a_P (b - 2) m_ref b' τ →
      WildeQIT.traceDist
        (r8_partialTraceAnc (n := n) (a := r8_a b a_P) ((cont f' b').channelRef m_ref τ))
        (ideal_rest (r8_partialTraceAnc (n := n) (a := r8_a b a_P) τ)) ≤
        2 * r8_binomErr f' (R + f') + C_extra)
    (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P)) (Fin m_ref × Qubits (r8_N n b a_P)) ℂ)
    (hσ : WildeQIT.IsDensityOperator σ)
    (hanc : r8_HasAncStateLe n b a_P (b - 2) m_ref bank σ) :
    WildeQIT.traceDist
      (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
        ((r8_compileGridRot n b a_P P r j f bank (r8_dataWire q) cont).channelRef m_ref σ))
      (ideal_rest (r8_unitConj (r8_rotOnWire (r8_θgrid b j) q)
        (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ))) ≤
      2 * r8_binomErr f ((R + 1) + f) + C_extra := by
  have hr_le : r ≤ b - 2 := by rw [← hj]; exact r8_depth_le b j
  obtain ⟨σ_err, hσ_err, hdec⟩ := r8_compileGridRot_decomp n b a_P hb P hP_budget hP_eq
    r j hj f bank (r8_dataWire q) (r8_validTarget_dataWire n b a_P r q) cont m_ref σ hσ
    (r8_hasAncStateLe_mono hr_le hanc)
  let ρ_data := r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ
  have hρ_data : WildeQIT.IsDensityOperator ρ_data := r8s1_isDensityOperator_partialTraceAnc hσ
  let ρ_rot := r8_unitConj (r8_rotOnWire (r8_θgrid b j) q) ρ_data
  have hρ_rot : WildeQIT.IsDensityOperator ρ_rot :=
    r8s2_unitConj_isDensityOperator
      (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _) hρ_data
  let ideal := ideal_rest ρ_rot
  have hideal : WildeQIT.IsDensityOperator ideal := hideal_dens ρ_rot hρ_rot
  let p_ab := r8_abortProb b r j f bank
  let D_out := r8_rotOutcome b r j f bank
  have hpab0 : 0 ≤ p_ab := r8_abortProb_nonneg b r j f bank
  have hsum_w : p_ab + (D_out.map Prod.fst).sum = 1 := r8_abortProb_add_sum_weights b r j f bank
  have hideal_decomp : ideal = (p_ab : ℂ) • ideal + (D_out.map fun e => (e.1 : ℂ) • ideal).sum := by
    have hms : (D_out.map fun e => (e.1 : ℂ) • ideal).sum =
        (((D_out.map Prod.fst).sum : ℝ) : ℂ) • ideal := by
      clear hpab0 hsum_w
      induction D_out with
      | nil => simp
      | cons e es ih_es =>
          simp only [List.map_cons, List.sum_cons, ih_es, Complex.ofReal_add, add_smul]
    rw [hms, ← add_smul, ← Complex.ofReal_add, hsum_w, Complex.ofReal_one, one_smul]
  have h_pt_dec : r8_partialTraceAnc (n := n) (a := r8_a b a_P)
      ((r8_compileGridRot n b a_P P r j f bank (r8_dataWire q) cont).channelRef m_ref σ) =
      (p_ab : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ_err +
        (D_out.map fun e => (e.1 : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
          ((cont e.2.1 e.2.2).channelRef m_ref
            (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
              (r8_syncBankBelow n b a_P r m_ref e.2.2 σ)))).sum := by
    rw [hdec, r8s1_partialTraceAnc_add, r8s1_partialTraceAnc_smul,
      r8s1_partialTraceAnc_list_sum, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    dsimp only [Function.comp_apply]
    exact r8s1_partialTraceAnc_smul _ _
  have hdiff : r8_partialTraceAnc (n := n) (a := r8_a b a_P)
      ((r8_compileGridRot n b a_P P r j f bank (r8_dataWire q) cont).channelRef m_ref σ) - ideal =
      (p_ab : ℂ) • (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ_err - ideal) +
        (D_out.map fun e => (e.1 : ℂ) •
          (r8_partialTraceAnc (n := n) (a := r8_a b a_P) ((cont e.2.1 e.2.2).channelRef m_ref
            (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
              (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).sum := by
    rw [h_pt_dec]
    conv_lhs => arg 2; rw [hideal_decomp]
    have hmap_sub :
        (D_out.map fun e => (e.1 : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
            ((cont e.2.1 e.2.2).channelRef m_ref
              (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
                (r8_syncBankBelow n b a_P r m_ref e.2.2 σ)))).sum -
          (D_out.map fun e => (e.1 : ℂ) • ideal).sum =
        (D_out.map fun e => (e.1 : ℂ) •
          (r8_partialTraceAnc (n := n) (a := r8_a b a_P) ((cont e.2.1 e.2.2).channelRef m_ref
            (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
              (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).sum := by
      clear h_pt_dec hdec hsum_w hpab0 hideal_decomp
      induction D_out with
      | nil => simp
      | cons e es ih_es =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih_es, smul_sub]
          abel
    rw [smul_sub, ← hmap_sub]
    abel
  have hherm_err : (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ_err - ideal).IsHermitian :=
    (r8s1_isDensityOperator_partialTraceAnc hσ_err).1.isHermitian.sub hideal.1.isHermitian
  have hherm_e : ∀ e ∈ D_out,
      ((e.1 : ℂ) • (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
        ((cont e.2.1 e.2.2).channelRef m_ref
          (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
            (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).IsHermitian := by
    intro e _
    refine r8s1_isHermitian_real_smul _ (Matrix.IsHermitian.sub ?_ hideal.1.isHermitian)
    exact (r8s1_isDensityOperator_partialTraceAnc
      (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _
        (r8s2_unitConj_isDensityOperator
          (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _)
          (r8_syncBankBelow_isDensityOperator e.2.2 hσ)))).1.isHermitian
  have hherm_sum : ((D_out.map fun e => (e.1 : ℂ) •
      (r8_partialTraceAnc (n := n) (a := r8_a b a_P) ((cont e.2.1 e.2.2).channelRef m_ref
        (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
          (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).sum).IsHermitian := by
    refine r8s1_isHermitian_list_sum _ fun M hM => ?_
    rw [List.mem_map] at hM
    rcases hM with ⟨e, he, rfl⟩
    exact hherm_e e he
  have hnorm_le : WildeQIT.traceDist
      (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
        ((r8_compileGridRot n b a_P P r j f bank (r8_dataWire q) cont).channelRef m_ref σ)) ideal ≤
      p_ab * 2 + (D_out.map fun e => e.1 * (2 * r8_binomErr e.2.1 (R + e.2.1) + C_extra)).sum := by
    unfold WildeQIT.traceDist
    rw [hdiff]
    calc WildeQIT.traceNorm
          ((p_ab : ℂ) • (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ_err - ideal) +
            (D_out.map fun e => (e.1 : ℂ) •
              (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                ((cont e.2.1 e.2.2).channelRef m_ref
                  (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
                    (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).sum)
        ≤ WildeQIT.traceNorm ((p_ab : ℂ) •
            (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ_err - ideal)) +
          WildeQIT.traceNorm ((D_out.map fun e => (e.1 : ℂ) •
            (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((cont e.2.1 e.2.2).channelRef m_ref
                (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
                  (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal)).sum) :=
          r8s1_traceNorm_add_le (r8s1_isHermitian_real_smul p_ab hherm_err) hherm_sum
      _ ≤ p_ab * 2 + (D_out.map fun e => e.1 * (2 * r8_binomErr e.2.1 (R + e.2.1) + C_extra)).sum := by
          refine add_le_add ?_ ?_
          · rw [r8s1_traceNorm_smul_of_nonneg hpab0 hherm_err]
            exact mul_le_mul_of_nonneg_left
              (r8s1_traceDist_density_le_two (r8s1_isDensityOperator_partialTraceAnc hσ_err) hideal) hpab0
          · refine le_trans (r8s1_traceNorm_list_sum_le _ (fun X hX => by
              rcases List.mem_map.mp hX with ⟨e, he, rfl⟩; exact hherm_e e he)) ?_
            rw [List.map_map]
            refine r8_list_sum_map_le _ _ _ (fun e he => ?_)
            dsimp only [Function.comp_apply]
            have he0 : 0 ≤ e.1 := r8_rotOutcome_nonneg b r j f bank e he
            have hherm_diff : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                ((cont e.2.1 e.2.2).channelRef m_ref
                  (r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
                    (r8_syncBankBelow n b a_P r m_ref e.2.2 σ))) - ideal).IsHermitian :=
              (r8s1_isDensityOperator_partialTraceAnc
                (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _
                  (r8s2_unitConj_isDensityOperator
                    (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _)
                    (r8_syncBankBelow_isDensityOperator e.2.2 hσ)))).1.isHermitian.sub
                hideal.1.isHermitian
            rw [r8s1_traceNorm_smul_of_nonneg he0 hherm_diff]
            refine mul_le_mul_of_nonneg_left ?_ he0
            let τ_e := r8_unitConj (r8_rotOnWire (r8_θgrid b j) (r8_dataWire q))
              (r8_syncBankBelow n b a_P r m_ref e.2.2 σ)
            have hτ_e_dens : WildeQIT.IsDensityOperator τ_e :=
              r8s2_unitConj_isDensityOperator
                (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _)
                (r8_syncBankBelow_isDensityOperator e.2.2 hσ)
            have hagr : r8_AgreeOutside b r bank e.2.2 :=
              r8_rotOutcome_agreeOutside b hb r j hj f bank e he
            have hτ_e_anc : r8_HasAncStateLe n b a_P (b - 2) m_ref e.2.2 τ_e :=
              r8_hasAncStateLe_unitConj_of_valid _ _ (fun _ => r8_validTarget_dataWire n b a_P (b - 2) q)
                (r8_syncBankBelow_hasAncStateLe hr_le hagr hanc)
            have hpt_eq : r8_partialTraceAnc (n := n) (a := r8_a b a_P) τ_e = ρ_rot := by
              dsimp only [τ_e, ρ_rot, ρ_data]
              rw [r8_partialTraceAnc_unitConj_rotOnWire_data, r8_syncBankBelow_partialTraceAnc]
            have hce := hcont e.2.1 e.2.2 τ_e hτ_e_dens hτ_e_anc
            rw [hpt_eq] at hce
            exact hce
  have hsum_split :
      (D_out.map fun e => e.1 * (2 * r8_binomErr e.2.1 (R + e.2.1) + C_extra)).sum =
        2 * (D_out.map fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum +
          C_extra * (D_out.map Prod.fst).sum := by
    clear hnorm_le hdiff h_pt_dec hideal_decomp hsum_w hpab0 hdec
    induction D_out with
    | nil => simp
    | cons e es ih_es =>
        simp only [List.map_cons, List.sum_cons, ih_es]
        ring
  have hweights_le : (D_out.map Prod.fst).sum ≤ 1 := by linarith
  have herr_main := r8_errBound_le_binomErr b r j f R bank
  calc WildeQIT.traceDist
        (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
          ((r8_compileGridRot n b a_P P r j f bank (r8_dataWire q) cont).channelRef m_ref σ)) ideal
      ≤ p_ab * 2 + (D_out.map fun e => e.1 * (2 * r8_binomErr e.2.1 (R + e.2.1) + C_extra)).sum :=
        hnorm_le
    _ = 2 * (p_ab + (D_out.map fun e => e.1 * r8_binomErr e.2.1 (R + e.2.1)).sum) +
          C_extra * (D_out.map Prod.fst).sum := by rw [hsum_split]; ring
    _ ≤ 2 * r8_binomErr f ((R + 1) + f) + C_extra * 1 := by
        refine add_le_add (mul_le_mul_of_nonneg_left herr_main (by norm_num))
          (mul_le_mul_of_nonneg_left hweights_le hC_extra)
    _ = 2 * r8_binomErr f ((R + 1) + f) + C_extra := by rw [mul_one]

/-! ### Full AdaptiveCircuit compiler using grid rotations and dyadic coin flips -/

theorem r8_embedOp_gate_eq_rotOnWire {N : ℕ} {g : Gate} (w : Fin g.arity ↪ Fin N)
    {θ : ℝ} (hg : g = Gate.ofMatrix1 (rot θ)) (h0 : 0 < g.arity) :
    embedOp g.mat w = r8_rotOnWire θ (w ⟨0, h0⟩) := by
  subst hg
  dsimp only [r8_rotOnWire]
  congr 1
  ext i
  have hi : i = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2))
  subst hi
  rfl

theorem r8_cliffordRot_cases {g : Gate} (hm : g ∈ CliffordRot) (hnc : g ∉ nonCliffordRot) :
    g = Gate.ofMatrix1 hadamard ∨ g = sGate ∨ g = Gate.ofMatrix2 cnot ∨
      ∃ k : ℤ, g = Gate.ofMatrix1 (rot ((k : ℝ) * (Real.pi / 2))) := by
  rcases hm with (rfl | rfl | rfl) | ⟨θ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ?_))
    by_contra hnot
    apply hnc
    refine ⟨θ, fun k hk => hnot ⟨k, congrArg Gate.ofMatrix1 (congrArg rot hk)⟩, rfl⟩

open Classical in
noncomputable def r8_compileGridA {n : ℕ} (b a_P t_coin : ℕ) (P : HalvingQuery (4 + a_P)) :
    AdaptiveCircuit CliffordRot n → ℕ → (Fin (2 ^ b) → Bool) →
    AdaptiveCircuit CliffordTS (r8_N n b a_P)
  | .done, _, _ => .done
  | .gate g next, f, bank =>
      if hg : g.gate ∈ nonCliffordRot then
        let θ : ℝ := Classical.choose hg
        let hEq : g.gate = Gate.ofMatrix1 (rot θ) := (Classical.choose_spec hg).2
        let h_ar : g.gate.arity = 1 := congrArg Gate.arity hEq
        let q : Fin n := g.wires ⟨0, by omega⟩
        let h : ℝ := 2 * Real.pi / ((2 ^ b : ℕ) : ℝ)
        let k_int : ℤ := Int.floor (θ / h)
        let p : ℝ := θ / h - (k_int : ℝ)
        let N_num : ℕ := Nat.floor (p * (2 : ℝ) ^ t_coin)
        let j_lo : Fin (2 ^ b) :=
          ⟨(k_int % (2 ^ b : ℤ)).toNat, by
            have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
            have h0 := Int.emod_nonneg k_int h2pos.ne'
            have hlt := Int.emod_lt_of_pos k_int h2pos
            rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
            exact_mod_cast hlt⟩
        let j_hi : Fin (2 ^ b) :=
          ⟨((k_int + 1) % (2 ^ b : ℤ)).toNat, by
            have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
            have h0 := Int.emod_nonneg (k_int + 1) h2pos.ne'
            have hlt := Int.emod_lt_of_pos (k_int + 1) h2pos
            rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
            exact_mod_cast hlt⟩
        let B_lo := r8_compileGridRot n b a_P P (r8_depth b j_lo) j_lo f bank
          (r8_dataWire q) (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
        let B_hi := r8_compileGridRot n b a_P P (r8_depth b j_hi) j_hi f bank
          (r8_dataWire q) (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
        r8_coinFlipCirc (r8_coinWire n b a_P) t_coin N_num B_lo B_hi
      else if hts : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = sGate ∨
          g.gate = Gate.ofMatrix2 cnot then
        have hmem : g.gate ∈ CliffordTS := by
          rcases hts with h1 | h2 | h3
          · rw [h1]; exact r8s2_hadamard_mem_cliffordTS
          · rw [h2]; exact r8s2_sGate_mem_cliffordTS
          · rw [h3]; exact r8s2_cnot_mem_cliffordTS
        .gate ⟨g.gate, hmem, g.wires.trans
          ⟨Fin.castAdd (r8_a b a_P), Fin.castAdd_injective n (r8_a b a_P)⟩⟩
          (r8_compileGridA b a_P t_coin P next f bank)
      else
        let hrot : ∃ k : ℤ, g.gate = Gate.ofMatrix1 (rot ((k : ℝ) * (Real.pi / 2))) := by
          rcases r8_cliffordRot_cases g.mem hg with h1 | h2 | h3 | hk
          · exact False.elim (hts (Or.inl h1))
          · exact False.elim (hts (Or.inr (Or.inl h2)))
          · exact False.elim (hts (Or.inr (Or.inr h3)))
          · exact hk
        let k_int : ℤ := Classical.choose hrot
        let hEq : g.gate = Gate.ofMatrix1 (rot ((k_int : ℝ) * (Real.pi / 2))) :=
          Classical.choose_spec hrot
        let h_ar : g.gate.arity = 1 := congrArg Gate.arity hEq
        let q : Fin n := g.wires ⟨0, by omega⟩
        r8_applyS (k_int % 4).toNat (r8_dataWire q)
          (r8_compileGridA b a_P t_coin P next f bank)
  | .measure q next, f, bank =>
      .measure (r8_dataWire q) (fun out => r8_compileGridA b a_P t_coin P (next out) f bank)

open Classical in
theorem r8_compileGridA_maxCountIn {n : ℕ} (b a_P t_coin : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (A : AdaptiveCircuit CliffordRot n) :
    ∀ (f : ℕ) (bank : Fin (2 ^ b) → Bool),
      (r8_compileGridA b a_P t_coin P A f bank).maxCountIn {tGate} ≤
        4 * (A.maxCountIn nonCliffordRot + f + r8_emptyCount bank) := by
  induction A with
  | done =>
      intro f bank
      simp [r8_compileGridA, AdaptiveCircuit.maxCountIn]
  | gate g next ih =>
      intro f bank
      dsimp only [r8_compileGridA]
      by_cases hg : g.gate ∈ nonCliffordRot
      · rw [dif_pos hg]
        refine le_trans (r8_coinFlipCirc_maxCountIn_tGate (r8_coinWire n b a_P) t_coin _ _ _) ?_
        have hcnt : AdaptiveCircuit.maxCountIn nonCliffordRot (.gate g next) =
            1 + next.maxCountIn nonCliffordRot := by
          simp [AdaptiveCircuit.maxCountIn, hg]
        rw [hcnt]
        have h_ar : g.gate.arity = 1 := congrArg Gate.arity (Classical.choose_spec hg).2
        let q : Fin n := g.wires ⟨0, by omega⟩
        have hrot_bound : ∀ (j : Fin (2 ^ b)),
            (r8_compileGridRot n b a_P P (r8_depth b j) j f bank (r8_dataWire q)
              (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')).maxCountIn {tGate} ≤
              4 * (1 + next.maxCountIn nonCliffordRot + f + r8_emptyCount bank) := by
          intro j
          have hrot := r8_compileGridRot_maxCountIn n b a_P hb P hP_budget
            (r8_depth b j) j rfl f bank (r8_dataWire q)
            (4 * (next.maxCountIn nonCliffordRot + 1)) 0 (by omega)
            (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
            (fun f' b' _ => by
              have hih := ih f' b'
              omega)
          omega
        exact max_le (hrot_bound _) (hrot_bound _)
      · rw [dif_neg hg]
        have hcnt : AdaptiveCircuit.maxCountIn nonCliffordRot (.gate g next) =
            next.maxCountIn nonCliffordRot := by
          simp [AdaptiveCircuit.maxCountIn, hg]
        rw [hcnt]
        by_cases hts : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = sGate ∨
            g.gate = Gate.ofMatrix2 cnot
        · rw [dif_pos hts]
          dsimp only [AdaptiveCircuit.maxCountIn]
          have hne : g.gate ≠ tGate := by
            rcases hts with h1 | h2 | h3
            · rw [h1]; exact r8s2_hadamard_ne_tGate
            · rw [h2]; exact r8s2_sGate_ne_tGate
            · rw [h3]; exact r8s2_cnot_ne_tGate
          have hnmem : g.gate ∉ ({tGate} : Set Gate) := hne
          rw [if_neg hnmem, zero_add]
          exact ih f bank
        · rw [dif_neg hts, r8_applyS_maxCountIn_tGate]
          exact ih f bank
  | measure q next ih =>
      intro f bank
      dsimp only [r8_compileGridA, AdaptiveCircuit.maxCountIn]
      exact max_le
        (le_trans (ih false f bank) (Nat.mul_le_mul_left 4 (by omega)))
        (le_trans (ih true f bank) (Nat.mul_le_mul_left 4 (by omega)))

open Classical in
theorem r8_compileGridA_close {n : ℕ} (b a_P t_coin : ℕ) (hb : 2 ≤ b)
    (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    {C₆ : ℝ} (hC₆ : 0 ≤ C₆)
    (hclaim6 : ∀ D : ℕ, 1 ≤ D → ∀ j : ℤ, ∀ p : ℝ, 0 ≤ p → p < 1 →
      let h := 2 * Real.pi / (D : ℝ)
      DiamondClose (fun m ρ =>
        (((1 - p : ℝ) : ℂ) • (rotCircuit ((j : ℝ) * h)).channelRef m ρ) +
        ((p : ℂ) • (rotCircuit (((j : ℝ) + 1) * h)).channelRef m ρ))
        (rotCircuit (((j : ℝ) + p) * h)).channelRef (C₆ / (D : ℝ) ^ 2))
    (A : AdaptiveCircuit CliffordRot n) :
    ∀ (f m_ref : ℕ) (bank : Fin (2 ^ b) → Bool)
      (σ : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
        (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
      WildeQIT.IsDensityOperator σ →
      r8_HasAncStateLe n b a_P (b - 2) m_ref bank σ →
      WildeQIT.traceDist
        (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
          ((r8_compileGridA b a_P t_coin P A f bank).channelRef m_ref σ))
        (A.channelRef m_ref (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ)) ≤
        2 * r8_binomErr f (A.maxCountIn nonCliffordRot + f) +
          (A.maxCountIn nonCliffordRot : ℝ) *
            (C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 + 2 / (2 : ℝ) ^ t_coin) := by
  induction A with
  | done =>
      intro f m_ref bank σ _ _
      simp only [r8_compileGridA, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList,
        List.map_singleton, List.sum_singleton, Matrix.one_kronecker_one, one_mul,
        Matrix.conjTranspose_one, mul_one, r8s1_traceDist_self,
        AdaptiveCircuit.maxCountIn, zero_add, Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonneg (by norm_num) (r8_binomErr_nonneg f f)
  | gate g next ih =>
      intro f m_ref bank σ hσ hanc
      dsimp only [r8_compileGridA]
      let ρ := r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ
      have hρ : WildeQIT.IsDensityOperator ρ := r8s1_isDensityOperator_partialTraceAnc hσ
      by_cases hg : g.gate ∈ nonCliffordRot
      · rw [dif_pos hg]
        let θ : ℝ := Classical.choose hg
        have hEq : g.gate = Gate.ofMatrix1 (rot θ) := (Classical.choose_spec hg).2
        have h_ar : g.gate.arity = 1 := congrArg Gate.arity hEq
        let q : Fin n := g.wires ⟨0, by omega⟩
        let h : ℝ := 2 * Real.pi / ((2 ^ b : ℕ) : ℝ)
        let k_int : ℤ := Int.floor (θ / h)
        let p : ℝ := θ / h - (k_int : ℝ)
        let N_num : ℕ := Nat.floor (p * (2 : ℝ) ^ t_coin)
        let j_lo : Fin (2 ^ b) :=
          ⟨(k_int % (2 ^ b : ℤ)).toNat, by
            have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
            have h0 := Int.emod_nonneg k_int h2pos.ne'
            have hlt := Int.emod_lt_of_pos k_int h2pos
            rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
            exact_mod_cast hlt⟩
        let j_hi : Fin (2 ^ b) :=
          ⟨((k_int + 1) % (2 ^ b : ℤ)).toNat, by
            have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
            have h0 := Int.emod_nonneg (k_int + 1) h2pos.ne'
            have hlt := Int.emod_lt_of_pos (k_int + 1) h2pos
            rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
            exact_mod_cast hlt⟩
        let B_lo := r8_compileGridRot n b a_P P (r8_depth b j_lo) j_lo f bank
          (r8_dataWire q) (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
        let B_hi := r8_compileGridRot n b a_P P (r8_depth b j_hi) j_hi f bank
          (r8_dataWire q) (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
        have hh_pos : 0 < h := by
          dsimp only [h]
          exact div_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)
        have hp0 : 0 ≤ p := sub_nonneg.mpr (Int.floor_le (θ / h))
        have hp1 : p < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (θ / h))
        have hN_le : N_num ≤ 2 ^ t_coin := by
          have hmul_lt : p * (2 : ℝ) ^ t_coin < ((2 ^ t_coin : ℕ) : ℝ) := by
            push_cast
            calc p * (2 : ℝ) ^ t_coin < 1 * (2 : ℝ) ^ t_coin :=
                  mul_lt_mul_of_pos_right hp1 (by positivity)
              _ = (2 : ℝ) ^ t_coin := one_mul _
          have hfloor_lt : (N_num : ℝ) < ((2 ^ t_coin : ℕ) : ℝ) :=
            lt_of_le_of_lt (Nat.floor_le (mul_nonneg hp0 (by positivity))) hmul_lt
          exact Nat.le_of_lt ((Nat.cast_lt (α := ℝ)).mp hfloor_lt)
        let q_coin : ℝ := (N_num : ℝ) / (2 : ℝ) ^ t_coin
        have hq0 : 0 ≤ q_coin := div_nonneg (Nat.cast_nonneg _) (by positivity)
        have hq1 : q_coin ≤ 1 := by
          dsimp only [q_coin]
          rw [div_le_one (by positivity)]
          exact_mod_cast hN_le
        have hq_le_p : q_coin ≤ p := by
          dsimp only [q_coin]
          rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (mul_nonneg hp0 (by positivity))
        have hp_sub_q : p - q_coin ≤ 1 / (2 : ℝ) ^ t_coin := by
          have hlt : p * (2 : ℝ) ^ t_coin < (N_num : ℝ) + 1 := Nat.lt_floor_add_one _
          dsimp only [q_coin]
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
          linarith
        have hcoin := r8_coinFlipCirc_channelRef (r8_coinWire n b a_P) t_coin N_num hN_le
          B_lo B_hi σ hanc.2.2.2
        have hpt_coin :
            r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_coinFlipCirc (r8_coinWire n b a_P) t_coin N_num B_lo B_hi).channelRef m_ref σ) =
            ((1 - q_coin : ℝ) : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              (B_lo.channelRef m_ref σ) +
            (q_coin : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              (B_hi.channelRef m_ref σ) := by
          rw [hcoin, r8s1_partialTraceAnc_add, r8s1_partialTraceAnc_smul, r8s1_partialTraceAnc_smul]
        let R := next.maxCountIn nonCliffordRot
        let ε_step : ℝ := C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 + 2 / (2 : ℝ) ^ t_coin
        have hε_nonneg : 0 ≤ ε_step :=
          add_nonneg (div_nonneg hC₆ (by positivity)) (div_nonneg (by norm_num) (by positivity))
        let rot_lo := r8_unitConj (r8_rotOnWire (r8_θgrid b j_lo) q) ρ
        let rot_hi := r8_unitConj (r8_rotOnWire (r8_θgrid b j_hi) q) ρ
        have hrot_lo_dens : WildeQIT.IsDensityOperator rot_lo :=
          r8s2_unitConj_isDensityOperator
            (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _) hρ
        have hrot_hi_dens : WildeQIT.IsDensityOperator rot_hi :=
          r8s2_unitConj_isDensityOperator
            (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _) hρ
        have hclo_lo := r8_compileGridRot_close n b a_P hb P hP_budget hP_eq
          (r8_depth b j_lo) j_lo rfl f bank q
          (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
          m_ref R (R * ε_step) (mul_nonneg (Nat.cast_nonneg _) hε_nonneg)
          (next.channelRef m_ref)
          (fun _ hτ => r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary next hτ)
          (fun f' b' τ hτ hτ_anc => ih f' m_ref b' τ hτ hτ_anc) σ hσ hanc
        have hclo_hi := r8_compileGridRot_close n b a_P hb P hP_budget hP_eq
          (r8_depth b j_hi) j_hi rfl f bank q
          (fun f' bank' => r8_compileGridA b a_P t_coin P next f' bank')
          m_ref R (R * ε_step) (mul_nonneg (Nat.cast_nonneg _) hε_nonneg)
          (next.channelRef m_ref)
          (fun _ hτ => r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary next hτ)
          (fun f' b' τ hτ hτ_anc => ih f' m_ref b' τ hτ hτ_anc) σ hσ hanc
        let M_mid1 := ((1 - q_coin : ℝ) : ℂ) • next.channelRef m_ref rot_lo +
          (q_coin : ℂ) • next.channelRef m_ref rot_hi
        have hdist1 : WildeQIT.traceDist
            (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_coinFlipCirc (r8_coinWire n b a_P) t_coin N_num B_lo B_hi).channelRef m_ref σ))
            M_mid1 ≤
            2 * r8_binomErr f ((R + 1) + f) + (R : ℝ) * ε_step := by
          rw [hpt_coin]
          unfold WildeQIT.traceDist
          have hsub1 :
              (((1 - q_coin : ℝ) : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                  (B_lo.channelRef m_ref σ) +
                (q_coin : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                  (B_hi.channelRef m_ref σ)) - M_mid1 =
              ((1 - q_coin : ℝ) : ℂ) • (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                  (B_lo.channelRef m_ref σ) - next.channelRef m_ref rot_lo) +
                (q_coin : ℂ) • (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
                  (B_hi.channelRef m_ref σ) - next.channelRef m_ref rot_hi) := by
            dsimp only [M_mid1]; rw [smul_sub, smul_sub]; abel
          rw [hsub1]
          have hherm_lo : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              (B_lo.channelRef m_ref σ) - next.channelRef m_ref rot_lo).IsHermitian :=
            (r8s1_isDensityOperator_partialTraceAnc
              (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _ hσ)).1.isHermitian.sub
              (r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary next hrot_lo_dens).1.isHermitian
          have hherm_hi : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              (B_hi.channelRef m_ref σ) - next.channelRef m_ref rot_hi).IsHermitian :=
            (r8s1_isDensityOperator_partialTraceAnc
              (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _ hσ)).1.isHermitian.sub
              (r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary next hrot_hi_dens).1.isHermitian
          calc WildeQIT.traceNorm _
              ≤ WildeQIT.traceNorm (((1 - q_coin : ℝ) : ℂ) • _) +
                  WildeQIT.traceNorm ((q_coin : ℂ) • _) :=
                r8s1_traceNorm_add_le (r8s1_isHermitian_real_smul _ hherm_lo)
                  (r8s1_isHermitian_real_smul _ hherm_hi)
            _ = (1 - q_coin) * WildeQIT.traceNorm _ + q_coin * WildeQIT.traceNorm _ := by
                rw [r8s1_traceNorm_smul_of_nonneg (sub_nonneg.mpr hq1) hherm_lo,
                  r8s1_traceNorm_smul_of_nonneg hq0 hherm_hi]
            _ ≤ (1 - q_coin) * (2 * r8_binomErr f ((R + 1) + f) + (R : ℝ) * ε_step) +
                  q_coin * (2 * r8_binomErr f ((R + 1) + f) + (R : ℝ) * ε_step) :=
                add_le_add (mul_le_mul_of_nonneg_left hclo_lo (sub_nonneg.mpr hq1))
                  (mul_le_mul_of_nonneg_left hclo_hi hq0)
            _ = 2 * r8_binomErr f ((R + 1) + f) + (R : ℝ) * ε_step := by ring
        have hrot_lo_eq : rot_lo = r8_unitConj (r8_rotOnWire ((k_int : ℝ) * h) q) ρ := by
          have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
          have h2b_ne : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
          have hangle : (k_int : ℝ) * h = r8_θgrid b j_lo +
              2 * Real.pi * ((k_int / (2 ^ b : ℤ) : ℤ) : ℝ) := by
            have hdivZ : ((2 ^ b : ℕ) : ℤ) * (k_int / (2 ^ b : ℤ)) +
                ((j_lo.1 : ℕ) : ℤ) = k_int := by
              dsimp only [j_lo]
              rw [Int.toNat_of_nonneg (Int.emod_nonneg k_int h2pos.ne')]
              push_cast
              exact Int.mul_ediv_add_emod k_int (2 ^ b : ℤ)
            have hdivR : ((2 ^ b : ℕ) : ℝ) * ((k_int / (2 ^ b : ℤ) : ℤ) : ℝ) +
                ((j_lo.1 : ℕ) : ℝ) = (k_int : ℝ) := by
              exact_mod_cast hdivZ
            dsimp only [r8_θgrid, h]
            rw [← hdivR]
            field_simp [h2b_ne]
            ring
          exact congrArg (fun M => r8_unitConj M ρ)
            (r8s2_rotOnWire_eq_of_sub_two_pi_int (k_int / (2 ^ b : ℤ)) q hangle).symm
        have hrot_hi_eq : rot_hi = r8_unitConj (r8_rotOnWire (((k_int : ℝ) + 1) * h) q) ρ := by
          have h2pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
          have h2b_ne : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
          have hangle : ((k_int : ℝ) + 1) * h = r8_θgrid b j_hi +
              2 * Real.pi * (((k_int + 1) / (2 ^ b : ℤ) : ℤ) : ℝ) := by
            have hdivZ : ((2 ^ b : ℕ) : ℤ) * ((k_int + 1) / (2 ^ b : ℤ)) +
                ((j_hi.1 : ℕ) : ℤ) = k_int + 1 := by
              dsimp only [j_hi]
              rw [Int.toNat_of_nonneg (Int.emod_nonneg (k_int + 1) h2pos.ne')]
              push_cast
              exact Int.mul_ediv_add_emod (k_int + 1) (2 ^ b : ℤ)
            have hdivR : ((2 ^ b : ℕ) : ℝ) * (((k_int + 1) / (2 ^ b : ℤ) : ℤ) : ℝ) +
                ((j_hi.1 : ℕ) : ℝ) = (k_int : ℝ) + 1 := by
              exact_mod_cast hdivZ
            dsimp only [r8_θgrid, h]
            rw [← hdivR]
            field_simp [h2b_ne]
            ring
          exact congrArg (fun M => r8_unitConj M ρ)
            (r8s2_rotOnWire_eq_of_sub_two_pi_int ((k_int + 1) / (2 ^ b : ℤ)) q hangle).symm
        let M_mid2 := next.channelRef m_ref
          (((1 - p : ℝ) : ℂ) • rot_lo + (p : ℂ) • rot_hi)
        have hM1_eq : M_mid1 = next.channelRef m_ref
            (((1 - q_coin : ℝ) : ℂ) • rot_lo + (q_coin : ℂ) • rot_hi) := by
          dsimp only [M_mid1]
          rw [r8s1_channelRef_add, r8s2_channelRef_smul, r8s2_channelRef_smul]
        have hdist2 : WildeQIT.traceDist M_mid1 M_mid2 ≤ 2 / (2 : ℝ) ^ t_coin := by
          rw [hM1_eq]
          unfold WildeQIT.traceDist
          rw [r8s1_channelRef_sub]
          have hherm_in : ((((1 - q_coin : ℝ) : ℂ) • rot_lo + (q_coin : ℂ) • rot_hi) -
              (((1 - p : ℝ) : ℂ) • rot_lo + (p : ℂ) • rot_hi)).IsHermitian :=
            ((r8s1_isHermitian_real_smul _ hrot_lo_dens.1.isHermitian).add
              (r8s1_isHermitian_real_smul _ hrot_hi_dens.1.isHermitian)).sub
              ((r8s1_isHermitian_real_smul _ hrot_lo_dens.1.isHermitian).add
                (r8s1_isHermitian_real_smul _ hrot_hi_dens.1.isHermitian))
          refine le_trans (r8s1_channelRef_cptp_traceNorm_le r8s1_cliffordRot_isUnitary next m_ref hherm_in) ?_
          have hsub_in :
              (((1 - q_coin : ℝ) : ℂ) • rot_lo + (q_coin : ℂ) • rot_hi) -
                (((1 - p : ℝ) : ℂ) • rot_lo + (p : ℂ) • rot_hi) =
              ((p - q_coin : ℝ) : ℂ) • (rot_lo - rot_hi) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one, one_smul, smul_sub, sub_smul]
            abel
          rw [hsub_in, r8s1_traceNorm_smul_of_nonneg (sub_nonneg.mpr hq_le_p)
            (hrot_lo_dens.1.isHermitian.sub hrot_hi_dens.1.isHermitian)]
          calc (p - q_coin) * WildeQIT.traceNorm (rot_lo - rot_hi)
              ≤ (p - q_coin) * 2 := mul_le_mul_of_nonneg_left
                  (r8s1_traceDist_density_le_two hrot_lo_dens hrot_hi_dens) (sub_nonneg.mpr hq_le_p)
            _ ≤ (1 / (2 : ℝ) ^ t_coin) * 2 := mul_le_mul_of_nonneg_right hp_sub_q (by norm_num)
            _ = 2 / (2 : ℝ) ^ t_coin := by ring
        have hangle_θ : ((k_int : ℝ) + p) * h = θ := by
          dsimp only [p]
          have hh_ne : h ≠ 0 := hh_pos.ne'
          field_simp [hh_ne]
          ring
        have hgate_rhs : (AdaptiveCircuit.gate g next).channelRef m_ref ρ =
            next.channelRef m_ref (r8_unitConj (r8_rotOnWire θ q) ρ) := by
          rw [r8s2_channelRef_gate]
          congr 2
          exact r8_embedOp_gate_eq_rotOnWire g.wires hEq (by omega)
        have hdist3 : WildeQIT.traceDist M_mid2 ((AdaptiveCircuit.gate g next).channelRef m_ref ρ) ≤
            C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 := by
          rw [hgate_rhs]
          dsimp only [M_mid2]
          unfold WildeQIT.traceDist
          rw [r8s1_channelRef_sub]
          have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
          have hl6 := r8_lifted_claim_6 hclaim6 q (2 ^ b) h2b_pos k_int p hp0 hp1 hρ
          dsimp only at hl6
          rw [← hrot_lo_eq, ← hrot_hi_eq, show (2 * Real.pi / ((2 ^ b : ℕ) : ℝ)) = h from rfl,
            hangle_θ] at hl6
          have hherm_c6 : ((((1 - p : ℝ) : ℂ) • rot_lo + (p : ℂ) • rot_hi) -
              r8_unitConj (r8_rotOnWire θ q) ρ).IsHermitian :=
            ((r8s1_isHermitian_real_smul _ hrot_lo_dens.1.isHermitian).add
              (r8s1_isHermitian_real_smul _ hrot_hi_dens.1.isHermitian)).sub
              (r8s2_unitConj_isDensityOperator
                (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary θ)) _) hρ).1.isHermitian
          exact (r8s1_channelRef_cptp_traceNorm_le r8s1_cliffordRot_isUnitary next m_ref hherm_c6).trans hl6
        have hcnt_gate : (AdaptiveCircuit.gate g next).maxCountIn nonCliffordRot = R + 1 := by
          simp [AdaptiveCircuit.maxCountIn, hg, R]; omega
        rw [hcnt_gate]
        have hherm_L : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
            ((r8_coinFlipCirc (r8_coinWire n b a_P) t_coin N_num B_lo B_hi).channelRef m_ref σ)).IsHermitian :=
          (r8s1_isDensityOperator_partialTraceAnc
            (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _ hσ)).1.isHermitian
        have hherm_M1 : M_mid1.IsHermitian :=
          (r8s1_isHermitian_real_smul _
            (r8s1_channelRef_isHermitian _ hrot_lo_dens.1.isHermitian)).add
            (r8s1_isHermitian_real_smul _
              (r8s1_channelRef_isHermitian _ hrot_hi_dens.1.isHermitian))
        have hherm_M2 : M_mid2.IsHermitian :=
          r8s1_channelRef_isHermitian _
            ((r8s1_isHermitian_real_smul _ hrot_lo_dens.1.isHermitian).add
              (r8s1_isHermitian_real_smul _ hrot_hi_dens.1.isHermitian))
        have hherm_R : ((AdaptiveCircuit.gate g next).channelRef m_ref ρ).IsHermitian :=
          r8s1_channelRef_isHermitian _ hρ.1.isHermitian
        have htri := (r8s1_traceDist_triangle hherm_L hherm_M1 hherm_R).trans
          (add_le_add hdist1 ((r8s1_traceDist_triangle hherm_M1 hherm_M2 hherm_R).trans
            (add_le_add hdist2 hdist3)))
        refine htri.trans ?_
        dsimp only [ε_step]
        push_cast
        linarith
      · rw [dif_neg hg]
        have hcnt_gate : (AdaptiveCircuit.gate g next).maxCountIn nonCliffordRot =
            next.maxCountIn nonCliffordRot := by
          simp [AdaptiveCircuit.maxCountIn, hg]
        rw [hcnt_gate]
        by_cases hts : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = sGate ∨
            g.gate = Gate.ofMatrix2 cnot
        · rw [dif_pos hts]
          rw [r8s2_channelRef_gate, r8s2_channelRef_gate]
          let emb_cast : Fin n ↪ Fin (r8_N n b a_P) :=
            ⟨Fin.castAdd (r8_a b a_P), Fin.castAdd_injective n (r8_a b a_P)⟩
          let σ' := r8_unitConj (embedOp g.gate.mat (g.wires.trans emb_cast)) σ
          have hU : g.gate.IsUnitary := r8s1_cliffordRot_isUnitary g.gate g.mem
          have hσ' : WildeQIT.IsDensityOperator σ' :=
            r8s2_unitConj_isDensityOperator (r8s1_embedOp_isUnitary hU _) hσ
          have hanc' : r8_HasAncStateLe n b a_P (b - 2) m_ref bank σ' :=
            r8_hasAncStateLe_unitConj_of_valid g.gate.mat (g.wires.trans emb_cast)
              (fun i => r8_validTarget_dataWire n b a_P (b - 2) (g.wires i)) hanc
          have hih := ih f m_ref bank σ' hσ' hanc'
          have hpt : r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ' =
              r8_unitConj (embedOp g.gate.mat g.wires) ρ :=
            r8_partialTraceAnc_unitConj_castAdd g.gate.mat g.wires σ
          simpa [σ', ρ, hpt] using hih
        · rw [dif_neg hts]
          let hrot : ∃ k : ℤ, g.gate = Gate.ofMatrix1 (rot ((k : ℝ) * (Real.pi / 2))) := by
            rcases r8_cliffordRot_cases g.mem hg with h1 | h2 | h3 | hk
            · exact False.elim (hts (Or.inl h1))
            · exact False.elim (hts (Or.inr (Or.inl h2)))
            · exact False.elim (hts (Or.inr (Or.inr h3)))
            · exact hk
          let k_int : ℤ := Classical.choose hrot
          have hEq : g.gate = Gate.ofMatrix1 (rot ((k_int : ℝ) * (Real.pi / 2))) :=
            Classical.choose_spec hrot
          have h_ar : g.gate.arity = 1 := congrArg Gate.arity hEq
          let q : Fin n := g.wires ⟨0, by omega⟩
          have hmod : ((k_int % 4).toNat : ℝ) * (Real.pi / 2) =
              (k_int : ℝ) * (Real.pi / 2) + 2 * Real.pi * ((-(k_int / 4) : ℤ) : ℝ) := by
            have hdiv : (4 : ℤ) * (k_int / 4) + k_int % 4 = k_int := by omega
            have htoNat : ((k_int % 4).toNat : ℤ) = k_int % 4 :=
              Int.toNat_of_nonneg (by omega)
            have hdivZ : (4 : ℤ) * (k_int / 4) + ((k_int % 4).toNat : ℤ) = k_int := by
              rw [htoNat]; exact hdiv
            have hdivR : (4 : ℝ) * ((k_int / 4 : ℤ) : ℝ) + ((k_int % 4).toNat : ℝ) =
                (k_int : ℝ) := by
              exact_mod_cast hdivZ
            rw [Int.cast_neg]
            calc ((k_int % 4).toNat : ℝ) * (Real.pi / 2)
                = ((k_int : ℝ) - 4 * ((k_int / 4 : ℤ) : ℝ)) * (Real.pi / 2) := by
                    rw [← hdivR]; ring
              _ = (k_int : ℝ) * (Real.pi / 2) + 2 * Real.pi * -((k_int / 4 : ℤ) : ℝ) := by ring
          have hrot_eq_data :
              r8_rotOnWire (((k_int % 4).toNat : ℝ) * (Real.pi / 2))
                (r8_dataWire (b := b) (a_P := a_P) q) =
              r8_rotOnWire ((k_int : ℝ) * (Real.pi / 2))
                (r8_dataWire (b := b) (a_P := a_P) q) :=
            r8s2_rotOnWire_eq_of_sub_two_pi_int (-(k_int / 4))
              (r8_dataWire (b := b) (a_P := a_P) q) hmod
          rw [r8_applyS_channelRef, hrot_eq_data, r8s2_channelRef_gate,
            r8_embedOp_gate_eq_rotOnWire g.wires hEq (by omega)]
          let σ' := r8_unitConj (r8_rotOnWire ((k_int : ℝ) * (Real.pi / 2)) (r8_dataWire q)) σ
          have hσ' : WildeQIT.IsDensityOperator σ' :=
            r8s2_unitConj_isDensityOperator
              (r8s1_embedOp_isUnitary (r8s1_ofMatrix1_isUnitary (r8s1_rot_mem_unitary _)) _) hσ
          have hanc' : r8_HasAncStateLe n b a_P (b - 2) m_ref bank σ' :=
            r8_hasAncStateLe_unitConj_of_valid _ _
              (fun _ => r8_validTarget_dataWire n b a_P (b - 2) q) hanc
          have hih := ih f m_ref bank σ' hσ' hanc'
          have hpt : r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ' =
              r8_unitConj (r8_rotOnWire ((k_int : ℝ) * (Real.pi / 2)) q) ρ :=
            r8_partialTraceAnc_unitConj_rotOnWire_data _ q σ
          simpa [σ', ρ, q, hpt] using hih
  | measure q next ih =>
      intro f m_ref bank σ hσ hanc
      dsimp only [r8_compileGridA]
      rw [r8s2_channelRef_measure, r8s2_channelRef_measure, r8s1_partialTraceAnc_add]
      rcases r8s1_proj_decomp_density (r8_dataWire (b := b) (a_P := a_P) q) hσ with
        ⟨pf, pt, σf, σt, hpf0, hpt0, hpft, hσf, hσt, hdecf, hdect⟩
      change r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) false) σ = (pf : ℂ) • σf at hdecf
      change r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) true) σ = (pt : ℂ) • σt at hdect
      let R_max := (AdaptiveCircuit.measure q next).maxCountIn nonCliffordRot
      let ε_step : ℝ := C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 + 2 / (2 : ℝ) ^ t_coin
      have hε_nonneg : 0 ≤ ε_step :=
        add_nonneg (div_nonneg hC₆ (by positivity)) (div_nonneg (by norm_num) (by positivity))
      have hbr : ∀ (b' : Bool) (p : ℝ)
          (σb : Matrix (Fin m_ref × Qubits (r8_N n b a_P))
            (Fin m_ref × Qubits (r8_N n b a_P)) ℂ),
          0 ≤ p → WildeQIT.IsDensityOperator σb →
          r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) b') σ = (p : ℂ) • σb →
          WildeQIT.traceNorm
            (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next b') f bank).channelRef m_ref ((p : ℂ) • σb)) -
              (next b').channelRef m_ref
                (r8_unitConj (AdaptiveCircuit.proj q b') (r8_partialTraceAnc σ))) ≤
            p * (2 * r8_binomErr f (R_max + f) + (R_max : ℝ) * ε_step) := by
        intro b' p σb hp0 hσb hdecb
        have hpt_proj : r8_unitConj (AdaptiveCircuit.proj q b')
            (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σ) =
            (p : ℂ) • r8_partialTraceAnc (n := n) (a := r8_a b a_P) σb := by
          rw [← r8_partialTraceAnc_unitConj_proj_data q b' σ, hdecb, r8s1_partialTraceAnc_smul]
        rw [hpt_proj, r8s2_channelRef_smul, r8s2_channelRef_smul, r8s1_partialTraceAnc_smul, ← smul_sub]
        by_cases hp_ne : p = 0
        · subst hp_ne; simp [WildeQIT.traceNorm]
        · have hanc_b : r8_HasAncStateLe n b a_P (b - 2) m_ref bank σb :=
            r8_hasAncStateLe_proj_of_valid (r8_validTarget_dataWire n b a_P (b - 2) q) b' p hp_ne
              hanc hdecb
          have hih := ih b' f m_ref bank σb hσb hanc_b
          have hherm_b : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next b') f bank).channelRef m_ref σb) -
              (next b').channelRef m_ref
                (r8_partialTraceAnc (n := n) (a := r8_a b a_P) σb)).IsHermitian :=
            (r8s1_isDensityOperator_partialTraceAnc
              (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary _ hσb)).1.isHermitian.sub
              (r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary (next b')
                (r8s1_isDensityOperator_partialTraceAnc hσb)).1.isHermitian
          rw [r8s1_traceNorm_smul_of_nonneg hp0 hherm_b]
          refine mul_le_mul_of_nonneg_left (hih.trans ?_) hp0
          have hle_max : (next b').maxCountIn nonCliffordRot ≤ R_max := by
            cases b'
            · exact le_max_left _ _
            · exact le_max_right _ _
          refine add_le_add
            (mul_le_mul_of_nonneg_left (r8_binomErr_le_add f _ _ (by omega)) (by norm_num))
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_max) hε_nonneg)
      have hbf := hbr false pf σf hpf0 hσf hdecf
      have hbt := hbr true pt σt hpt0 hσt hdect
      unfold WildeQIT.traceDist
      have hsub_m :
          (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next false) f bank).channelRef m_ref
                (r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) false) σ)) +
            r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next true) f bank).channelRef m_ref
                (r8_unitConj (AdaptiveCircuit.proj (r8_dataWire q) true) σ))) -
          ((next false).channelRef m_ref
              (r8_unitConj (AdaptiveCircuit.proj q false) (r8_partialTraceAnc σ)) +
            (next true).channelRef m_ref
              (r8_unitConj (AdaptiveCircuit.proj q true) (r8_partialTraceAnc σ))) =
          (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next false) f bank).channelRef m_ref ((pf : ℂ) • σf)) -
            (next false).channelRef m_ref
              (r8_unitConj (AdaptiveCircuit.proj q false) (r8_partialTraceAnc σ))) +
          (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
              ((r8_compileGridA b a_P t_coin P (next true) f bank).channelRef m_ref ((pt : ℂ) • σt)) -
            (next true).channelRef m_ref
              (r8_unitConj (AdaptiveCircuit.proj q true) (r8_partialTraceAnc σ))) := by
        rw [hdecf, hdect]; abel
      rw [hsub_m]
      have hherm_f : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
          ((r8_compileGridA b a_P t_coin P (next false) f bank).channelRef m_ref ((pf : ℂ) • σf)) -
          (next false).channelRef m_ref
            (r8_unitConj (AdaptiveCircuit.proj q false) (r8_partialTraceAnc σ))).IsHermitian := by
        rw [← hdecf]
        exact (r8s1_isHermitian_partialTraceAnc (n := n) (a := r8_a b a_P)
          (r8s1_channelRef_isHermitian _ (r8s1_isHermitian_conj hσ.1.isHermitian _))).sub
          (r8s1_channelRef_isHermitian (next false) (r8s1_isHermitian_conj
            (r8s1_isDensityOperator_partialTraceAnc hσ).1.isHermitian _))
      have hherm_t : (r8_partialTraceAnc (n := n) (a := r8_a b a_P)
          ((r8_compileGridA b a_P t_coin P (next true) f bank).channelRef m_ref ((pt : ℂ) • σt)) -
          (next true).channelRef m_ref
            (r8_unitConj (AdaptiveCircuit.proj q true) (r8_partialTraceAnc σ))).IsHermitian := by
        rw [← hdect]
        exact (r8s1_isHermitian_partialTraceAnc (n := n) (a := r8_a b a_P)
          (r8s1_channelRef_isHermitian _ (r8s1_isHermitian_conj hσ.1.isHermitian _))).sub
          (r8s1_channelRef_isHermitian (next true) (r8s1_isHermitian_conj
            (r8s1_isDensityOperator_partialTraceAnc hσ).1.isHermitian _))
      calc WildeQIT.traceNorm _
          ≤ WildeQIT.traceNorm _ + WildeQIT.traceNorm _ := r8s1_traceNorm_add_le hherm_f hherm_t
        _ ≤ pf * (2 * r8_binomErr f (R_max + f) + (R_max : ℝ) * ε_step) +
              pt * (2 * r8_binomErr f (R_max + f) + (R_max : ℝ) * ε_step) :=
            add_le_add hbf hbt
        _ = 2 * r8_binomErr f (R_max + f) + (R_max : ℝ) * ε_step := by
            rw [← add_mul, hpft, one_mul]

end Remark8Step5Compile

section Remark8Step6HoeffdingAndAsymp

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

theorem r8_cosh_le_exp_half_sq (t : ℝ) :
    Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    let g : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g (y * Real.sinh y) y := by
      intro y
      have h1 : HasDerivAt (fun z => z * Real.cosh z)
          (1 * Real.cosh y + y * Real.sinh y) y :=
        (hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)
      have h2 := h1.sub (Real.hasDerivAt_sinh y)
      have h3 : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
      rw [h3] at h2
      exact h2
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · exact fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hg_deriv y).deriv]
        exact mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
    have hsinh_le : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
      intro y hy
      have hg0 : g 0 ≤ g y := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
      have hg0_val : g 0 = 0 := by simp [g]
      rw [hg0_val] at hg0
      dsimp only [g] at hg0
      linarith
    let h : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * Real.cosh y
    have hh_deriv : ∀ y : ℝ,
        HasDerivAt h (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      intro y
      have hpow : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y := by
        have hsq : HasDerivAt (fun z : ℝ => z ^ 2) ((2 : ℝ) * y ^ (2 - 1)) y :=
          hasDerivAt_pow 2 y
        have hneg := (hsq.div_const 2).neg
        have h3 : -((2 : ℝ) * y ^ (2 - 1) / 2) = -y := by norm_num
        rw [h3] at hneg
        exact hneg
      have hm := hpow.exp.mul (Real.hasDerivAt_cosh y)
      have h3 : Real.exp (-(y ^ 2 / 2)) * (-y) * Real.cosh y +
          Real.exp (-(y ^ 2 / 2)) * Real.sinh y =
          Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y) := by ring
      rw [h3] at hm
      exact hm
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_exp.comp
          (((continuous_id.pow 2).div_const 2).neg)).mul Real.continuous_cosh).continuousOn
      · exact fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hh_deriv y).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hsinh_le y hy.le))
    have hh_le : h x ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    have hh0 : h 0 = 1 := by simp [h]
    rw [hh0] at hh_le
    dsimp only [h] at hh_le
    calc Real.cosh x
        = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (x ^ 2 / 2) * 1 :=
            mul_le_mul_of_nonneg_left hh_le (Real.exp_pos _).le
      _ = Real.exp (x ^ 2 / 2) := mul_one _
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (neg_nonneg.mpr ht)
    simpa [Real.cosh_neg, neg_sq] using h

theorem r8_hoeffding_binom_tail {m N : ℕ} (hN : 1 ≤ N) (hm : (N : ℝ) / 2 < (m : ℝ)) :
    r8_binomErr m N ≤ Real.exp (-2 * ((m : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ)) := by
  let δ : ℝ := (m : ℝ) - (N : ℝ) / 2
  have hδ : 0 < δ := sub_pos.mpr hm
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let t : ℝ := 4 * δ / (N : ℝ)
  have ht : 0 < t := div_pos (mul_pos (by norm_num) hδ) hNpos
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (if m ≤ k then (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N else 0) ≤
        Real.exp (-t * (m : ℝ)) *
          ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ))) := by
    intro k _
    by_cases hk : m ≤ k
    · rw [if_pos hk]
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 1 ≤ Real.exp (-t * (m : ℝ)) * Real.exp (t * (k : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N
          = ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ N) * 1 := (mul_one _).symm
        _ ≤ ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ N) *
              (Real.exp (-t * (m : ℝ)) * Real.exp (t * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (-t * (m : ℝ)) *
              ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ))) := by ring
    · rw [if_neg hk]
      positivity
  have hsum_le : r8_binomErr m N ≤
      Real.exp (-t * (m : ℝ)) *
        ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ)) := by
    calc r8_binomErr m N
        ≤ ∑ k ∈ Finset.range (N + 1),
            Real.exp (-t * (m : ℝ)) *
              ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-t * (m : ℝ)) *
            ∑ k ∈ Finset.range (N + 1),
              (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ)) := by
          rw [← Finset.mul_sum]
  have hmgf :
      (∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ))) =
        ((Real.exp t + 1) / 2) ^ N := by
    have hrewrite :
        (∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * (1 / 2 : ℝ) ^ N * Real.exp (t * (k : ℝ))) =
          (1 / 2 : ℝ) ^ N *
            ∑ k ∈ Finset.range (N + 1),
              (Real.exp t) ^ k * (1 : ℝ) ^ (N - k) * (N.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : Real.exp (t * (k : ℝ)) = (Real.exp t) ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp, one_pow, mul_one]
      ring
    rw [hrewrite, ← add_pow (Real.exp t) (1 : ℝ) N, ← mul_pow]
    congr 1
    ring
  have hcosh_step : (Real.exp t + 1) / 2 ≤ Real.exp (t / 2 + t ^ 2 / 8) := by
    have hdecomp : (Real.exp t + 1) / 2 = Real.exp (t / 2) * Real.cosh (t / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (Real.exp t + 1) / 2
          = (Real.exp (t / 2) * Real.exp (t / 2) +
              Real.exp (t / 2) * Real.exp (-(t / 2))) / 2 := by rw [h1, h2]
        _ = Real.exp (t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by ring
    rw [hdecomp]
    have hc : Real.cosh (t / 2) ≤ Real.exp (t ^ 2 / 8) := by
      have h := r8_cosh_le_exp_half_sq (t / 2)
      have hsq : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
      simpa [hsq] using h
    calc Real.exp (t / 2) * Real.cosh (t / 2)
        ≤ Real.exp (t / 2) * Real.exp (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = Real.exp (t / 2 + t ^ 2 / 8) := (Real.exp_add _ _).symm
  have hpow_le : ((Real.exp t + 1) / 2) ^ N ≤ Real.exp ((N : ℝ) * (t / 2 + t ^ 2 / 8)) := by
    calc ((Real.exp t + 1) / 2) ^ N
        ≤ (Real.exp (t / 2 + t ^ 2 / 8)) ^ N := by gcongr
      _ = Real.exp ((N : ℝ) * (t / 2 + t ^ 2 / 8)) := (Real.exp_nat_mul _ _).symm
  have hexp_eq : -t * (m : ℝ) + (N : ℝ) * (t / 2 + t ^ 2 / 8) = -2 * δ ^ 2 / (N : ℝ) := by
    have hm_eq : (m : ℝ) = (N : ℝ) / 2 + δ := by dsimp [δ]; ring
    dsimp [t]
    rw [hm_eq]
    have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hN_ne]
    ring
  calc r8_binomErr m N
      ≤ Real.exp (-t * (m : ℝ)) * ((Real.exp t + 1) / 2) ^ N := by rwa [hmgf] at hsum_le
    _ ≤ Real.exp (-t * (m : ℝ)) * Real.exp ((N : ℝ) * (t / 2 + t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = Real.exp (-t * (m : ℝ) + (N : ℝ) * (t / 2 + t ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ = Real.exp (-2 * δ ^ 2 / (N : ℝ)) := by rw [hexp_eq]

theorem r8_partialTraceAnc_tensorAncVec_of_norm {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_partialTraceAnc (r8_tensorAncVec χ ρ) = ρ := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [r8_partialTraceAnc, r8_tensorAncVec, Matrix.of_apply,
    Fin.append_left, Fin.append_right]
  have hsum : (∑ j : Qubits a, ρ (i₁, x₁) (i₂, x₂) * χ j * star (χ j)) =
      ρ (i₁, x₁) (i₂, x₂) * (∑ j : Qubits a, (‖χ j‖ ^ 2 : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hχC : (∑ j : Qubits a, (‖χ j‖ ^ 2 : ℂ)) = 1 := by
    exact_mod_cast hχ
  rw [hsum, hχC, mul_one]

noncomputable def r8_bankAngles (b : ℕ) : Fin (r8_L b) → ℝ :=
  Fin.addCases (r8_θgrid b) (r8_θgrid b)

theorem r8_hasAncStateLe_productAncVec (n b a_P r m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r8_HasAncStateLe n b a_P r m_ref (fun _ => true)
      (r8_tensorAncVec (r8_productAncVec (M := r8_M b a_P) (r8_bankAngles b)) ρ) := by
  dsimp only [r8_HasAncStateLe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _ _
    have h := r8s2_hasPureWire_productAncVec_left (n := n) (L := r8_L b) (M := r8_M b a_P)
      (r8_bankAngles b) ρ (Fin.castAdd (2 ^ b) v)
    have hang : r8_bankAngles b (Fin.castAdd (2 ^ b) v) = r8_θgrid b v :=
      Fin.addCases_left (m := 2 ^ b) (n := 2 ^ b) v
    rw [hang] at h
    exact h
  · intro v _ _
    have h := r8s2_hasPureWire_productAncVec_left (n := n) (L := r8_L b) (M := r8_M b a_P)
      (r8_bankAngles b) ρ (Fin.natAdd (2 ^ b) v)
    have hang : r8_bankAngles b (Fin.natAdd (2 ^ b) v) = r8_θgrid b v :=
      Fin.addCases_right (m := 2 ^ b) (n := 2 ^ b) v
    rw [hang] at h
    have hvec : r8_spareVec b (fun _ => true) v = resourceVec (r8_θgrid b v) := by
      simp [r8_spareVec]
    rw [hvec]
    exact h
  · intro v _ _ k
    let j_scr : Fin (r8_M b a_P) := ⟨v.1 * (1 + a_P) + k.1, by
      have hv : v.1 < 2 ^ b := v.2
      have hk : k.1 < 1 + a_P := k.2
      dsimp [r8_M]
      nlinarith⟩
    have h := r8s2_hasPureWire_productAncVec_right (n := n) (L := r8_L b) (M := r8_M b a_P)
      (r8_bankAngles b) ρ j_scr
    dsimp only [r8_N, r8_a]
    have hidx : Fin.natAdd n (Fin.natAdd (r8_L b) j_scr) = r8_scratchWire n b a_P v k :=
      Fin.ext (by simp [r8_scratchWire, r8_scratchAnc, j_scr, r8_L, Nat.add_assoc])
    rw [← hidx]
    exact h
  · let j_coin : Fin (r8_M b a_P) := ⟨2 ^ b * (1 + a_P), by dsimp [r8_M]; omega⟩
    have h := r8s2_hasPureWire_productAncVec_right (n := n) (L := r8_L b) (M := r8_M b a_P)
      (r8_bankAngles b) ρ j_coin
    dsimp only [r8_N, r8_a]
    have hidx : Fin.natAdd n (Fin.natAdd (r8_L b) j_coin) = r8_coinWire n b a_P :=
      Fin.ext (by simp [r8_coinWire, r8_coinAnc, j_coin, r8_L, Nat.add_assoc])
    rw [← hidx]
    exact h

private theorem r8_tail_exp_bound (g L_tail Δ_r : ℝ)
    (hgpos : 0 < g) (hL_ge1 : 1 ≤ L_tail)
    (hΔ_ge : 2 * Real.sqrt (g * L_tail) + 2 * L_tail ≤ Δ_r) :
    -2 * (Δ_r / 2) ^ 2 / (2 * g + Δ_r) ≤ -L_tail := by
  have hLpos : 0 < L_tail := by linarith
  have hΔpos : 0 < Δ_r := by
    have : 0 ≤ Real.sqrt (g * L_tail) := Real.sqrt_nonneg _
    linarith
  have hden : 0 < 2 * (2 * g + Δ_r) := by linarith
  have hnum_eq : -2 * (Δ_r / 2) ^ 2 / (2 * g + Δ_r) =
      -(Δ_r ^ 2) / (2 * (2 * g + Δ_r)) := by
    have hne : 2 * g + Δ_r ≠ 0 := by linarith
    field_simp [hne]
  rw [hnum_eq, div_le_iff₀ hden, neg_mul]
  have hsq_gL : (Real.sqrt (g * L_tail)) ^ 2 = g * L_tail :=
    Real.sq_sqrt (mul_nonneg hgpos.le hLpos.le)
  have hsub_ge : 2 * Real.sqrt (g * L_tail) + L_tail ≤ Δ_r - L_tail := by linarith
  have hsub_sq : (2 * Real.sqrt (g * L_tail) + L_tail) ^ 2 ≤ (Δ_r - L_tail) ^ 2 := by
    gcongr
  have hexpand : (2 * Real.sqrt (g * L_tail) + L_tail) ^ 2 =
      4 * (g * L_tail) + 4 * L_tail * Real.sqrt (g * L_tail) + L_tail ^ 2 := by
    calc (2 * Real.sqrt (g * L_tail) + L_tail) ^ 2
        = 4 * (Real.sqrt (g * L_tail)) ^ 2 +
            4 * L_tail * Real.sqrt (g * L_tail) + L_tail ^ 2 := by ring
      _ = 4 * (g * L_tail) + 4 * L_tail * Real.sqrt (g * L_tail) + L_tail ^ 2 := by
          rw [hsq_gL]
  have hcross : 0 ≤ 4 * L_tail * Real.sqrt (g * L_tail) :=
    mul_nonneg (mul_nonneg (by norm_num) hLpos.le) (Real.sqrt_nonneg _)
  nlinarith

private theorem r8_delta_le_bound (g L_tail Δ_r : ℝ)
    (hgpos : 0 < g) (hL_ge1 : 1 ≤ L_tail)
    (hL_le_4log : L_tail ≤ 4 * Real.log (2 * g))
    (h1_le_2log : 1 ≤ 2 * Real.log (2 * g))
    (hg12_le_g34 : g ^ (1 / 2 : ℝ) ≤ g ^ (3 / 4 : ℝ))
    (hg34_ge1 : 1 ≤ g ^ (3 / 4 : ℝ))
    (hΔ_lt : Δ_r < 2 * Real.sqrt (g * L_tail) + 2 * L_tail + 2) :
    Δ_r ≤ 20 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
  have hsqrt_L : Real.sqrt L_tail ≤ L_tail :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsqrt_gL : Real.sqrt (g * L_tail) ≤ g ^ (3 / 4 : ℝ) * (4 * Real.log (2 * g)) := by
    rw [Real.sqrt_mul hgpos.le, Real.sqrt_eq_rpow]
    exact mul_le_mul hg12_le_g34 (le_trans hsqrt_L hL_le_4log)
      (Real.sqrt_nonneg _) (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (2 * g) := by linarith
  have h2L : 2 * L_tail ≤ 8 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
    have h1 : 2 * L_tail ≤ 8 * Real.log (2 * g) := by linarith
    have h2 : 8 * Real.log (2 * g) ≤ 8 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
      have : 8 * Real.log (2 * g) * 1 ≤ 8 * Real.log (2 * g) * g ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hg34_ge1 (by linarith)
      linarith
    exact h1.trans h2
  have hconst2 : (2 : ℝ) ≤ 4 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
    have h1 : (2 : ℝ) ≤ 4 * Real.log (2 * g) := by linarith
    have h2 : 4 * Real.log (2 * g) ≤ 4 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
      have : 4 * Real.log (2 * g) * 1 ≤ 4 * Real.log (2 * g) * g ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hg34_ge1 (by linarith)
      linarith
    exact h1.trans h2
  linarith

private theorem r8_prep_size_bound (M_L C_RS K_log K_log2 g L_b δ_tot sizeR : ℝ)
    (hM_L_ge1 : 1 ≤ M_L) (hC_RS_nonneg : 0 ≤ C_RS)
    (hg1 : 1 ≤ g) (hg34_ge1 : 1 ≤ g ^ (3 / 4 : ℝ))
    (h1_le_2log : 1 ≤ 2 * Real.log (2 * g))
    (_hL_b_nonneg : 0 ≤ L_b) (hL_b_bound : L_b ≤ M_L * g ^ (3 / 4 : ℝ))
    (hδ_eq : δ_tot = 1 / (8 * Real.sqrt g))
    (hK_log_eq : K_log = max 4 (16 * M_L))
    (hK_log2_eq : K_log2 = 2 * max (Real.log K_log) 0 + 2)
    (hsize : sizeR ≤ L_b * (C_RS * Real.log (max 4 (2 * L_b / δ_tot)))) :
    sizeR ≤ (M_L * C_RS * K_log2) * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
  have hgpos : 0 < g := by linarith
  have harg_bound : max 4 (2 * L_b / δ_tot) ≤ K_log * (2 * g) ^ 2 := by
    have hK_ge4 : 4 ≤ K_log := by rw [hK_log_eq]; exact le_max_left _ _
    have hK_ge16 : 16 * M_L ≤ K_log := by rw [hK_log_eq]; exact le_max_right _ _
    have h4_le : (4 : ℝ) ≤ K_log * (2 * g) ^ 2 := by
      have h2g_sq : 4 ≤ (2 * g) ^ 2 := by nlinarith
      nlinarith
    have hsec_le : 2 * L_b / δ_tot ≤ K_log * (2 * g) ^ 2 := by
      have hr_mul : 2 * L_b / δ_tot = 16 * L_b * Real.sqrt g := by rw [hδ_eq]; field_simp; ring
      rw [hr_mul]
      have hg_mul : g ^ (3 / 4 : ℝ) * Real.sqrt g ≤ (2 * g) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hgpos]
        have hrpow : g ^ ((3 / 4 : ℝ) + 1 / 2) ≤ g ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num)
        have h2g : g ^ (2 : ℝ) ≤ (2 * g) ^ 2 := by
          rw [Real.rpow_two]; nlinarith
        exact hrpow.trans h2g
      calc 16 * L_b * Real.sqrt g
          ≤ 16 * (M_L * g ^ (3 / 4 : ℝ)) * Real.sqrt g := by
            gcongr
        _ = (16 * M_L) * (g ^ (3 / 4 : ℝ) * Real.sqrt g) := by ring
        _ ≤ K_log * (2 * g) ^ 2 :=
            mul_le_mul hK_ge16 hg_mul (by positivity) (by linarith)
    exact max_le h4_le hsec_le
  have hlog_bound : Real.log (max 4 (2 * L_b / δ_tot)) ≤ K_log2 * Real.log (2 * g) := by
    have hmax_pos : 0 < max (4 : ℝ) (2 * L_b / δ_tot) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hK_pos : 0 < K_log := by rw [hK_log_eq]; positivity
    calc Real.log (max 4 (2 * L_b / δ_tot))
        ≤ Real.log (K_log * (2 * g) ^ 2) := Real.log_le_log hmax_pos harg_bound
      _ = Real.log K_log + Real.log ((2 * g) ^ 2) :=
          Real.log_mul hK_pos.ne' (by positivity)
      _ = Real.log K_log + 2 * Real.log (2 * g) := by
          rw [Real.log_pow]; norm_num
      _ ≤ max (Real.log K_log) 0 * 1 + 2 * Real.log (2 * g) := by
          linarith [le_max_left (Real.log K_log) 0]
      _ ≤ max (Real.log K_log) 0 * (2 * Real.log (2 * g)) + 2 * Real.log (2 * g) := by
          gcongr
      _ = K_log2 * Real.log (2 * g) := by rw [hK_log2_eq]; ring
  have hK_log2_nonneg : 0 ≤ K_log2 := by
    rw [hK_log2_eq]
    have : 0 ≤ max (Real.log K_log) 0 := le_max_right _ _
    linarith
  have hlog2g_nonneg : 0 ≤ Real.log (2 * g) := by linarith
  calc sizeR
      ≤ L_b * (C_RS * Real.log (max 4 (2 * L_b / δ_tot))) := hsize
    _ ≤ (M_L * g ^ (3 / 4 : ℝ)) * (C_RS * (K_log2 * Real.log (2 * g))) := by
        refine mul_le_mul hL_b_bound (mul_le_mul_of_nonneg_left hlog_bound hC_RS_nonneg)
          (mul_nonneg hC_RS_nonneg (Real.log_nonneg (le_trans (by norm_num) (le_max_left (4 : ℝ) _))))
          (mul_nonneg (by linarith) (by linarith))
    _ = (M_L * C_RS * K_log2) * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by ring

end Remark8Step6HoeffdingAndAsymp

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n G : ℕ), 1 ≤ G →
      ∀ A : AdaptiveCircuit CliffordRot n, A.maxCountIn nonCliffordRot ≤ G →
        ∃ (a : ℕ) (A' : AdaptiveCircuit CliffordTS (n + a)),
          (A'.maxCountIn {tGate} : ℝ) ≤ 8 * (G : ℝ) +
            C * (G : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (G : ℝ)) ∧
          DiamondClose A'.dataChannelRef A.channelRef (1 / Real.sqrt G) := by
  obtain ⟨C₆, hC₆_pos, hclaim6⟩ := ConstOverheadCompile.Main.Supplement.claim_6
  obtain ⟨A_kmm, hA_pos, hKMM⟩ := CliffordTApprox.Ancilla.main_result
  obtain ⟨a_P, P, hP_budget, hP_eq⟩ := ConstOverheadCompile.Main.Supplement.phase_halving_four_T
  let C_RS : ℝ := A_kmm * (1 / Real.log 2 + 1)
  have hC_RS_nonneg : 0 ≤ C_RS := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_nonneg hA_pos.le (add_nonneg (div_nonneg zero_le_one hlog2.le) zero_le_one)
  let K_grid : ℝ := Real.sqrt (4 * C₆)
  have hK_grid_nonneg : 0 ≤ K_grid := Real.sqrt_nonneg _
  let M_L : ℝ := 4 * (K_grid + 5)
  have hM_L_ge1 : 1 ≤ M_L := by dsimp [M_L]; linarith
  let K_log : ℝ := max 4 (16 * M_L)
  let K_log2 : ℝ := 2 * max (Real.log K_log) 0 + 2
  have hK_log2_pos : 0 < K_log2 := by
    have h0 : 0 ≤ max (Real.log K_log) 0 := le_max_right _ _
    dsimp [K_log2]
    linarith
  let C_prep : ℝ := M_L * C_RS * K_log2
  let C : ℝ := C_prep + 80
  have hC_pos : 0 < C := by
    have hCp : 0 ≤ C_prep :=
      mul_nonneg (mul_nonneg (by linarith) hC_RS_nonneg) hK_log2_pos.le
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, fun n G hG A hA => ?_⟩
  let g : ℝ := (G : ℝ)
  have hg1 : 1 ≤ g := by dsimp [g]; exact_mod_cast hG
  have hgpos : 0 < g := lt_of_lt_of_le zero_lt_one hg1
  have hlog2g_gt_half : (1 / 2 : ℝ) < Real.log (2 * g) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log (2 * g) := Real.log_le_log (by norm_num) (by linarith)
    exact lt_of_lt_of_le h1 h2
  have h1_le_2log : 1 ≤ 2 * Real.log (2 * g) := by linarith
  have hg12_le_g34 : g ^ (1 / 2 : ℝ) ≤ g ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num)
  have hg34_ge1 : 1 ≤ g ^ (3 / 4 : ℝ) := Real.one_le_rpow hg1 (by norm_num)
  have hsqrt_eq : Real.sqrt g = g ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow g
  have hg34_sq : g ^ (3 / 4 : ℝ) * g ^ (3 / 4 : ℝ) = g * g ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hgpos, ← Real.rpow_one_add' hgpos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  -- Grid size choice
  let B₀ : ℕ := max 4 (Nat.ceil (K_grid * g ^ (3 / 4 : ℝ)))
  let b : ℕ := Nat.clog 2 B₀
  have hB0_ge4 : 4 ≤ B₀ := le_max_left _ _
  have hB0_le_2b : B₀ ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) B₀
  have h2b_ge4 : 4 ≤ 2 ^ b := le_trans hB0_ge4 hB0_le_2b
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    have hb_le1 : b ≤ 1 := by omega
    have h2b_le2 : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hb_le1
    omega
  have h2b_pred_lt : 2 ^ (b - 1) < B₀ :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
  have h2b_lt_2B0 : 2 ^ b < 2 * B₀ := by
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have hB0_bound : (B₀ : ℝ) ≤ (K_grid + 5) * g ^ (3 / 4 : ℝ) := by
    have hceil_lt : (Nat.ceil (K_grid * g ^ (3 / 4 : ℝ)) : ℝ) < K_grid * g ^ (3 / 4 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hK_grid_nonneg (by linarith))
    have hmax : (B₀ : ℝ) = max (4 : ℝ) (Nat.ceil (K_grid * g ^ (3 / 4 : ℝ)) : ℝ) := by
      push_cast [B₀]; rfl
    rw [hmax]
    exact max_le (by nlinarith) (by nlinarith)
  have hr8L_bound : (r8_L b : ℝ) ≤ M_L * g ^ (3 / 4 : ℝ) := by
    have h2bR : ((2 ^ b : ℕ) : ℝ) < 2 * (B₀ : ℝ) := by exact_mod_cast h2b_lt_2B0
    have hL_eq : (r8_L b : ℝ) = 2 * ((2 ^ b : ℕ) : ℝ) := by
      dsimp [r8_L]; push_cast; ring
    rw [hL_eq]
    dsimp [M_L]
    nlinarith
  have h2b_sq_ge : 4 * C₆ * (g * Real.sqrt g) ≤ ((2 ^ b : ℕ) : ℝ) ^ 2 := by
    have h1 : K_grid * g ^ (3 / 4 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      have hceil : Nat.ceil (K_grid * g ^ (3 / 4 : ℝ)) ≤ B₀ := le_max_right _ _
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hceil hB0_le_2b)
    have hsq : (K_grid * g ^ (3 / 4 : ℝ)) ^ 2 ≤ ((2 ^ b : ℕ) : ℝ) ^ 2 := by
      gcongr
    have hK_sq : K_grid ^ 2 = 4 * C₆ := Real.sq_sqrt (by linarith)
    have hlhs : (K_grid * g ^ (3 / 4 : ℝ)) ^ 2 = 4 * C₆ * (g * Real.sqrt g) := by
      rw [mul_pow, hK_sq, sq, hg34_sq, hsqrt_eq]
    rwa [hlhs] at hsq
  have hclaim6_err : (A.maxCountIn nonCliffordRot : ℝ) * (C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2) ≤
      1 / (4 * Real.sqrt g) := by
    have hA_R : (A.maxCountIn nonCliffordRot : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hA
    have hdiv_le : C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 ≤ C₆ / (4 * C₆ * (g * Real.sqrt g)) :=
      div_le_div_of_nonneg_left hC₆_pos.le (by positivity) h2b_sq_ge
    calc (A.maxCountIn nonCliffordRot : ℝ) * (C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2)
        ≤ g * (C₆ / (4 * C₆ * (g * Real.sqrt g))) :=
          mul_le_mul hA_R hdiv_le (by positivity) hgpos.le
      _ = 1 / (4 * Real.sqrt g) := by
          have hC₆_ne : C₆ ≠ 0 := hC₆_pos.ne'
          have hg_ne : g ≠ 0 := hgpos.ne'
          have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
          field_simp [hC₆_ne, hg_ne, hsqrt_ne]
  -- Coin-flip precision choice
  let t_coin : ℕ := Nat.clog 2 (Nat.ceil (8 * g * Real.sqrt g) + 1)
  have h2t_ge : 8 * g * Real.sqrt g ≤ (2 : ℝ) ^ t_coin := by
    have h1 : Nat.ceil (8 * g * Real.sqrt g) + 1 ≤ 2 ^ t_coin :=
      Nat.le_pow_clog (by norm_num) _
    have h2 : (Nat.ceil (8 * g * Real.sqrt g) : ℝ) ≤ (2 : ℝ) ^ t_coin := by
      have : Nat.ceil (8 * g * Real.sqrt g) ≤ 2 ^ t_coin := by omega
      exact_mod_cast this
    exact le_trans (Nat.le_ceil _) h2
  have hcoin_err : (A.maxCountIn nonCliffordRot : ℝ) * (2 / (2 : ℝ) ^ t_coin) ≤
      1 / (4 * Real.sqrt g) := by
    have hA_R : (A.maxCountIn nonCliffordRot : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hA
    have hdiv_le : 2 / (2 : ℝ) ^ t_coin ≤ 2 / (8 * g * Real.sqrt g) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h2t_ge
    calc (A.maxCountIn nonCliffordRot : ℝ) * (2 / (2 : ℝ) ^ t_coin)
        ≤ g * (2 / (8 * g * Real.sqrt g)) :=
          mul_le_mul hA_R hdiv_le (by positivity) hgpos.le
      _ = 1 / (4 * Real.sqrt g) := by
          have hg_ne : g ≠ 0 := hgpos.ne'
          have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
          field_simp [hg_ne, hsqrt_ne]
          norm_num
  -- Hoeffding slack choice
  let L_tail : ℝ := max (Real.log (16 * Real.sqrt g)) 1
  have hL_ge1 : 1 ≤ L_tail := le_max_right _ _
  have hL_le_4log : L_tail ≤ 4 * Real.log (2 * g) := by
    have hpow4 : 16 * Real.sqrt g ≤ (2 * g) ^ 4 := by
      have hsqrt_le : Real.sqrt g ≤ g := by
        rw [hsqrt_eq]
        simpa using Real.rpow_le_rpow_of_exponent_le hg1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      have hg_le4 : g ≤ g ^ 4 := by
        have h1 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hg1
        nlinarith
      calc 16 * Real.sqrt g ≤ 16 * g := by nlinarith
        _ ≤ 16 * g ^ 4 := by nlinarith
        _ = (2 * g) ^ 4 := by ring
    have hlog_le : Real.log (16 * Real.sqrt g) ≤ 4 * Real.log (2 * g) := by
      calc Real.log (16 * Real.sqrt g)
          ≤ Real.log ((2 * g) ^ 4) := Real.log_le_log (by positivity) hpow4
        _ = 4 * Real.log (2 * g) := by rw [Real.log_pow]; norm_num
    exact max_le hlog_le (by linarith)
  let Δ : ℕ := Nat.ceil (2 * Real.sqrt (g * L_tail) + 2 * L_tail) + 1
  let f₀ : ℕ := G + Δ
  have hΔ_ge : 2 * Real.sqrt (g * L_tail) + 2 * L_tail ≤ (Δ : ℝ) := by
    have h1 : (Nat.ceil (2 * Real.sqrt (g * L_tail) + 2 * L_tail) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact le_trans (Nat.le_ceil _) h1
  have hΔ_le : (Δ : ℝ) ≤ 20 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
    have hceil_lt : (Nat.ceil (2 * Real.sqrt (g * L_tail) + 2 * L_tail) : ℝ) <
        2 * Real.sqrt (g * L_tail) + 2 * L_tail + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hΔ_lt : (Δ : ℝ) < 2 * Real.sqrt (g * L_tail) + 2 * L_tail + 2 := by
      have : (Δ : ℝ) = (Nat.ceil (2 * Real.sqrt (g * L_tail) + 2 * L_tail) : ℝ) + 1 := by
        dsimp [Δ]; push_cast; ring
      linarith
    exact r8_delta_le_bound g L_tail (Δ : ℝ) hgpos hL_ge1 hL_le_4log h1_le_2log
      hg12_le_g34 hg34_ge1 hΔ_lt
  have hbinom_err : 2 * r8_binomErr f₀ (A.maxCountIn nonCliffordRot + f₀) ≤
      1 / (4 * Real.sqrt g) := by
    have hmono : r8_binomErr f₀ (A.maxCountIn nonCliffordRot + f₀) ≤ r8_binomErr f₀ (G + f₀) :=
      r8_binomErr_le_add f₀ _ _ (Nat.add_le_add_right hA f₀)
    have hN1 : 1 ≤ G + f₀ := by omega
    have hhalf_lt : ((G + f₀ : ℕ) : ℝ) / 2 < (f₀ : ℝ) := by
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := by dsimp [Δ]; positivity
      have hf₀ : (f₀ : ℝ) = g + (Δ : ℝ) := by dsimp [f₀, g]; push_cast; ring
      have hN_eq : ((G + f₀ : ℕ) : ℝ) = 2 * g + (Δ : ℝ) := by dsimp [f₀, g]; push_cast; ring
      linarith
    have hhoeff := r8_hoeffding_binom_tail hN1 hhalf_lt
    have hexp_bound : -2 * ((f₀ : ℝ) - ((G + f₀ : ℕ) : ℝ) / 2) ^ 2 / ((G + f₀ : ℕ) : ℝ) ≤
        -L_tail := by
      have hdiff : (f₀ : ℝ) - ((G + f₀ : ℕ) : ℝ) / 2 = (Δ : ℝ) / 2 := by
        dsimp [f₀, g]; push_cast; ring
      have hN_eq : ((G + f₀ : ℕ) : ℝ) = 2 * g + (Δ : ℝ) := by
        dsimp [f₀, g]; push_cast; ring
      rw [hdiff, hN_eq]
      exact r8_tail_exp_bound g L_tail (Δ : ℝ) hgpos hL_ge1 hΔ_ge
    have hexp_le : Real.exp (-L_tail) ≤ 1 / (16 * Real.sqrt g) := by
      have hneg : -L_tail ≤ -Real.log (16 * Real.sqrt g) := neg_le_neg (le_max_left _ _)
      calc Real.exp (-L_tail)
          ≤ Real.exp (-Real.log (16 * Real.sqrt g)) := Real.exp_le_exp.mpr hneg
        _ = 1 / (16 * Real.sqrt g) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have htail_le : r8_binomErr f₀ (G + f₀) ≤ 1 / (16 * Real.sqrt g) :=
      hhoeff.trans ((Real.exp_le_exp.mpr hexp_bound).trans hexp_le)
    calc 2 * r8_binomErr f₀ (A.maxCountIn nonCliffordRot + f₀)
        ≤ 2 * r8_binomErr f₀ (G + f₀) := mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ 2 * (1 / (16 * Real.sqrt g)) := mul_le_mul_of_nonneg_left htail_le (by norm_num)
      _ ≤ 1 / (4 * Real.sqrt g) := by
          have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hgpos
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  -- Resource state preparation
  let δ_tot : ℝ := 1 / (8 * Real.sqrt g)
  have hδ_pos : 0 < δ_tot := by dsimp [δ_tot]; positivity
  have hL_pos : 1 ≤ r8_L b := by dsimp [r8_L]; omega
  have hM_pos : 2 ≤ r8_M b a_P := by dsimp [r8_M]; omega
  obtain ⟨cPrep, Φ, hcPrep_size, hχ₁, hχ₂, hdist_prep⟩ :=
    r8s1_prep_resource_states hA_pos hKMM (r8_L b) (r8_M b a_P) hL_pos hM_pos
      (r8_bankAngles b) hδ_pos
  have hcPrep_bound : (cPrep.size : ℝ) ≤ C_prep * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
    have h2div : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
    rw [h2div] at hcPrep_size
    exact r8_prep_size_bound M_L C_RS K_log K_log2 g (r8_L b : ℝ) δ_tot (cPrep.size : ℝ)
      hM_L_ge1 hC_RS_nonneg hg1 hg34_ge1 h1_le_2log (Nat.cast_nonneg _) hr8L_bound
      rfl rfl rfl hcPrep_size
  -- Assemble A'
  let B : AdaptiveCircuit CliffordTS (n + (r8_L b + r8_M b a_P)) :=
    r8_compileGridA b a_P t_coin P A f₀ (fun _ => true)
  let cAnc : Circuit CliffordTS (r8_L b + r8_M b a_P) := r8_toCliffordTS cPrep
  let A' : AdaptiveCircuit CliffordTS (n + (r8_L b + r8_M b a_P)) :=
    r8_prependCircuit (r8_liftAncCircuit n cAnc) B
  refine ⟨r8_L b + r8_M b a_P, A', ?_, ?_⟩
  · have hA'_cnt : A'.maxCountIn {tGate} ≤ cPrep.size + B.maxCountIn {tGate} := by
      calc A'.maxCountIn {tGate}
          ≤ (r8_liftAncCircuit n cAnc).size + B.maxCountIn {tGate} :=
            r8_prependCircuit_maxCountIn_le {tGate} _ B
        _ = cPrep.size + B.maxCountIn {tGate} := by
            dsimp only [cAnc]
            rw [r8_liftAncCircuit_size, r8_toCliffordTS_size]
    have hB_cnt : B.maxCountIn {tGate} ≤ 4 * (A.maxCountIn nonCliffordRot + f₀) := by
      have h := r8_compileGridA_maxCountIn b a_P t_coin hb_ge2 P hP_budget A f₀ (fun _ => true)
      rw [r8_emptyCount_const_true, add_zero] at h
      exact h
    have hB_cnt' : B.maxCountIn {tGate} ≤ 8 * G + 4 * Δ := by
      have : A.maxCountIn nonCliffordRot + f₀ ≤ 2 * G + Δ := by dsimp [f₀]; omega
      omega
    have hA'_R : (A'.maxCountIn {tGate} : ℝ) ≤
        (cPrep.size : ℝ) + 8 * g + 4 * (Δ : ℝ) := by
      have hle : A'.maxCountIn {tGate} ≤ cPrep.size + (8 * G + 4 * Δ) :=
        le_trans hA'_cnt (Nat.add_le_add_left hB_cnt' _)
      have hleR : (A'.maxCountIn {tGate} : ℝ) ≤ (cPrep.size : ℝ) + (8 * (G : ℝ) + 4 * (Δ : ℝ)) := by
        exact_mod_cast hle
      have hleR' : (A'.maxCountIn {tGate} : ℝ) ≤ (cPrep.size : ℝ) + 8 * g + 4 * (Δ : ℝ) := by
        dsimp [g]; linarith
      exact hleR'
    have h80 : 4 * (Δ : ℝ) ≤ 80 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by
      linarith [hΔ_le]
    calc (A'.maxCountIn {tGate} : ℝ)
        ≤ (cPrep.size : ℝ) + 8 * g + 4 * (Δ : ℝ) := hA'_R
      _ ≤ C_prep * g ^ (3 / 4 : ℝ) * Real.log (2 * g) + 8 * g +
            80 * g ^ (3 / 4 : ℝ) * Real.log (2 * g) := by linarith [hcPrep_bound, h80]
      _ = 8 * (G : ℝ) + C * (G : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (G : ℝ)) := by
          dsimp [C, g]; ring
  · intro m_ref ρ hρ
    let χ₁ : Qubits (r8_L b + r8_M b a_P) → ℂ :=
      cPrep.unitary.mulVec (r8_ket0Anc (r8_L b + r8_M b a_P))
    let χ₂ : Qubits (r8_L b + r8_M b a_P) → ℂ :=
      r8_productAncVec (M := r8_M b a_P) (r8_bankAngles b)
    have hprep_eq : A'.dataChannelRef m_ref ρ =
        r8_partialTraceAnc (B.channelRef m_ref (r8_tensorAncVec χ₁ ρ)) := by
      dsimp only [A', χ₁]
      rw [r8s1_prependAnc_dataChannelRef cAnc B m_ref ρ]
      have hunit : cAnc.unitary = cPrep.unitary := r8_toCliffordTS_unitary cPrep
      rw [hunit]
    let σ₁ := r8_partialTraceAnc (n := n) (a := r8_L b + r8_M b a_P)
      (B.channelRef m_ref (r8_tensorAncVec χ₁ ρ))
    let σ₂ := r8_partialTraceAnc (n := n) (a := r8_L b + r8_M b a_P)
      (B.channelRef m_ref (r8_tensorAncVec χ₂ ρ))
    let σ₃ := A.channelRef m_ref ρ
    have hdist12 : WildeQIT.traceDist σ₁ σ₂ ≤ 2 * δ_tot :=
      r8s1_channelWithAnc_approx_le r8s1_cliffordTS_isUnitary B hχ₁ hχ₂
        hδ_pos.le Φ hdist_prep m_ref hρ
    have h2δ : 2 * δ_tot = 1 / (4 * Real.sqrt g) := by
      dsimp [δ_tot]
      have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
      field_simp [hsqrt_ne]
      ring
    have hσ2_pt : r8_partialTraceAnc (n := n) (a := r8_L b + r8_M b a_P)
        (r8_tensorAncVec χ₂ ρ) = ρ :=
      r8_partialTraceAnc_tensorAncVec_of_norm hχ₂ ρ
    have hdist23_raw : WildeQIT.traceDist σ₂ σ₃ ≤
        2 * r8_binomErr f₀ (A.maxCountIn nonCliffordRot + f₀) +
          (A.maxCountIn nonCliffordRot : ℝ) *
            (C₆ / ((2 ^ b : ℕ) : ℝ) ^ 2 + 2 / (2 : ℝ) ^ t_coin) := by
      have hraw := r8_compileGridA_close b a_P t_coin hb_ge2 P hP_budget hP_eq
        hC₆_pos.le hclaim6 A f₀ m_ref (fun _ => true) (r8_tensorAncVec χ₂ ρ)
        (r8s1_isDensityOperator_tensorAncVec hχ₂ hρ)
        (r8_hasAncStateLe_productAncVec n b a_P (b - 2) m_ref ρ)
      dsimp only [r8_a] at hraw
      rw [hσ2_pt] at hraw
      exact hraw
    have hdist23 : WildeQIT.traceDist σ₂ σ₃ ≤
        1 / (4 * Real.sqrt g) + (1 / (4 * Real.sqrt g) + 1 / (4 * Real.sqrt g)) := by
      refine hdist23_raw.trans ?_
      rw [mul_add]
      exact add_le_add hbinom_err (add_le_add hclaim6_err hcoin_err)
    have hherm1 : σ₁.IsHermitian :=
      (r8s1_isDensityOperator_partialTraceAnc
        (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary B
          (r8s1_isDensityOperator_tensorAncVec hχ₁ hρ))).1.isHermitian
    have hherm2 : σ₂.IsHermitian :=
      (r8s1_isDensityOperator_partialTraceAnc
        (r8s1_isDensityOperator_channelRef r8s1_cliffordTS_isUnitary B
          (r8s1_isDensityOperator_tensorAncVec hχ₂ hρ))).1.isHermitian
    have hherm3 : σ₃.IsHermitian :=
      (r8s1_isDensityOperator_channelRef r8s1_cliffordRot_isUnitary A hρ).1.isHermitian
    rw [hprep_eq]
    change WildeQIT.traceDist σ₁ σ₃ ≤ 1 / Real.sqrt (G : ℝ)
    calc WildeQIT.traceDist σ₁ σ₃
        ≤ WildeQIT.traceDist σ₁ σ₂ + WildeQIT.traceDist σ₂ σ₃ :=
          r8s1_traceDist_triangle hherm1 hherm2 hherm3
      _ ≤ 2 * δ_tot + (1 / (4 * Real.sqrt g) + (1 / (4 * Real.sqrt g) + 1 / (4 * Real.sqrt g))) :=
          add_le_add hdist12 hdist23
      _ = 1 / Real.sqrt (G : ℝ) := by
          rw [h2δ]; dsimp [g]; ring
