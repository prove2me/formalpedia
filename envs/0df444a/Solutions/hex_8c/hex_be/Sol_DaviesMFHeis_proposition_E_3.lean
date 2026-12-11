-- Prove2me | solution 1 for DaviesMFHeis.proposition_E_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:43:01.51583+00:00
-- url     : https://prove2.me/submissions/03a6fa7b-e985-4c02-af68-b9475ac429e5

/- Adapted from the Apache-2.0 Formal Papers and Tau Ceti libraries. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_90.hex_43.Thm_DaviesMFHeis_corollary_C_4

noncomputable section

section

/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/

/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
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

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix

end

section

/- Released under the Apache 2.0 license. -/

section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projectors at distinct real energies have orthogonal ranges. -/
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]


end PaperLib.Matrix

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))


end Papers.arxiv_2607_21798

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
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

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl


end Papers.arxiv_2607_21798

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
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

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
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

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def forwardTerm (B Y : Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem trace_forward_add_reverse (R B X Y : Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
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

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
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

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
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

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798

end

section

/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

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

/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)


end DaviesMissionPort

end

section

/-! # The mission's generator, detailed balance and energy comparison

The formal-papers results apply after identifying the mission's energy
projectors and writing its two normalized half densities as one partition
factor multiplying the two unnormalized Gibbs weights.
-/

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

/-- The two KMS inner products of the physical Hamiltonian agree exactly. -/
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

/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/

section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
/-- The real quantum expectation value
$\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{R}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
/-- Let $R$ be a ring and $V$ an $R$-module. The commutator $[A, B] = A \circ B - B \circ A$ of
two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
/-- Definitional expansion of `commutatorOp` in terms of linear map composition:
$[A, B] = A \circ B - B \circ A$. -/
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
/-- Evaluating `commutatorOp A B` on a vector $v \in V$ gives $A(B(v)) - B(A(v))$. -/
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
/-- Let $R$ be a semiring and $V$ an $R$-module. The anticommutator
$\{A, B\} = A \circ B + B \circ A$ of two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The symmetrized quantum observable covariance
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
\langle A \rangle_\psi \langle B \rangle_\psi$ of two linear operators $A, B : H \to_{\mathbb{C}} H$
in a state $\psi \in H$. -/
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
/-- The single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
/-- The single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
/-- The single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $-i$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $i$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Bool}, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
/-- The spin eigenvalue $\pm 1 \in \mathbb{R}$ associated with a Boolean bit $b \in \mathrm{Bool}$,
sending $\mathrm{false} \mapsto 1$ and $\mathrm{true} \mapsto -1$. -/
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The spin eigenvalue of `false` equals $+1$. -/
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
/-- The spin eigenvalue of `true` equals $-1$. -/
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
/-- The diagonal computational-basis linear operator on $\mathrm{QubitSpace}(n)$ associated with a
real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, acting on $\psi$ by
pointwise multiplication $(\mathrm{diagBasisOp}(f)\psi)(x) = f(x)\psi(x)$. -/
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ «φ» := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `diagBasisOp f`. -/
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
/-- The multi-qubit Pauli-$Z_i$ linear operator on $\mathrm{QubitSpace}(n)$ acting diagonally in
the computational basis by $(\mathrm{pauliZOp}(i)\psi)(x) = \mathrm{bitSpin}(x_i)\psi(x)$. -/
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
/-- Coordinate evaluation of `pauliZOp i`. -/
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
/-- Coordinate bit-flip map $\tau_i(x)$ flipping the $i$-th Boolean coordinate of an $n$-bit
string. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
/-- Evaluating `bitFlip i x` unfolds to `Function.update x i (!x i)`. -/
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
/-- Flipping bit $i$ negates the $i$-th coordinate. -/
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
/-- Flipping bit $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
/-- Applying `bitFlip i` twice returns the original bitstring. -/
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
/-- The coordinate bit-flip map `bitFlip i` is an involution on `Fin n → Bool`. -/
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
/-- The coordinate bit-flip involution `bitFlip i` bundled as a permutation
`Equiv.Perm (Fin n → Bool)`. -/
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
/-- Evaluating `bitFlipEquiv i` on $x$ yields `bitFlip i x`. -/
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
/-- The multi-qubit Pauli-$X_i$ linear operator on $\mathrm{QubitSpace}(n)$ flipping the $i$-th bit
of the computational basis coordinate. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `pauliXOp i`. -/
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
/-- The multi-qubit Pauli-$Y_i$ linear operator on $\mathrm{QubitSpace}(n)$, acting in the
computational basis by $(Y_i\psi)(x) = -i\,\mathrm{bitSpin}(x_i)\,\psi(\tau_i(x))$. -/
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ «φ» := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `pauliYOp i`. -/
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators

end

section

/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/

section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Every linear operator commutes with itself: $[A, A] = 0$. -/
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra

end

section

/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/

section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
/-- The single-qubit Pauli-$Y$ matrix is Hermitian ($Y^{\dagger} = Y$). -/
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Every spin eigenvalue is an involution: $\mathrm{bitSpin}(b) \cdot \mathrm{bitSpin}(b) = 1$. -/
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
/-- Logical negation of a Boolean bit negates its spin eigenvalue. -/
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
/-- Every diagonal Ising operator `diagBasisOp f` with real potential $f$ is symmetric. -/
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ «φ»
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Composition of diagonal operators corresponds to pointwise multiplication of potentials. -/
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
/-- Any two diagonal computational-basis operators commute: $[H_f, H_g] = 0$. -/
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
/-- Every multi-qubit Pauli-$Z_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
/-- Every multi-qubit Pauli-$Z_i$ operator is an involution: $Z_i \circ Z_i = \mathrm{id}$. -/
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
/-- All multi-qubit Pauli-$Z$ operators pairwise commute: $[Z_i, Z_j] = 0$. -/
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
/-- Coordinate bit-flips commute across all sites: $\tau_j(\tau_i(x)) = \tau_i(\tau_j(x))$. -/
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
/-- Flipping the $i$-th bit of $x$ produces a bitstring distinct from $x$: $\tau_i(x) \ne x$. -/
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
/-- Every multi-qubit Pauli-$X_i$ operator is an involution: $X_i \circ X_i = \mathrm{id}$. -/
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
/-- Every multi-qubit Pauli-$X_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ «φ»; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
/-- All multi-qubit Pauli-$X$ operators pairwise commute: $[X_i, X_j] = 0$. -/
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
/-- Every multi-qubit Pauli-$Y_i$ operator is an involution: $Y_i \circ Y_i = \mathrm{id}$. -/
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
/-- Every multi-qubit Pauli-$Y_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ «φ»; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
/-- All multi-qubit Pauli-$Y$ operators pairwise commute: $[Y_i, Y_j] = 0$. -/
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation

end

section

/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/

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
/-- Phase factor $i^{k.\mathrm{val}} \in \{\pm 1, \pm i\}$ indexed by $k \in \mathrm{ZMod}\,4$. -/
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
/-- Definitional equation for `pauliPhase`. -/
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
/-- Additivity of `pauliPhase`: $i^{k+m} = i^k i^m$ for $k, m \in \mathrm{ZMod}\,4$. -/
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
/-- Product of `pauliPhase` over a finite index set equals `pauliPhase` of the sum in `ZMod 4`. -/
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
/-- Conjugating `pauliPhase k` negates the exponent in `ZMod 4`. -/
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
/-- The complexified single-qubit Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
/-- Entry evaluation of `pauliZMatC`. -/
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
/-- The complexified single-qubit Pauli-$X$ matrix `[[0, 1], [1, 0]]`. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
/-- Entry evaluation of `pauliXMatC`. -/
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- The four unphased Pauli matrices indexed by $(x, z) \in \mathrm{Bool} \times \mathrm{Bool}$:
$(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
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
/-- Every unphased Pauli matrix `pauliBitMat x z` is Hermitian. -/
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
/-- Phase cocycle `pauliMulPhase x₁ z₁ x₂ z₂ : ZMod 4` governing multiplication of two unphased
single-qubit Pauli matrices: $P_{x_1, z_1} P_{x_2, z_2} = i^{\mathrm{pauliMulPhase}}
P_{x_1 \oplus x_2, z_1 \oplus z_2}$. -/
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
/-- Product formula for unphased single-qubit Pauli matrices. -/
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation

end

section

/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/

section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
/-- Tensor-product $n$-qubit Pauli matrix $i^k \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$ indexed by
computational-basis bitstrings `Fin n → Bool`. -/
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
/-- Definitional entry formula for `pauliNMat`. -/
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
/-- Product law for $n$-qubit Pauli matrices. -/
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
/-- Every `pauliNMat k x z` lies in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
/-- $n$-qubit Pauli matrix packaged in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
/-- Site-$i$ Pauli-$X$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
/-- Site-$i$ Pauli-$Y$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
/-- Site-$i$ Pauli-$Z$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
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
/-- Bridge identifying `pauliSiteZ i` via `Matrix.toEuclideanLin` with `pauliZOp i`. -/
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteX i` via `Matrix.toEuclideanLin` with `pauliXOp i`. -/
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteY i` via `Matrix.toEuclideanLin` with `pauliYOp i`. -/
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

section

/- Quantum-information lemmas from the Apache-2.0 Formal Papers library. -/

section

section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
/-- Definitional expansion of `anticommutatorOp` in terms of linear map composition:
$\{A, B\} = A \circ B + B \circ A$. -/
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
/-- Evaluating `anticommutatorOp A B` on a vector $v \in V$ gives $A(B(v)) + B(A(v))$. -/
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
/-- Symmetry of the linear operator anticommutator: $\{A, B\} = \{B, A\}$. -/
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Left scalar linearity of the linear operator commutator for any compatible commuting scalar
action: $[c \cdot A, B] = c \cdot [A, B]$. -/
lemma commutatorOp_smul_left {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp (c • A) B = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]
/-- Right scalar linearity of the linear operator commutator for any compatible commuting scalar
action: $[A, c \cdot B] = c \cdot [A, B]$. -/
lemma commutatorOp_smul_right {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp A (c • B) = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
end QuantumInformation
end CommutatorRingAlgebra

open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
/-- Same-site Pauli composition law: $Z_i \circ X_i = i Y_i$. -/
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
/-- Same-site Pauli composition law: $X_i \circ Y_i = i Z_i$. -/
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
/-- Same-site Pauli composition law: $Y_i \circ Z_i = i X_i$. -/
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
/-- On the same qubit site $i$, $X_i$ and $Z_i$ anticommute: $\{X_i, Z_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
/-- Symmetric form of same-site Pauli anticommutation: $\{Z_i, X_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
/-- On the same qubit site $i$, $X_i$ and $Y_i$ anticommute: $\{X_i, Y_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
/-- On the same qubit site $i$, $Y_i$ and $Z_i$ anticommute: $\{Y_i, Z_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
/-- Same-site Pauli Lie commutation relation $[Z_i, X_i] = 2i Y_i$. -/
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
/-- Same-site Pauli Lie commutation relation $[X_i, Y_i] = 2i Z_i$. -/
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
/-- Same-site Pauli Lie commutation relation $[Y_i, Z_i] = 2i X_i$. -/
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
/-- On distinct qubit sites $i \ne j$, $Z_i$ and $X_j$ commute: $[Z_i, X_j] = 0$. -/
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
/-- On distinct qubit sites $i \ne j$, $X_i$ and $Y_j$ commute: $[X_i, Y_j] = 0$. -/
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
/-- On distinct qubit sites $i \ne j$, $Y_i$ and $Z_j$ commute: $[Y_i, Z_j] = 0$. -/
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation

end

section

/- From the Apache-2.0 Formal Papers XXX spin-chain library. -/

section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
/-- Coordinate bitstring transposition swapping the Boolean values at sites `i` and `j`. -/
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
lemma bitSwap_def {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    bitSwap i j x = fun k ↦ x (Equiv.swap i j k) := by rfl
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
/-- Two-site permutation (swap) operator $P_{ij}$ on `QubitSpace N`. -/
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
/-- Heisenberg Pauli dot product $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j =
X_i X_j + Y_i Y_j + Z_i Z_j$. -/
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
lemma pauliDotOp_def {N : ℕ} (i j : Fin N) : pauliDotOp i j =
    pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j := by rfl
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
/-- **Fundamental Heisenberg Exchange Identity**: for distinct sites $i \neq j$,
$\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j = 2 P_{ij} - I$. -/
theorem pauliDotOp_eq_two_smul_siteSwapOp_sub_one {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    pauliDotOp i j = (2 : ℂ) • siteSwapOp i j - 1 := by
  ext ψ x
  simp only [pauliDotOp_apply, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
    siteSwapOp_apply, Module.End.one_eq_id, LinearMap.id_apply, bitFlip_ne x hij.symm]
  by_cases h : x i = x j
  · rw [bitSwap_of_eq h, h]; apply Complex.ext <;> cases x j <;> simp <;> ring
  · rw [bitFlip_bitFlip_eq_bitSwap hij h]
    apply Complex.ext <;> cases hxi : x i <;> cases hxj : x j <;> simp_all <;> ring
end SpinLadderAndDot
section Symmetries
/-- Total spin-$x$ generator $S^x = \frac{1}{2}\sum_{i=0}^{N-1} X_i$ on `QubitSpace N`. -/
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
/-- Total spin-$y$ generator $S^y = \frac{1}{2}\sum_{i=0}^{N-1} Y_i$ on `QubitSpace N`. -/
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
/-- Total spin-$z$ generator $S^z = \frac{1}{2}\sum_{i=0}^{N-1} Z_i$ on `QubitSpace N`. -/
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
/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^x, S^y] = i S^z$. -/
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^y, S^z] = i S^x$. -/
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^z, S^x] = i S^y$. -/
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The complete-graph spin Hamiltonian

The site matrices act on the computational basis of all bit strings. Cartesian axes are
numbered X, Y, Z, in that order. We distinguish the pair Hamiltonian of (1.1) from the
rescaled operator of (2.8).
-/

section

namespace Papers.arxiv_2607_21798

open QuantumInformation Matrix

/-- The usual Pauli matrix at site `i`, with eigenvalues ±1. -/
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis

/-- The axis indexed by 0 is the Pauli X matrix. -/
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl

/-- The axis indexed by 1 is the Pauli Y matrix. -/
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl

/-- The axis indexed by 2 is the Pauli Z matrix. -/
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl

/-- Spin one half along a Cartesian axis at one site. -/
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i

/-- The sum of local spins along a single axis. -/
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i

/-- The sum of the three squared collective Cartesian spin operators. -/
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2

/-- Isotropic spin coupling summed over the unordered pairs of distinct sites. -/
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0

/-- The unordered pair interaction in computational coordinates. -/
theorem pairInteraction_def (n : ℕ) :
    pairInteraction n = ∑ a : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then siteSpin a i * siteSpin a j else 0 := by simp [pairInteraction]

/-- The ferromagnetic pair Hamiltonian in (1.1). -/
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n

/-- The shifted and doubled Casimir normalization used in (2.8). -/
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n

/-- The working Hamiltonian acts as minus the total-spin Casimir divided by the number of sites. -/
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

/-- The three Pauli jumps, with the spin normalization, are Hermitian. -/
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

/-- The collective spin along a fixed Cartesian axis is an observable. -/
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i

/-- The squared total spin is Hermitian. -/
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2

/-- The local spin components along a fixed axis commute. -/
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]

/-- Each local Cartesian spin squares to one quarter times the identity. -/
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num

/-- The one-site Casimir in Appendix A.3.1, embedded in an arbitrary number of sites. -/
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

/-- Expansion of total spin into the on-site Casimirs and unordered pair interactions. -/
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The two-site total spin consists of the two on-site Casimirs and twice the spin coupling. -/
theorem two_site_casimir :
    totalSpinSquared 2 = (3 / 2 : ℂ) • 1 +
      (2 : ℂ) • (∑ a : Fin 3, siteSpin a (0 : Fin 2) * siteSpin a (1 : Fin 2)) := by
  rw [totalSpinSquared_eq]
  norm_num [pairInteraction, Fin.sum_univ_two]

/-- Appendix A.3.3 as an equality of the matrices in the computational basis. -/
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring

/-- Exact affine relation between the two Hamiltonians at the operator level. -/
theorem pairHamiltonian_eq_working (n : ℕ+) :
    pairHamiltonian n = (3 / 8 : ℂ) • 1 + (1 / 2 : ℂ) • workingHamiltonian n := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp

/-- Both normalizations in (1.1) and (2.8) define Hermitian Hamiltonians. -/
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The spectral-gap statements

The proof target is `WorkingGapStatement`, with Hamiltonian `−S_tot²/n` and inverse temperature
β in the Gibbs weight `exp(−β H)`. The pair Hamiltonian of Eq. (1.1) uses inverse temperature
`2 * β` for the same dynamics, as proved in `HamiltonianRescaling`.
The minimal positive eigenvalue is characterized by attainment and minimality. The inverse
system size is only evaluated at positive system sizes, and every asymptotic bound is taken
at fixed inverse temperature along the full positive-integer sequence.
-/

section

namespace Papers.arxiv_2607_21798

open Filter Asymptotics

/-- The Heisenberg-picture generator of Eq. (1.1) with all `3n` local spin jumps. -/
noncomputable def pairDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (pairHamiltonian n) (hamiltonians_isHermitian n).1
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The generator for the rescaled Hamiltonian in Section 2, with identical local jumps. -/
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β


end Papers.arxiv_2607_21798

end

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

section
open scoped Kronecker
namespace Matrix
/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of square matrices `A : Matrix m m R` and
`B : Matrix n n R` over a semiring `R`. -/
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
/-- Definitional expansion of `Matrix.kroneckerSum`. -/
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
/-- Swapping row and column product factors in `A ⊗ₖ B` yields `B ⊗ₖ A` whenever every entry of `A`
commutes with every entry of `B`. -/
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
/-- Over a commutative magma, swapping row and column product factors via `Prod.swap` in `A ⊗ₖ B`
yields `B ⊗ₖ A`. -/
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
/-- Over a commutative magma, swapping row and column product factors in `A ⊗ₖ B` yields `B ⊗ₖ A`.
-/
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
/-- The summands `A ⊗ₖ 1` and `1 ⊗ₖ B` of `kroneckerSum A B` commute over any commutative semiring.
-/
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix

end

section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
/-- Canonical equivalence splitting a dependent family `∀ j : ι, α j` into all coordinates
other than `i` on the left and coordinate `i` on the right. -/
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
/-- Definitional expansion of `Matrix.piSplitRight`. -/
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
/-- Reindex a square matrix on `∀ j, α j` to `(∀ j : {j : ι // j ≠ i}, α j) × α i` by
isolating site `i` on the right. -/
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
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
/-- Lift a single-site matrix `A` on site `i` to the full multipartite index space by tensoring
with the identity on all other sites: `I_{-i} ⊗ A` transported back from `piSplitRight i α`. -/
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
/-- Definitional expansion of `Matrix.subsystemLift`. -/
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
/-- Isolating site `i` of `subsystemLift i A` produces `1 ⊗ₖ A`. -/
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
/-- The multi-factor Kronecker product `⨂_{i} M i` of site matrices
`M : ∀ i, Matrix (α i) (α i) R`, with entry `(σ, τ) ↦ ∏ i, M i (σ i) (τ i)`. -/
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
end MultiKronecker
end Matrix
end

section

section
namespace QuantumInformation
open scoped Matrix
section SubsystemLiftAndBond
/-- Identification of single-site lift `Matrix.subsystemLift i A` as the `Matrix.piKronecker`
product updating the identity family at site `i` to `A`. -/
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
/-- Bundled `R`-algebra homomorphism embedding single-site matrices at site `i` via
`Matrix.subsystemLift`. -/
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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

section
open Matrix Complex
open scoped ComplexConjugate
namespace TauCeti
/-- The **Pauli map** `x ↦ x₀ σ₁ + x₁ σ₂ + x₂ σ₃` from `ℝ³` to the `2 × 2` complex matrices, where
`σ₁ = !![0, 1; 1, 0]`, `σ₂ = !![0, -i; i, 0]` and `σ₃ = !![1, 0; 0, -1]` are the Pauli matrices.
It is a real-linear isomorphism onto the traceless Hermitian matrices (`TauCeti.pauli_pauliCoord`,
`TauCeti.pauliCoord_pauli`). -/
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
/-- The entries of the Pauli map. -/
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)
/-- The coordinates `(Re A₁₀, Im A₁₀, Re A₀₀)` of a `2 × 2` complex matrix `A`. On the traceless
Hermitian matrices these are the coordinates in the Pauli basis, so that
`pauli (pauliCoord A) = A` (`TauCeti.pauli_pauliCoord`); on other matrices they forget the
remaining entries. -/
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 1 0).re, (A 1 0).im, (A 0 0).re]
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp
/-- The entries of `TauCeti.pauliCoord`. -/
theorem pauliCoord_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoord A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re] :=
  (rfl)
/-- The Pauli map takes Hermitian values. -/
theorem isHermitian_pauli (x : Fin 3 → ℝ) : (pauli x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, Complex.ext_iff]
/-- The Pauli map takes traceless values. -/
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]
/-- A traceless Hermitian `2 × 2` matrix is the image under the Pauli map of its Pauli
coordinates. -/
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
/-- The **product formula** of the Pauli map:
`pauli x * pauli y = (x ⬝ᵥ y) • 1 + i • pauli (x ⨯₃ y)`. -/
theorem pauli_mul_pauli (x y : Fin 3 → ℝ) :
    pauli x * pauli y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauli (x ⨯₃ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
/-- The trace form of the Pauli map is twice the dot product: the matrices `σᵢ / √2` are
orthonormal for the real inner product `Re tr (A* B)` on the Hermitian matrices. -/
theorem trace_pauli_mul_pauli (x y : Fin 3 → ℝ) :
    (pauli x * pauli y).trace = 2 * ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [pauli_mul_pauli, trace_add, trace_smul, trace_smul, trace_pauli, trace_one]
  simp [mul_comm]
end TauCeti

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Collective rotations of physical qubits

We identify the single-site spin matrices on bit strings with the Pauli map on the
standard two-dimensional representation. Conjugating all ququbitBitMatrix rotates each site's
three Cartesian components by the same real orthogonal matrix.
-/

section

namespace Matrix

/-- Mathlib's star-algebra reindexing equivalence, on the mission compiler. -/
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

/-- Reindex a two-level operator in the Boolean computational basis. -/
abbrev qubitBitMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv A

/-- A two-by-two matrix acting on site `i` and as the identity elsewhere. -/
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

/-- Each Pauli generator is the corresponding Cartesian single-qubit matrix lifted to its site. -/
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


end Papers.arxiv_2607_21798

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Permutations and the product symmetry

The physical site permutation relabels bit strings. Its conjugation moves a site
observable to the permuted site, so the sum over sites is invariant.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix QuantumInformation

/-- The unitary that sends the basis vector for `x` to the one for `x ∘ σ.symm`. -/
noncomputable def sitePermutationUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  ⟨τ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Matrix entries of an observable conjugated by a permutation of qubits. -/
theorem sitePermutation_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) X x y = X (x ∘ σ) (y ∘ σ) := by
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  change (τ.permMatrix ℂ * X * (τ.permMatrix ℂ)ᴴ) x y = _
  rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Relabeling sites transports any one-site matrix to its image site. -/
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

/-- Site permutation covariance of all three local spins. -/
theorem sitePermutation_conj_siteSpin {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin 3) (i : Fin n) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (siteSpin a i) = siteSpin a (σ i) := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, sitePermutation_conj_embedding]

/-- The working Hamiltonian is invariant under every permutation of the sites. -/
theorem sitePermutation_conj_workingHamiltonian (n : ℕ+) (σ : Equiv.Perm (Fin (n : ℕ))) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (workingHamiltonian n) =
      workingHamiltonian n := by
  simp only [workingHamiltonian_def, totalSpinSquared, map_smul, map_sum, map_pow,
    collectiveSpin, sitePermutation_conj_siteSpin, Equiv.sum_comp σ]


end Papers.arxiv_2607_21798

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Spin expansion of a transposition

The swap jump is the permutation of two physical sites. The Heisenberg exchange
identity gives its decomposition into three two-site spin products and the identity.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix QuantumInformation XXXSpinChain

/-- The physical unitary exchanging the quantum states at two sites. -/
noncomputable def swapJump {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (sitePermutationUnitary (Equiv.swap i j)).val

private theorem swap_toEuclideanLin {n : ℕ} (i j : Fin n) :
    Matrix.toEuclideanLin (swapJump i j) = siteSwapOp i j := by
  ext ψ x
  let τ : Equiv.Perm (Fin n → Bool) := ((Equiv.swap i j).arrowCongr (Equiv.refl Bool)).symm
  change (toEuclideanLin (τ.permMatrix ℂ) ψ).ofLp x = _
  rw [toLpLin_apply, Matrix.permMatrix_mulVec, siteSwapOp_apply, bitSwap_def]
  rfl

/-- In the spin-one-half convention `SWAP = I/2 + 2 Σₐ Sᵃᵢ Sᵃⱼ` for distinct sites. -/
theorem swapJump_eq_spin {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    swapJump i j = (1 / 2 : ℂ) • 1 + (2 : ℂ) • ∑ a, siteSpin a i * siteSpin a j := by
  apply Matrix.toEuclideanLin.injective
  rw [swap_toEuclideanLin]
  have h := pauliDotOp_eq_two_smul_siteSwapOp_sub_one hij
  simp only [pauliDotOp_def] at h
  simp only [map_add, map_smul, Fin.sum_univ_three, siteSpin, Matrix.smul_mul,
    Matrix.mul_smul, sitePauli_x, sitePauli_y, sitePauli_z, Matrix.toLpLin_mul_same,
    Matrix.toLpLin_one, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
  linear_combination (norm := module) (-1 / 2 : ℂ) • h

/-- A transposition is a Hermitian jump. -/
theorem swapJump_isHermitian {n : ℕ} (i j : Fin n) : (swapJump i j).IsHermitian := by
  let τ : Equiv.Perm (Fin n → Bool) := ((Equiv.swap i j).arrowCongr (Equiv.refl Bool)).symm
  change (τ.permMatrix ℂ)ᴴ = τ.permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix]
  congr 1

/-- Swap jumps carry only the zero Bohr frequency. -/
theorem workingHamiltonian_commute_swapJump (n : ℕ+) (i j : Fin (n : ℕ)) :
    Commute (workingHamiltonian n) (swapJump i j) := by
  let V := sitePermutationUnitary (Equiv.swap i j)
  have e := sitePermutation_conj_workingHamiltonian n (Equiv.swap i j)
  change V.val * workingHamiltonian n * star V.val = workingHamiltonian n at e
  change workingHamiltonian n * V.val = V.val * workingHamiltonian n
  simpa only [mul_assoc, Matrix.mem_unitaryGroup_iff'.mp V.property, mul_one]
    using (congrArg (· * V.val) e).symm

end Papers.arxiv_2607_21798

end

namespace ProbabilityTheory
variable {V : Type*}
def sym2Swap (e : Sym2 V) : Equiv.Perm V := by
  classical exact Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e

@[simp, grind =] theorem sym2Swap_mk [DecidableEq V] (u v : V) :
    sym2Swap s(u, v) = Equiv.swap u v := by
  unfold sym2Swap; rw [Sym2.lift_mk]; ext x; simp only [Equiv.swap_apply_def]
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2]


end ProbabilityTheory

namespace Papers.arxiv_2607_21798
open Matrix ProbabilityTheory
noncomputable def permutationAction (n : ℕ) :
    Equiv.Perm (Fin n) →* Module.End ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) where
  toFun σ := (Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ)).toAlgEquiv.toLinearMap
    |>.restrictScalars ℝ
  map_one' := by
    ext X x y
    exact sitePermutation_conj_apply 1 X x y
  map_mul' σ τ := by
    ext X x y
    change Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary (σ * τ)) X x y =
      Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ)
        (Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary τ) X) x y
    rw [sitePermutation_conj_apply, sitePermutation_conj_apply, sitePermutation_conj_apply]
    rfl


end Papers.arxiv_2607_21798

namespace Papers.arxiv_2607_21798
open Matrix
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩

/-- A jump commuting with the Hamiltonian has only its zero-frequency component. -/
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.spectral_projectors_orthogonal H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw


end Papers.arxiv_2607_21798

section

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

/-! The explicit Frobenius norm and strong operator–Frobenius product bounds
from PaperLib, on the mission's pinned Mathlib. -/

noncomputable section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The explicit squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Definitional unfolding of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- The explicit Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖²)` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)

/-- Definitional unfolding of `Matrix.frobNormOf`. -/
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormOf` coincides with the scoped Mathlib Frobenius norm. -/
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]

@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]

theorem frobNormOf_add_le (A B : Matrix m n 𝕜) :
    frobNormOf (A + B) ≤ frobNormOf A + frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using norm_add_le A B

private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

open scoped Matrix.Norms.L2Operator in
/-- **Strong left operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_op ‖B‖_F` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..

open scoped Matrix.Norms.L2Operator in
/-- **Strong right operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_F ‖B‖_op` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]

end Matrix

end
end

namespace Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
/-- Nonnegativity of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormSqOf A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Nonnegativity of `Matrix.frobNormOf`. -/
theorem frobNormOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormOf A :=
  Real.sqrt_nonneg _
@[simp]
theorem frobNormOf_sq (A : Matrix m n 𝕜) : frobNormOf A ^ 2 = frobNormSqOf A :=
  Real.sq_sqrt (frobNormSqOf_nonneg A)
@[simp]
theorem frobNormSqOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormSqOf (c • A) = ‖c‖ ^ 2 * frobNormSqOf A := by
  simp [frobNormSqOf_def, mul_pow, Finset.mul_sum]
@[simp]
theorem frobNormOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormOf (c • A) = ‖c‖ * frobNormOf A := by
  rw [frobNormOf_def, frobNormSqOf_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), frobNormOf_def]

end Matrix

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# KMS estimate for a product commutator

Appendix E compares local and two-site jumps. Conjugation by the thermal quarter weight
converts the KMS norm into a Hilbert–Schmidt norm, for which multiplication on either side
is bounded by the corresponding operator norm.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The exponential definition of the unnormalized Gibbs weight. -/
theorem thermalWeight_eq_exp {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    thermalWeight H t = NormedSpace.exp ((-t) • H) := by
  rw [thermalWeight, cfc_comp_const_mul (-t) Real.exp H
    (Real.continuous_exp.continuousOn) hH.isSelfAdjoint]
  exact CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    hH.isSelfAdjoint)

/-- Hilbert–Schmidt representation of the squared KMS norm, with the Gibbs normalization. -/
theorem gibbsKMS_re_eq_frobenius (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    (gibbsKMS H β X X).re = Matrix.frobNormOf (Q * X * Q) ^ 2 / thermalPartition H β := by
  intro Q
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re, Matrix.frobNormOf_sq]
  congr 1
  exact Matrix.re_trace_conjTranspose_mul_self (Q * X * Q)

/-- Lemma E.2. The two modular norm estimates needed by the product rule give the stated
bound for arbitrary complex observables. Taking the two signs of β for both jumps as in the
manuscript supplies these estimates. -/
theorem product_commutator_kms_bound [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β c : ℝ) (A B X : Matrix d d ℂ)
    (hA : ‖NormedSpace.exp ((-(β / 4)) • H) * A * NormedSpace.exp ((β / 4) • H)‖ ≤ c)
    (hB : ‖NormedSpace.exp ((β / 4) • H) * B * NormedSpace.exp ((-(β / 4)) • H)‖ ≤ c) :
    let D := fun J : Matrix d d ℂ ↦ J * X - X * J
    (gibbsKMS H β (D (A * B)) (D (A * B))).re ≤
      2 * c ^ 2 * ((gibbsKMS H β (D A) (D A)).re + (gibbsKMS H β (D B) (D B)).re) := by
  intro D
  let Q := thermalWeight H (β / 4)
  let V := thermalWeight H (-(β / 4))
  have hqv : Q * V = 1 := thermalWeight_mul_neg hH _
  have hvq : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
  have ha : ‖Q * A * V‖ ≤ c := by simpa only [Q, V, thermalWeight_eq_exp hH, neg_neg] using hA
  have hb : ‖V * B * Q‖ ≤ c := by simpa only [Q, V, thermalWeight_eq_exp hH, neg_neg] using hB
  have hprod : Q * D (A * B) * Q =
      (Q * A * V) * (Q * D B * Q) + (Q * D A * Q) * (V * B * Q) := by
    have h₁ : (Q * A * V) * (Q * D B * Q) = (Q * A) * (D B * Q) := by
      simp only [mul_assoc, ← mul_assoc V Q, hvq, one_mul]
    have h₂ : (Q * D A * Q) * (V * B * Q) = (Q * D A) * (B * Q) := by
      simp only [mul_assoc, ← mul_assoc Q V, hqv, one_mul]
    rw [h₁, h₂]
    dsimp [D]
    noncomm_ring
  let f := fun J : Matrix d d ℂ ↦ Matrix.frobNormOf (Q * D J * Q)
  have hf (J : Matrix d d ℂ) : 0 ≤ f J := Matrix.frobNormOf_nonneg _
  have hh : f (A * B) ≤ c * (f A + f B) := calc
    _ ≤ Matrix.frobNormOf ((Q * A * V) * (Q * D B * Q)) +
        Matrix.frobNormOf ((Q * D A * Q) * (V * B * Q)) := by
      unfold f
      rw [hprod]
      exact Matrix.frobNormOf_add_le _ _
    _ ≤ ‖Q * A * V‖ * f B + f A * ‖V * B * Q‖ :=
      add_le_add (Matrix.frobNormOf_mul_le_l2OpNorm_mul _ _)
        (Matrix.frobNormOf_mul_le_mul_l2OpNorm _ _)
    _ ≤ c * f B + f A * c :=
      add_le_add (mul_le_mul_of_nonneg_right ha (hf B)) (mul_le_mul_of_nonneg_left hb (hf A))
    _ = _ := by ring
  have hsq := pow_le_pow_left₀ (hf (A * B)) hh 2
  have hsum : (f A + f B) ^ 2 ≤ 2 * ((f A) ^ 2 + (f B) ^ 2) := by
    nlinarith [sq_nonneg (f A - f B)]
  have H₂ := mul_le_mul_of_nonneg_left hsum (sq_nonneg c)
  rw [mul_pow] at hsq
  simp only [gibbsKMS_re_eq_frobenius, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (thermalPartition_pos hH β).le
  change (f (A * B)) ^ 2 ≤ 2 * c ^ 2 * ((f A) ^ 2 + (f B) ^ 2)
  linarith only [hsq, H₂, show c ^ 2 * (2 * ((f A) ^ 2 + (f B) ^ 2)) =
    2 * c ^ 2 * ((f A) ^ 2 + (f B) ^ 2) by ring]

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Complex-time evolution of a frequency-limited observable

Imaginary-time parameters on the imaginary axis give unitary conjugation. The finite
frequency expansion and the maximum principle on the right half-plane bound growth off
that axis in terms of the largest absolute Bohr frequency of the observable.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix Set Filter Asymptotics Bornology
open scoped Matrix.Norms.L2Operator Topology

private theorem expSum_right {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Finset ι) (e : ι → ℝ) (a : ι → V) (Ω C : ℝ)
    (hs : ∀ i ∈ s, Ω < e i → a i = 0)
    (hb : ∀ t : ℝ, ‖∑ i ∈ s, Complex.exp (t * Complex.I * e i) • a i‖ ≤ C)
    (z : ℂ) (hz : 0 ≤ z.re) :
    ‖∑ i ∈ s, Complex.exp (z * e i) • a i‖ ≤ Real.exp (z.re * Ω) * C := by
  let f := fun w : ℂ ↦ ∑ i ∈ s, Complex.exp (w * ((e i : ℂ) - Ω)) • a i
  have hf (w : ℂ) : f w =
      Complex.exp (-(w * Ω)) • ∑ i ∈ s, Complex.exp (w * e i) • a i := by
    simp only [f, Finset.smul_sum, smul_smul, ← Complex.exp_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sub, neg_add_eq_sub]
  let M := ∑ i ∈ s, ‖a i‖
  have hm (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ M := calc
    _ ≤ ∑ i ∈ s, ‖Complex.exp (w * ((e i : ℂ) - Ω)) • a i‖ := norm_sum_le _ _
    _ ≤ M := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : Ω < e i
      · simp [hs i hi he]
      · rw [norm_smul, Complex.norm_exp]
        apply mul_le_of_le_one_left (norm_nonneg _)
        rw [Real.exp_le_one_iff]
        simpa using mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr (le_of_not_gt he))
  have hhol : Differentiable ℂ f := by dsimp [f]; fun_prop
  have hp : ‖f z‖ ≤ C := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hhol.diffContOnCl _ _ _ hz
    · refine ⟨1, by norm_num, 0, Asymptotics.IsBigO.of_bound M ?_⟩
      have hmem : ∀ᶠ w in cobounded ℂ ⊓ Filter.principal {w : ℂ | 0 < w.re}, 0 < w.re :=
        (Filter.eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right
      filter_upwards [hmem] with w hw
      simpa using hm w hw.le
    · refine ⟨M, ?_⟩
      change ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ M
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hm t ht
    · intro t
      rw [hf, norm_smul, Complex.norm_exp]
      simpa using hb t
  rw [hf, norm_smul, Complex.norm_exp] at hp
  have he : ((-(z * (Ω : ℂ))).re) = -(z.re * Ω) := by simp
  rw [he, Real.exp_neg] at hp
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp hp

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem complexTime_component (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (z : ℂ) (A : Matrix d d ℂ) :
    NormedSpace.exp (z • H) * bohrComponent H hH ω A * NormedSpace.exp (-(z • H)) =
      Complex.exp (z * ω) • bohrComponent H hH ω A := by
  let B := bohrComponent H hH ω A
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : H * B = ω • B + B * H :=
    sub_eq_iff_eq_add.mp (hamiltonian_commutator_bohrComponent H hH ω A)
  have h' : SemiconjBy B (algebraMap ℂ _ (z * ω) + z • H) (z • H) := by
    change B * _ = (z • H) * B
    rw [mul_add, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Matrix.mul_smul,
      Matrix.smul_mul, h, smul_add, ← Complex.coe_smul, smul_smul]
  have eh := h'.exp_right.eq.symm
  rw [NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left ..),
    ← NormedSpace.map_exp (algebraMap ℂ (Matrix d d ℂ)) (continuous_algebraMap ..),
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at eh
  change NormedSpace.exp (z • H) * B * NormedSpace.exp (-(z • H)) = _
  rw [eh, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, mul_one]

private theorem complexTime_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (z : ℂ)
    (A : Matrix d d ℂ) :
    NormedSpace.exp (z • H) * A * NormedSpace.exp (-(z • H)) =
      ∑ ω ∈ bohrFrequencies H hH, Complex.exp (z * ω) • bohrComponent H hH ω A := by
  conv_lhs => rw [← sum_bohrComponent H hH A]
  simp only [Finset.mul_sum, Finset.sum_mul, complexTime_component]

/-- Real-time Heisenberg evolution preserves the operator norm. -/
theorem complexTime_norm_imaginary (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ)
    (A : Matrix d d ℂ) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp (-(((t : ℂ) * Complex.I) • H))‖ = ‖A‖ := by
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : ((t : ℂ) * Complex.I) • H ∈ skewAdjoint (Matrix d d ℂ) :=
    hH.isSelfAdjoint.smul_mem_skewAdjoint (by
      change star ((t : ℂ) * Complex.I) = -_
      simp [mul_comm])
  rw [CStarRing.norm_mul_mem_unitary _ (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    ((skewAdjoint _).neg_mem hs)), CStarRing.norm_mem_unitary_mul _
      (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs)]

/-- An observable with Bohr frequencies of magnitude at most Ω grows by at most
`exp (|Re z| Ω)` times its operator norm under complex-time conjugation. -/
theorem complexTime_norm_le_of_band (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (A : Matrix d d ℂ) (Ω : ℝ) (hband : ∀ ω, Ω < |ω| → bohrComponent H hH ω A = 0) (z : ℂ) :
    ‖NormedSpace.exp (z • H) * A * NormedSpace.exp (-(z • H))‖ ≤
      Real.exp (|z.re| * Ω) * ‖A‖ := by
  let F := bohrFrequencies H hH
  let B := fun ω ↦ bohrComponent H hH ω A
  have hb (t : ℝ) : ‖∑ ω ∈ F, Complex.exp (t * Complex.I * ω) • B ω‖ ≤ ‖A‖ := by
    rw [← complexTime_sum H hH, complexTime_norm_imaginary H hH]
  rw [complexTime_sum H hH]
  by_cases hz : 0 ≤ z.re
  · rw [abs_of_nonneg hz]
    exact expSum_right F id B Ω ‖A‖
      (fun i _ hi ↦ hband i (hi.trans_le (le_abs_self i))) hb z hz
  · rw [abs_of_neg (lt_of_not_ge hz)]
    have hb' (t : ℝ) : ‖∑ ω ∈ F, Complex.exp (t * Complex.I * (-ω : ℝ)) • B ω‖ ≤ ‖A‖ := by
      simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using hb (-t)
    have hh := expSum_right F (fun ω ↦ -ω) B Ω ‖A‖
      (fun i _ hi ↦ hband i (hi.trans_le (neg_le_abs i))) hb' (-z)
      (by simpa using (le_of_not_ge hz))
    simpa only [Complex.ofReal_neg, neg_mul_neg, Complex.neg_re] using hh

end Papers.arxiv_2607_21798

end

namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
open scoped Matrix.Norms.L2Operator
theorem norm_siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) : ‖siteSpin a i‖ = 1 / 2 := by
  have hu : ‖sitePauli a i‖ = 1 := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · exact CStarRing.norm_coe_unitary (pauliSiteX i)
    · exact CStarRing.norm_coe_unitary (pauliSiteY i)
    · exact CStarRing.norm_coe_unitary (pauliSiteZ i)
  rw [siteSpin, norm_smul, hu]
  norm_num


end Papers.arxiv_2607_21798

namespace Papers.arxiv_2607_21798
open Matrix MFHeisGibbs DaviesMFHeis
private theorem bohr_as_public {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (ω : ℝ) (A : Matrix d d ℂ) :
    bohrComponent H hH ω A = bohrComp hH A ω := by
  rw [HeisenbergPort.bohrComponent_subtype]
  simp only [bohrComponent, sectorComponent, PaperLib.Matrix.eigenspaceProj_def]
  rfl


theorem bohrComponent_siteSpin_eq_zero (n : ℕ+) (a : Fin 3) (i : Fin (n : ℕ))
    (ω : ℝ) (hω : 1 < |ω|) :
    bohrComponent (workingHamiltonian n) (hamiltonians_isHermitian n).2 ω (siteSpin a i) = 0 := by
  have hc {H : Op n} (hH : H.IsHermitian) (e : H = Hn n) :
      bohrComponent H hH ω (siteSpin a i) = 0 := by
    subst H
    rw [bohr_as_public, ← HeisenbergPort.spinAt_eq_siteSpin]
    by_contra h
    exact (not_le_of_gt hω) (DaviesMFHeis.corollary_C_4 n n.property i a ω h)
  exact hc _ (HeisenbergPort.Hn_eq_workingHamiltonian n).symm
end Papers.arxiv_2607_21798

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Frequency addition in the commutator comparison

For a jump and an observable, splitting either one into Bohr components gives the
same total squared commutator norm. Splitting both resolves the common sum into
orthogonal pieces, grouping first by the jump frequency and then by the observable frequency.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix

variable {d : Type*} [Fintype d]

private abbrev bracket (A B : Matrix d d ℂ) := A * B - B * A

private theorem bracket_frequency (H A B : Matrix d d ℂ) (ω ν : ℝ)
    (hA : bracket H A = ω • A) (hB : bracket H B = ν • B) :
    bracket H (bracket A B) = (ω + ν) • bracket A B := by
  classical
  calc
    _ = bracket (bracket H A) B + bracket A (bracket H B) := by unfold bracket; noncomm_ring
    _ = _ := by
      rw [hA, hB]
      simp only [bracket, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, add_smul]

variable [DecidableEq d]

private theorem kms_pythagoras {ι : Type*} (s : Finset ι)
    (H : Matrix d d ℂ) (β : ℝ) (f : ι → Matrix d d ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gibbsKMS H β (f i) (f j) = 0) :
    gibbsKMS H β (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, gibbsKMS H β (f i) (f i) := by
  classical
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_eq_single i
  · intro j hj hji
    exact hf j hj i hi hji
  · exact fun h ↦ (h hi).elim

/-- The frequency interchange in Proposition E.3, for general jumps and observables. -/
theorem gibbsKMS_commutator_frequency_exchange (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (β : ℝ) (J X : Matrix d d ℂ) :
    let D := fun A B : Matrix d d ℂ ↦ A * B - B * A
    let C := bohrComponent H hH
    (∑ ν ∈ bohrFrequencies H hH, gibbsKMS H β (D J (C ν X)) (D J (C ν X))) =
      ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (D (C ω J) X) (D (C ω J) X) := by
  classical
  intro D C
  let F := bohrFrequencies H hH
  let B := fun ω ν ↦ D (C ω J) (C ν X)
  have hB (ω ν : ℝ) : bracket H (B ω ν) = (ω + ν) • B ω ν :=
    bracket_frequency _ _ _ _ _ (hamiltonian_commutator_bohrComponent ..)
      (hamiltonian_commutator_bohrComponent ..)
  have h₁ (ν) : D J (C ν X) = ∑ ω ∈ F, B ω ν := by
    conv_lhs => rw [← sum_bohrComponent H hH J]
    simp only [D, B, C, F, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have h₂ (ω) : D (C ω J) X = ∑ ν ∈ F, B ω ν := by
    conv_lhs => rw [← sum_bohrComponent H hH X]
    simp only [D, B, C, F, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [h₁, h₂]
  have hrow (ω) := kms_pythagoras F H β (B ω) fun i _ j _ hij ↦
    gibbsKMS_orthogonal_of_commutator H hH β (add_right_injective ω |>.ne hij) _ _
      (hB ω i) (hB ω j)
  have hcol (ν) := kms_pythagoras F H β (fun ω ↦ B ω ν) fun i _ j _ hij ↦
    gibbsKMS_orthogonal_of_commutator H hH β (add_left_injective ν |>.ne hij) _ _
      (hB i ν) (hB j ν)
  simp only [hrow, hcol]
  exact Finset.sum_comm

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Comparison of a swap jump with its endpoint spins

The squared norm of a physical swap commutator is bounded by the six KMS squares
at its two endpoints. The constant accounts for the three Cartesian axes and the
thermal conjugations of the endpoint spins.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The real squared KMS norm of a commutator, before applying a frequency filter. -/
noncomputable def kmsCommutatorSq {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (β : ℝ) (A X : Matrix d d ℂ) : ℝ :=
  (gibbsKMS H β (A * X - X * A) (A * X - X * A)).re

open scoped Matrix.Norms.Frobenius in
private theorem frob_sum_sq {d k : Type*} [Fintype d] [Fintype k] (A : k → Matrix d d ℂ) :
    Matrix.frobNormOf (∑ i, A i) ^ 2 ≤ Fintype.card k * ∑ i, Matrix.frobNormOf (A i) ^ 2 := by
  simp only [Matrix.frobNormOf_eq_frobenius_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖A i‖)))

private theorem kms_three {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ) (A : Fin 3 → Matrix d d ℂ) :
    (gibbsKMS H β ((2 : ℂ) • ∑ i, A i) ((2 : ℂ) • ∑ i, A i)).re ≤
      12 * ∑ i, (gibbsKMS H β (A i) (A i)).re := by
  let Q := thermalWeight H (β / 4)
  have h := frob_sum_sq (fun i ↦ Q * A i * Q)
  simp only [Fintype.card_fin] at h
  simp only [gibbsKMS_re_eq_frobenius, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.frobNormOf_smul, ← Finset.sum_div,
    ← mul_div_assoc, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
  apply div_le_div_of_nonneg_right _ (thermalPartition_pos hH β).le
  dsimp only [Q] at h
  rw [← Finset.mul_sum]
  push_cast at h
  linarith only [h]

private theorem modular_spin_bound (n : ℕ+) (i : Fin (n : ℕ)) (a : Fin 3) (t : ℝ) :
    let H := workingHamiltonian n
    ‖NormedSpace.exp (t • H) * siteSpin a i * NormedSpace.exp ((-t) • H)‖ ≤ Real.exp |t| := by
  intro H
  have h := complexTime_norm_le_of_band H (hamiltonians_isHermitian n).2 (siteSpin a i) 1
    (bohrComponent_siteSpin_eq_zero n a i) (t : ℂ)
  simp only [Complex.coe_smul, ← neg_smul, Complex.ofReal_re, mul_one, norm_siteSpin] at h
  exact h.trans (mul_le_of_le_one_right (Real.exp_pos _).le (by norm_num))

/-- The per-edge, unfiltered KMS comparison from the proof of Proposition E.3. -/
theorem swapJump_commutator_bound (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (i j : Fin (n : ℕ))
    (hij : i ≠ j) (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    let N := fun A ↦ kmsCommutatorSq (workingHamiltonian n) β A X
    N (swapJump i j) ≤ 24 * Real.exp (β / 2) * ∑ a, (N (siteSpin a i) + N (siteSpin a j)) := by
  intro N
  let H := workingHamiltonian n
  let D := fun A : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ ↦ A * X - X * A
  let B := fun a ↦ siteSpin a i * siteSpin a j
  have hsplit : D (swapJump i j) = (2 : ℂ) • ∑ a, D (B a) := by
    rw [swapJump_eq_spin i j hij]
    simp [D, B, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, smul_sub]
  have h₁ : N (swapJump i j) ≤ 12 * ∑ a, N (B a) := by
    change (gibbsKMS H β (D (swapJump i j)) (D (swapJump i j))).re ≤ _
    rw [hsplit]
    exact kms_three H (hamiltonians_isHermitian n).2 β (fun a ↦ D (B a))
  have h₀ : 0 ≤ β / 4 := by positivity
  have h₂ (a : Fin 3) : N (B a) ≤ 2 * Real.exp (β / 4) ^ 2 *
      (N (siteSpin a i) + N (siteSpin a j)) := by
    apply product_commutator_kms_bound (hamiltonians_isHermitian n).2
    · simpa only [neg_neg, abs_neg, abs_of_nonneg h₀] using modular_spin_bound n i a (-(β / 4))
    · simpa only [abs_of_nonneg h₀] using modular_spin_bound n j a (β / 4)
  have hex : Real.exp (β / 4) ^ 2 = Real.exp (β / 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine h₁.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h₂ a)
    (by norm_num : (0 : ℝ) ≤ 12)).trans_eq ?_)
  rw [← Finset.mul_sum, hex]
  ring

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Dissipation comparison for a regular graph

Each undirected edge is listed once, in either orientation. Regularity counts the
number of edge endpoints at each vertex. The swap commutes with the Hamiltonian,
while the local spins have Bohr frequencies of absolute value at most one.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix

private theorem regular_edge_sum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (u v : E → V) (d : ℕ) (hdeg : ∀ i,
      (Finset.univ.filter (fun e ↦ u e = i)).card +
      (Finset.univ.filter (fun e ↦ v e = i)).card = d) (f : V → ℝ) :
    ∑ e, (f (u e) + f (v e)) = d * ∑ i, f i := by
  classical
  have h (p : E → V) :
      ∑ e, f (p e) = ∑ i, (Finset.univ.filter (fun e ↦ p e = i)).card * f i := by
    calc
      _ = ∑ e, ∑ i, if p e = i then f i else 0 := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp
  rw [Finset.sum_add_distrib, h u, h v, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, ← Nat.cast_add, hdeg]

private theorem commutator_exchange_re {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ) (J X : Matrix d d ℂ) :
    (∑ ν ∈ bohrFrequencies H hH, kmsCommutatorSq H β J (bohrComponent H hH ν X)) =
      ∑ ω ∈ bohrFrequencies H hH, kmsCommutatorSq H β (bohrComponent H hH ω J) X := by
  simpa only [Complex.re_sum, kmsCommutatorSq] using
    congrArg Complex.re (gibbsKMS_commutator_frequency_exchange H hH β J X)

private theorem swap_weighted_eq (n : ℕ+) (β : ℝ) (i j : Fin (n : ℕ))
    (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    let H := workingHamiltonian n
    let hH := (hamiltonians_isHermitian n).2
    let C := bohrComponent H hH
    let N := kmsCommutatorSq H β
    (∑ ω ∈ bohrFrequencies H hH, Real.exp (-β * |ω| / 2) * N (C ω (swapJump i j)) X) =
      ∑ ν ∈ bohrFrequencies H hH, N (swapJump i j) (C ν X) := by
  intro H hH C N
  rw [commutator_exchange_re]
  apply Finset.sum_congr rfl
  intro ω _
  change Real.exp (-β * |ω| / 2) * N (C ω (swapJump i j)) X = N (C ω (swapJump i j)) X
  by_cases h : ω = 0
  · simp [h]
  · have he : C ω (swapJump i j) = 0 := by
      exact (commuting_bohr_eq H hH _ (workingHamiltonian_commute_swapJump n i j) ω).trans
        (if_neg h)
    simp [he, N, kmsCommutatorSq, gibbsKMS]

private theorem local_weighted_le (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3) (i : Fin (n : ℕ))
    (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    let H := workingHamiltonian n
    let hH := (hamiltonians_isHermitian n).2
    let C := bohrComponent H hH
    let N := kmsCommutatorSq H β
    (∑ ν ∈ bohrFrequencies H hH, N (siteSpin a i) (C ν X)) ≤
      Real.exp (β / 2) * ∑ ω ∈ bohrFrequencies H hH,
        Real.exp (-β * |ω| / 2) * N (C ω (siteSpin a i)) X := by
  intro H hH C N
  rw [commutator_exchange_re, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  change N (C ω (siteSpin a i)) X ≤
    Real.exp (β / 2) * (Real.exp (-β * |ω| / 2) * N (C ω (siteSpin a i)) X)
  by_cases hw : 1 < |ω|
  · have he : C ω (siteSpin a i) = 0 := bohrComponent_siteSpin_eq_zero n a i ω hw
    simp [he, N, kmsCommutatorSq, gibbsKMS]
  · rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (gibbsKMS_self_nonneg hH _ _)
    apply Real.one_le_exp_iff.mpr
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr (le_of_not_gt hw))]

/-- Proposition 3.8 / E.3 with explicit universal constants. The endpoints of each
edge are counted once each, so its arbitrary orientation does not affect the estimate. -/
theorem swapDavies_energy_le {E : Type*} [Fintype E] (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (u v : E → Fin (n : ℕ)) (huv : ∀ e, u e ≠ v e) (d : ℕ) (hdeg : ∀ i,
      (Finset.univ.filter (fun e ↦ u e = i)).card +
      (Finset.univ.filter (fun e ↦ v e = i)).card = d)
    (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    let H := workingHamiltonian n
    let hH := (hamiltonians_isHermitian n).2
    (gibbsKMS H β X (-hamiltonianDavies H hH (fun e ↦ swapJump (u e) (v e)) β X)).re ≤
      24 * d * Real.exp β * (gibbsKMS H β X (-workingDavies n β X)).re := by
  intro H hH
  let F := bohrFrequencies H hH
  let C := bohrComponent H hH
  let N := kmsCommutatorSq H β
  let w := fun ω : ℝ ↦ Real.exp (-β * |ω| / 2)
  let f := fun a i ν ↦ N (siteSpin a i) (C ν X)
  let g := fun a i ω ↦ w ω * N (C ω (siteSpin a i)) X
  have h₁ : (∑ ω ∈ F, ∑ e, w ω * N (C ω (swapJump (u e) (v e))) X) =
      ∑ ν ∈ F, ∑ e, N (swapJump (u e) (v e)) (C ν X) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := F) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun e _ ↦ swap_weighted_eq n β _ _ X
  have h₂ (ν : ℝ) : (∑ e, N (swapJump (u e) (v e)) (C ν X)) ≤
      24 * Real.exp (β / 2) * (d * ∑ i, ∑ a, f a i ν) := calc
    _ ≤ ∑ e, 24 * Real.exp (β / 2) * ∑ a, (f a (u e) ν + f a (v e) ν) :=
      Finset.sum_le_sum fun e _ ↦ swapJump_commutator_bound n hβ _ _ (huv e) _
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Finset.sum_add_distrib] using regular_edge_sum u v d hdeg (fun i ↦ ∑ a, f a i ν)
  have h₃ : (∑ ν ∈ F, ∑ i, ∑ a, f a i ν) ≤
      Real.exp (β / 2) * ∑ ω ∈ F, ∑ i, ∑ a, g a i ω := by
    have hx (q : Fin 3 → Fin (n : ℕ) → ℝ → ℝ) :
        (∑ ω ∈ F, ∑ i, ∑ a, q a i ω) = ∑ i, ∑ a, ∑ ω ∈ F, q a i ω := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hx, hx, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ local_weighted_le n hβ a i X
  have hs := Finset.sum_le_sum fun ν (_ : ν ∈ F) ↦ h₂ ν
  simp only [← Finset.mul_sum] at hs
  let K := 24 * Real.exp (β / 2) * (d : ℝ)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have h₄ := (h₁.le.trans hs).trans
    (show 24 * Real.exp (β / 2) * (d * ∑ ν ∈ F, ∑ i, ∑ a, f a i ν) ≤
        K * (Real.exp (β / 2) * ∑ ω ∈ F, ∑ i, ∑ a, g a i ω) by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ hk)
  have he : Real.exp (β / 2) * Real.exp (β / 2) = Real.exp β := by
    rw [← Real.exp_add, add_halves]
  have h₅ : K * (Real.exp (β / 2) * ∑ ω ∈ F, ∑ i, ∑ a, g a i ω) =
      24 * d * Real.exp β * ∑ ω ∈ F, ∑ i, ∑ a, g a i ω := by
    rw [← he]
    dsimp [K]
    ring
  rw [workingDavies, daviesLinearMap_apply,
    daviesEnergy_eq H hH _ (Equiv.refl E) (fun e ↦ (swapJump_isHermitian _ _).eq.symm) hβ X,
    daviesEnergy_eq H hH _ (Equiv.refl _) (fun k ↦ (siteSpin_isHermitian k.1 k.2).eq.symm) hβ X]
  simp only [Fintype.sum_prod_type]
  have ht (ω : ℝ) : (∑ a, ∑ i, g a i ω) = ∑ i, ∑ a, g a i ω := Finset.sum_comm
  change 1 / 2 * (∑ ω ∈ F, ∑ e, w ω * N (C ω (swapJump (u e) (v e))) X) ≤
    24 * d * Real.exp β * (1 / 2 * ∑ ω ∈ F, ∑ a, ∑ i, g a i ω)
  simp only [ht]
  linarith only [h₄.trans_eq h₅]

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The physical transposition generator of a graph

There is one Hermitian swap jump per unordered edge. It commutes with the
Hamiltonian, so only its zero-frequency component survives. This identifies the
actual generator with the sum of permutation conjugations minus the identity.
-/

section

private theorem sym2_of_out {α : Type*} (e : Sym2 α) : Sym2.mk e.out.1 e.out.2 = e :=
  Quot.out_eq e

namespace Papers.arxiv_2607_21798

open Matrix ProbabilityTheory

/-- The order of the chosen endpoints of an edge is immaterial to the transposition. -/
private theorem edge_swap {n : ℕ} (e : Sym2 (Fin n)) :
    Equiv.swap e.out.1 e.out.2 = sym2Swap e := by
  rw [← sym2Swap_mk, sym2_of_out]

private theorem edge_ne {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    e.val.out.1 ≠ e.val.out.2 := by
  have h := G.not_isDiag_of_mem_edgeSet e.property
  rw [← sym2_of_out e.val, Sym2.mk_isDiag_iff] at h
  exact h

/-- The physical Davies generator for the unweighted edge swaps of a simple graph. -/
noncomputable def graphSwapDavies (n : ℕ+) (G : SimpleGraph (Fin (n : ℕ)))
    [DecidableRel G.Adj] (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun e : G.edgeSet ↦ swapJump e.val.out.1 e.val.out.2) β

/-- For all temperatures the swap Davies generator agrees with the group walk on edges. -/
theorem graphSwapDavies_apply (n : ℕ+) (G : SimpleGraph (Fin (n : ℕ))) [DecidableRel G.Adj]
    (β : ℝ) (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    graphSwapDavies n G β X = ∑ e : G.edgeSet, (permutationAction n (sym2Swap e.val) X - X) := by
  classical
  let H := workingHamiltonian n
  let hH := (hamiltonians_isHermitian n).2
  let J := fun e : G.edgeSet ↦ swapJump e.val.out.1 e.val.out.2
  have hb (ω : ℝ) (e : G.edgeSet) : bohrComponent H hH ω (J e) = if ω = 0 then J e else 0 :=
    commuting_bohr_eq _ _ _ (workingHamiltonian_commute_swapJump n _ _) _
  rw [graphSwapDavies, daviesLinearMap_apply]
  change (∑ ω ∈ bohrFrequencies H hH, ((min 1 (Real.exp (-β * ω))) : ℝ) • ∑ e : G.edgeSet,
    let B := bohrComponent H hH ω (J e)
    Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))) = _
  rw [Finset.sum_eq_single 0]
  · simp only [hb, ite_true, mul_zero, Real.exp_zero, min_self, one_smul]
    apply Finset.sum_congr rfl
    intro e _
    let U := sitePermutationUnitary (Equiv.swap e.val.out.1 e.val.out.2)
    have hh : (J e)ᴴ = J e := (swapJump_isHermitian _ _).eq
    have hu : (J e)ᴴ * J e = 1 := U.property.1
    rw [hu, one_mul, mul_one, hh, ← edge_swap]
    change J e * X * J e - _ = U.val * X * (J e)ᴴ - X
    rw [hh]
    change J e * X * J e - (1 / 2 : ℂ) • (X + X) = J e * X * J e - X
    congr 1
    module
  · intro ω _ hω
    simp [hb, hω]
  · exact fun h ↦ (h (zero_mem_bohr H hH)).elim

private theorem count_endpoints {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    (Finset.univ.filter (fun e : G.edgeSet ↦ e.val.out.1 = i)).card +
      (Finset.univ.filter (fun e : G.edgeSet ↦ e.val.out.2 = i)).card = G.degree i := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun e : G.edgeSet ↦ e.val.out.1 = i))
      (Finset.univ.filter (fun e : G.edgeSet ↦ e.val.out.2 = i)) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ edge_ne G e ?_
    exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
  rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_or, ← G.card_incidenceFinset_eq_degree]
  have hm (e : Sym2 (Fin n)) : (e.out.1 = i ∨ e.out.2 = i) ↔ i ∈ e := by
    calc
      _ ↔ i ∈ Sym2.mk e.out.1 e.out.2 := by rw [Sym2.mem_iff]; tauto
      _ ↔ _ := by rw [sym2_of_out]
  refine Finset.card_bij (fun e _ ↦ e.val) ?_ (fun _ _ _ _ he ↦ Subtype.ext he) ?_
  · intro e he
    exact (G.mem_incidenceFinset (v := i) _).mpr ⟨e.property, (hm _).mp (Finset.mem_filter.mp he).2⟩
  · intro e he
    obtain ⟨heg, hi⟩ := (G.mem_incidenceFinset (v := i) _).mp he
    exact ⟨⟨e, heg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm _).mpr hi⟩, rfl⟩

/-- Proposition 3.8 formulated directly with a finite simple regular graph. -/
theorem graphSwap_energy_upper (n : ℕ+) (G : SimpleGraph (Fin (n : ℕ))) [DecidableRel G.Adj]
    (d : ℕ) (hd : G.IsRegularOfDegree d) {β : ℝ} (hβ : 0 ≤ β)
    (X : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ) :
    let H := workingHamiltonian n
    (gibbsKMS H β X (-graphSwapDavies n G β X)).re ≤
      24 * d * Real.exp β * (gibbsKMS H β X (-workingDavies n β X)).re := by
  dsimp only
  rw [graphSwapDavies, daviesLinearMap_apply]
  exact swapDavies_energy_le n hβ (fun e : G.edgeSet ↦ e.val.out.1) (fun e ↦ e.val.out.2)
    (edge_ne G) d (fun i ↦ (count_endpoints G i).trans (hd i)) X

end Papers.arxiv_2607_21798

end

namespace DaviesPort.Permutation
open Matrix MFHeisGibbs DaviesMFHeis ProbabilityTheory
variable {n : ℕ}
private abbrev Bits (n : ℕ) := Fin n → Bool

theorem permU_mul_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Bits n) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp

theorem mul_permU_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Bits n) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU, h]
  · simp


/-- Sum a symmetric-square function once per edge, using the mission's ordered endpoints. -/
theorem edge_sum {M : Type*} [AddCommMonoid M] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Sym2 (Fin n) → M) :
    (∑ e : Sym2 (Fin n), if e ∈ G.edgeSet then f e else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f s(i,j) else 0 := by
  classical
  let g (p : Fin n × Fin n) := if s(p.1,p.2) ∈ G.edgeSet then f s(p.1,p.2) else 0
  have he : (∑ e : Sym2 (Fin n), if e ∈ G.edgeSet then f e else 0) =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, g p.val := by
    apply Fintype.sum_equiv Sym2.sortEquiv
    intro e
    change (if e ∈ G.edgeSet then f e else 0) =
      (if Sym2.sortEquiv.symm (Sym2.sortEquiv e) ∈ G.edgeSet
        then f (Sym2.sortEquiv.symm (Sym2.sortEquiv e)) else 0)
    simp
  rw [he, ← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2))
    (by simp) g]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  by_cases ha : G.Adj i j
  · have hij := G.ne_of_adj ha
    simp [ha, lt_iff_le_and_ne, hij]
  · simp [ha]


end DaviesPort.Permutation

section

/- Released under the Apache 2.0 license. -/

/-! # The graph SWAP comparison in the mission's physical coordinates

The mission sums over the ordered representative of each undirected edge.
The Davies generator sums over the edges themselves. Transpositions induce
the same conjugation on spin configurations in both conventions. -/

namespace DaviesMissionPort
open Matrix DaviesMFHeis MFHeisGibbs Papers.arxiv_2607_21798 ProbabilityTheory
open DaviesPort.Permutation

theorem LSn_eq_graphSwapDavies (n : ℕ+) (G : SimpleGraph (Fin (n : ℕ)))
    [DecidableRel G.Adj] (β : ℝ) (X : Op n) : LSn G X = graphSwapDavies n G β X := by
  classical
  let f (e : Sym2 (Fin (n : ℕ))) := permutationAction n (sym2Swap e) X - X
  rw [graphSwapDavies_apply]
  change LSn G X = ∑ e : G.edgeSet, f e.val
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ G.edgeSet)) (by simp) f, Finset.sum_filter, edge_sum]
  simp only [LSn, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply, f, sym2Swap_mk]
    apply congrArg (· - X)
    ext x y
    rw [swapOp, permU_mul_apply, mul_permU_apply, Equiv.symm_swap]
    exact (sitePermutation_conj_apply (Equiv.swap i j) X x y).symm
  · rfl

private theorem swap_energy_le (n : ℕ+) (G : SimpleGraph (Fin (n : ℕ))) [DecidableRel G.Adj]
    (d : ℕ) (hreg : G.IsRegularOfDegree d) {β : ℝ} (hβ : 0 ≤ β) (X : Op n) :
    dirichlet β (LSn G) X ≤ 24 * d * Real.exp β * dirichlet β (Lloc β n) X := by
  simp only [dirichlet, kmsInner_eq_gibbsKMS, LSn_eq_graphSwapDavies n G β,
    HeisenbergPort.Lloc_eq_workingDavies, HeisenbergPort.Hn_eq_workingHamiltonian n]
  exact graphSwap_energy_upper n G d hreg hβ X

/-- Proposition E.3 with the absolute constants 24 and 1. -/
theorem proposition_E_3 :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        ∀ O : Op n, dirichlet β (LSn G) O ≤
          c₁ * d * Real.exp (c₂ * β) * dirichlet β (Lloc β n) O := by
  refine ⟨24, by norm_num, 1, by norm_num, ?_⟩
  intro β hβ n hn d G inst hreg X
  rw [one_mul]
  exact @swap_energy_le ⟨n, by omega⟩ G inst d hreg β hβ X


end DaviesMissionPort

end

open MFHeisGibbs DaviesMFHeis

theorem solution :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        ∀ O : Op n, dirichlet β (LSn G) O ≤
          c₁ * d * Real.exp (c₂ * β) * dirichlet β (Lloc β n) O := DaviesMissionPort.proposition_E_3
