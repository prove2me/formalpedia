-- Prove2me | solution 1 for DaviesMFHeis.theorem_3_14
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:28:13.0782+00:00
-- url     : https://prove2.me/submissions/075b6cda-037e-4b48-b792-0a7c90fb001c

import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4
import Theorems.hex_a2.hex_15.Thm_DaviesMFHeis_proposition_3_19
import Theorems.hex_27.hex_c0.Thm_DaviesMFHeis_proposition_3_20
/- Physical spectral-gap proof of arXiv:2607.21798 (Formal Papers, PaperLib and Tau Ceti, Apache 2.0). The mission model supplies the physical definitions. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

noncomputable section
set_option maxHeartbeats 3200000

/-! variational.KMS -/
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

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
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

/-! GeneratorCoordinates -/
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

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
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

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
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
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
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

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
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
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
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
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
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

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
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

private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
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

private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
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

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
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
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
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
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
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
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end

/-! variational.PhysicalEnergy -/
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

/-- The mission's Bohr generator is the formal-papers Davies linear map for every jump family. -/
theorem missionDavies_eq {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (J : k → Matrix d d ℂ) (β : ℝ) :
    daviesGen hH (metropolis β) J = daviesLinearMap H hH J β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

private theorem spinAt_adjoint (n : ℕ) (i : Fin n × Fin 3) :
    spinAt i.1 i.2 = (spinAt i.1 i.2)ᴴ := by
  have h := (pauliAt_isHermitian i.1 i.2).smul
    (show IsSelfAdjoint (1 / 2 : ℂ) by simp [IsSelfAdjoint])
  have hspin : spinAt i.1 i.2 = (1 / 2 : ℂ) • pauliAt i.1 i.2 := by
    ext x y
    simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hspin]
  exact h.eq.symm

/-- Detailed balance of the actual mission generator at every nonnegative inverse temperature. -/
theorem Lloc_kms_symmetric (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (X Y : Op n) :
    kmsInner β (-(Lloc β n X)) Y = kmsInner β X (-(Lloc β n Y)) := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact (daviesKMS_symmetric (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ X Y).symm

/-- A stationary observable commutes with every physical jump, since its
Dirichlet energy is zero. -/
theorem spinAt_commutes_stationary {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Op n) (hA : Lloc β n A = 0) (i : Fin n) (a : Fin 3) :
    Commute (spinAt i a) A := by
  let J := fun k : Fin n × Fin 3 ↦ spinAt k.1 k.2
  simp only [Lloc, missionDavies_eq, daviesLinearMap_apply] at hA
  exact commute_jump_of_davies_eq_zero (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ A hA (i, a)

/-- Energy comparison for any observable commuting with the concrete Hamiltonian. -/
theorem physical_energy_le_local {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (X : Op n)
    (hX : Commute (Hn n) X) :
    dirichlet β (Lloc β n) X ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × Fin 3, let C := spinAt i.1 i.2 * X - X * spinAt i.1 i.2
        (kmsInner β C C).re := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [dirichlet, kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact daviesEnergy_le_of_commute (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ hX

end DaviesMissionPort
end

namespace DaviesMissionPort
open DaviesMFHeis MFHeisGibbs Matrix
open scoped InnerProductSpace

theorem kmsNormSq_strict {n : ℕ} (β : ℝ) {X : Op n} (hX : X ≠ 0) : 0 < kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hX

/-- A Dirichlet lower bound controls every eigenvalue in the subspace.
The empty subspace contributes the top element to the infimum. -/
theorem lower_minSpec_of_form {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Submodule ℂ (Op n)) {c : ℝ}
    (bound : ∀ X ∈ V, X ≠ 0 → c * kmsNormSq β X ≤ dirichlet β L X) :
    (c : EReal) ≤ minSpecOn L V := by
  apply le_sInf
  rintro _ ⟨z, ⟨X, hx, hn, hz⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have him : (kmsInner β X X).im = 0 := inner_self_im (𝕜 := ℂ) X
  have he : dirichlet β L X = -z.re * kmsNormSq β X := by
    unfold dirichlet
    rw [hz, ← neg_smul]
    change (⟪X, (-z) • X⟫_ℂ).re = _
    rw [inner_smul_right]
    change ((-z) * kmsInner β X X).re = _
    simp [Complex.mul_re, him, kmsNormSq]
  exact (le_of_mul_le_mul_right (he ▸ bound X hx hn) (kmsNormSq_strict β hn))

end DaviesMissionPort

open DaviesMFHeis MFHeisGibbs DaviesMissionPort
open scoped InnerProductSpace

/-- The minimum spectrum on an invariant sector is a lower bound for
the Dirichlet quotient of each nonzero observable in that sector. -/
private theorem sector_rayleigh {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : Submodule ℂ (Op n)) (hU : ∀ X ∈ U, Lloc β n X ∈ U)
    {a : ℝ} (ha : (a : EReal) ≤ minSpecOn (Lloc β n) U)
    {X : Op n} (hX : X ∈ U) (hne : X ≠ 0) :
    a ≤ dirichlet β (Lloc β n) X / kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  let T := -(Lloc β n)
  have hs : T.IsSymmetric := Lloc_kms_symmetric n hβ
  have hinv : ∀ ⦃Y : Op n⦄, Y ∈ U → T Y ∈ U := fun {Y} hy ↦ U.neg_mem (hU Y hy)
  let S := T.restrict hinv
  have hS : S.IsSymmetric := hs.restrict_invariant hinv
  let x : U := ⟨X, hX⟩
  have hx : x ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  let : Nontrivial U := ⟨⟨x, 0, hx⟩⟩
  let q (u : {y : U // y ≠ 0}) := (inner ℂ (S u.val) u.val).re / ‖u.val‖ ^ 2
  let r := ⨅ u, q u
  let A := hS.toSelfAdjoint.val
  have hq (y : {y : U // y ≠ 0}) : -‖A‖ ≤ q y := (abs_le.mp (A.rayleighQuotient_le_norm y)).1
  have hb : r ≤ q ⟨x,hx⟩ := ciInf_le (f := q) ⟨-‖A‖, by rintro _ ⟨z,rfl⟩; exact hq z⟩ _
  have hev : Module.End.HasEigenvalue S (r : ℂ) := hS.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v,hv,hvne⟩ := hev.exists_hasEigenvector
  have he : T v = (r : ℂ) • (v : Op n) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have hmem : -(r : ℂ) ∈ eigsOn (Lloc β n) U := by
    refine ⟨v,v.property,fun h ↦ hvne (Subtype.ext h),?_⟩
    simpa [T] using congrArg Neg.neg he
  have har : (a : EReal) ≤ ((-(-(r : ℂ)).re : ℝ) : EReal) := ha.trans (sInf_le ⟨_, hmem, rfl⟩)
  have hle : a ≤ r := EReal.coe_le_coe_iff.mp (by simpa using har)
  have h := hle.trans hb
  change a ≤ (inner ℂ (T X) X).re / ‖X‖ ^ 2 at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  exact (show a ≤ (kmsInner β (-(Lloc β n X)) X).re / kmsNormSq β X from h) |>.trans_eq
    (by rw [Lloc_kms_symmetric n hβ]; rfl)

theorem solution :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → β < 2 → ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ O ∈ Asec n ℓ, O ≠ 0 → c * (2 - β) ≤ dirichlet β (Lloc β n) O / kmsNormSq β O := by
  obtain ⟨c,hc,one⟩ := proposition_3_20
  refine ⟨c,hc,?_⟩
  intro β hb hot n hn l hl X hX hnX
  have h1 := lower_minSpec_of_form β (Lloc β n) (Asec n 1)
    (fun Y hY _ ↦ one β hb hot n hn Y hY)
  exact sector_rayleigh hb _ ((observation_3_4 β hb n hn).1 l)
    (h1.trans (proposition_3_19 β hb n hn 1 l le_rfl hl)) hX hnX
