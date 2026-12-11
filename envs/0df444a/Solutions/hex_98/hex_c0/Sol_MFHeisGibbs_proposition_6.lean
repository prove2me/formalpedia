-- Prove2me | solution 1 for MFHeisGibbs.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:14:07.678835+00:00
-- url     : https://prove2.me/submissions/0412b261-6a50-4b0f-8b4f-6f718a594f33

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Mathlib
noncomputable section
set_option maxHeartbeats 2400000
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
namespace Papers.arxiv_2607_21798
section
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
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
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
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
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
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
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
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith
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
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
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
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)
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
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ
private def Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (X - Y) Z = Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X Z - Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R Y Z := by
  simp only [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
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
private def Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
private theorem Papers_arxiv_2607_21798_DaviesDivergence_trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y) +
      (rate β (-ω) : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm B Y) := by
  rw [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_sub_left, Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_left _ _ _ _ _ hl,
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl
private theorem Papers_arxiv_2607_21798_DaviesDivergence_trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y) + Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Bᴴ Y) =
      -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y + Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm, Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
variable {ι a : Type*} [Fintype ι] [Fintype a]
private theorem Papers_arxiv_2607_21798_DaviesDivergence_sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]
private theorem Papers_arxiv_2607_21798_DaviesDivergence_weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [Papers_arxiv_2607_21798_DaviesDivergence_trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [Papers_arxiv_2607_21798_DaviesDivergence_sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, Papers_arxiv_2607_21798_DaviesDivergence_trace_forward_add_reverse]
  simp only [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring
variable [DecidableEq d]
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
  have h := Papers_arxiv_2607_21798_DaviesDivergence_weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  ring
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
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]
end Papers.arxiv_2607_21798
end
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
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent ..
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]
private theorem zero_sector_orthogonal {n : ℕ} (β : ℝ) {w : ℝ} (hw : w ≠ 0)
    {X Y : Op n} (hx : X ∈ commH n) (hy : AtFrequency w Y) : kmsInner β X Y = 0 := by
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  rw [kmsInner_eq_gibbsKMS]
  exact gibbsKMS_orthogonal_of_commutator _ (Hn_isHermitian n) _ hw.symm _ _ hz hy
theorem offdiagonal_gain_loss {n : ℕ} {w v : ℝ} (β : ℝ) {A B X : Op n}
    (ha : Hn n * A - A * Hn n = w • A)
    (hb : Hn n * B - B * Hn n = v • B)
    (hx : X ∈ commH n) (hne : w ≠ v) :
    kmsInner β X (Aᴴ * X * B) = 0 ∧
    kmsInner β X (Aᴴ * B * X) = 0 ∧ kmsInner β X (X * (Aᴴ * B)) = 0 := by
  have hA := AtFrequency.adj (show AtFrequency w A from ha)
  have hB : AtFrequency v B := hb
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  refine ⟨zero_sector_orthogonal β (show -w + 0 + v ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hz).mul hB), ?_, ?_⟩
  · exact zero_sector_orthogonal β (show -w + v + 0 ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hB).mul hz)
  · exact zero_sector_orthogonal β (show 0 + (-w + v) ≠ 0 by intro e; apply hne; linarith) hx (hz.mul (hA.mul hB))
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexConjugate
namespace PhaseDiagram
noncomputable def coherentTest {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]
noncomputable def pairTerm {n : ℕ} (β : ℝ) (X A B : Op n) : ℂ :=
  coherentTest β X (Aᴴ * X * B) - (1/2 : ℂ) * (coherentTest β X (Aᴴ * B * X) + coherentTest β X (X * (Aᴴ * B)))
noncomputable def transitionTest {n : ℕ} (β : ℝ) (X : Op n) :
    Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun T := coherentTest β X (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  map_add' T U := by
    rw [← map_add]
    congr 1
    simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    rw [← map_smul]
    congr 1
    simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      RingHom.id_apply, smul_comm c]
theorem transition_single {n : ℕ} (β : ℝ) (X A : Op n) :
    transitionTest β X (sandwich A) = pairTerm β X A A := by
  change coherentTest β X (_ - _ • (_ + _)) = _
  simp [sandwich, conjMap, pairTerm, mul_assoc, mul_add]
end PhaseDiagram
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
private theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring
private theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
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
theorem lindbladLinear_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich A) = dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, mul_assoc]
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
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))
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
theorem fTilde_rate (f : ℝ → ℂ) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (-β*w/2) = ‖f (β*w)‖ ^ 2 := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  rw [mul_right_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  rw [show β*w/4 + β*w/4 + -β*w/2 = 0 by ring, Real.exp_zero, one_mul]
theorem fTilde_rate_reverse {f : ℝ → ℂ} (hf : KMSRel f) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (β*w/2) = ‖f (β*(-w))‖ ^ 2 := by
  rw [fTilde_norm_reflect hf (β*w), ← mul_neg]
  simpa only [mul_neg, neg_mul, neg_neg] using fTilde_rate f β (-w)
end MFHeisGibbs
end
section
section
namespace PhaseDiagram.Weighted
open Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev phase_WeightedDivergence_Mat (d : Type*) := Matrix d d ℂ
private def phase_WeightedDivergence_sandwichTrace (R X Y : phase_WeightedDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem phase_WeightedDivergence_sandwichTrace_sub_left (R X Y Z : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R (X - Y) Z = phase_WeightedDivergence_sandwichTrace R X Z - phase_WeightedDivergence_sandwichTrace R Y Z := by
  simp only [phase_WeightedDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem phase_WeightedDivergence_sandwichTrace_left (R B X Y : phase_WeightedDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    phase_WeightedDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem phase_WeightedDivergence_sandwichTrace_right (R B X Y : phase_WeightedDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    phase_WeightedDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]
private def phase_WeightedDivergence_forwardTerm (B Y : phase_WeightedDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def phase_WeightedDivergence_reverseTerm (B Y : phase_WeightedDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
private theorem phase_WeightedDivergence_trace_adjoint_pair (R B X Y : phase_WeightedDivergence_Mat d) {β ω : ℝ} (w evenW : ℝ → ℝ)
    (hf : evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenW ω : ℂ) * phase_WeightedDivergence_sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) +
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm B Y) := by
  rw [phase_WeightedDivergence_sandwichTrace_sub_left, phase_WeightedDivergence_sandwichTrace_left _ _ _ _ _ hl,
    phase_WeightedDivergence_sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hf, hb]
  unfold phase_WeightedDivergence_forwardTerm phase_WeightedDivergence_reverseTerm phase_WeightedDivergence_sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl
private theorem phase_WeightedDivergence_trace_forward_add_reverse (R B X Y : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) + phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm Bᴴ Y) =
      -2 * phase_WeightedDivergence_sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : phase_WeightedDivergence_forwardTerm B Y + phase_WeightedDivergence_reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [phase_WeightedDivergence_forwardTerm, phase_WeightedDivergence_reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold phase_WeightedDivergence_sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
variable {ι a : Type*} [Fintype ι] [Fintype a]
private theorem phase_WeightedDivergence_sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) (w : ℝ → ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]
private theorem phase_WeightedDivergence_weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenW ω : ℂ) *
      phase_WeightedDivergence_sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * phase_WeightedDivergence_sandwichTrace R X (∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [phase_WeightedDivergence_trace_adjoint_pair R _ X Y w evenW (hf _) (hb _) (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [phase_WeightedDivergence_sum_reversed_terms E B q hq R X Y w, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, phase_WeightedDivergence_trace_forward_add_reverse]
  simp only [phase_WeightedDivergence_sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring
variable [DecidableEq d]
theorem gibbsKMS_weighted_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω)) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-(∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k - (1 / 2 : ℂ) •
          ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k))))) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (evenW ω : ℂ) *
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
  have h := phase_WeightedDivergence_weighted_commutator_sum E B q hq R X Y w evenW hf hb hl hr
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenW ω : ℂ) * (phase_WeightedDivergence_sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold phase_WeightedDivergence_sandwichTrace
  ring
end PhaseDiagram.Weighted
end
end
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
open scoped Matrix
namespace PhaseDiagram
private theorem weighted_as_davies (r : ℝ → ℝ) (n : ℕ) :
    lindbladOf (transD r n) = DaviesMFHeis.daviesGen (Hn_isHermitian n) r
      (fun k : Fin n × Fin 3 => pauliAt k.1 k.2) := by
  change lindbladLinear n _ = _
  simp only [transD, map_sum, map_smul, lindbladLinear_sandwich, DaviesMFHeis.daviesGen, Fintype.sum_prod_type,
    bohr, sig, Finset.smul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private theorem weighted_action (r : ℝ → ℝ) (n : ℕ) (Y : Op n) :
    lindbladOf (transD r n) Y = ∑ w ∈ bohr n, r w •
      ∑ k : Fin n × Fin 3, let B := sig k.1 k.2 w
        Bᴴ * Y * B - (1/2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B)) := by
  rw [weighted_as_davies]
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.dissipator, LinearMap.sum_apply, bohr,
    mul_assoc, sig]
theorem balanced_bilinear (r q : ℝ → ℝ) (β : ℝ)
    (hf : ∀ w, q w * Real.exp (-β*w/2) = r w)
    (hb : ∀ w, q w * Real.exp (β*w/2) = r (-w)) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-(lindbladOf (transD r n) Y)) =
      (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3, (q w : ℂ) *
      kmsInner β (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
        (sig k.1 k.2 w * Y - Y * sig k.1 k.2 w) := by
  classical
  let hH := Hn_isHermitian n
  let J (k : Fin n × Fin 3) := pauliAt k.1 k.2
  have hJ (k : Fin n × Fin 3) : J ((Equiv.refl _) k) = (J k)ᴴ :=
    (pauliAt_isHermitian k.1 k.2).eq.symm
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  have freqs : sectorFrequencies (fun μ : energyLevels (Hn n) hH => (μ : ℝ)) = bohr n := by
    rw [levels, bohr, HeisenbergPort.bohrFrequencies_subtype]
    rfl
  rw [weighted_action, ← freqs]
  simp only [sig, mission_bohr_component, kmsInner_eq_gibbsKMS]
  exact Weighted.gibbsKMS_weighted_divergence (Hn n) hH J (Equiv.refl _) hJ
    r q hf hb X Y
theorem filter_bilinear (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-LD β f n Y) = (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ((‖fTilde f (β*w)‖^2 : ℝ) : ℂ) * kmsInner β
        (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
        (sig k.1 k.2 w * Y - Y * sig k.1 k.2 w) := by
  exact balanced_bilinear _ _ β (fTilde_rate f β) (fTilde_rate_reverse hf β) n X Y
theorem filter_energy (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X : Op n) :
    dirichlet β (LD β f n) X = (1/2 : ℝ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ‖fTilde f (β*w)‖^2 * kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w) := by
  have h := congrArg Complex.re (filter_bilinear f hf β n X X)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [dirichlet, kmsNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using h
end PhaseDiagram
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp
end PhaseDiagram
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram
private theorem squared_filter_reverse {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖f (-x)‖^2 = Real.exp x * ‖f x‖^2 := by
  conv_lhs => rw [hf.2 (-x), neg_neg]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
theorem oft_kernel_reflect {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : KMSRel f) (u v : ℝ) :
    oftKernel β s f (-u) (-v) = Real.exp (β*(u+v)/2) * oftKernel β s f u v := by
  let c := -(s^2/β)
  let G (a b t : ℝ) := ‖f (β*t+s^2/2)‖^2 * gHat β s (t-a) * gHat β s (t-b)
  have reflect (t : ℝ) : G (-u) (-v) (-t+c) = Real.exp (β*(u+v)/2) * G u v t := by
    have arg : β*(-t+c)+s^2/2 = -(β*t+s^2/2) := by dsimp [c]; field_simp; ring
    dsimp only [G]
    rw [arg, squared_filter_reverse hf]
    simp only [gHat]
    let M := Real.sqrt (β/(s*Real.sqrt (2*Real.pi)))
    let p (t : ℝ) := -(β^2*t^2)/(4*s^2)
    change Real.exp _ * _ * (M * Real.exp (p _)) * (M * Real.exp (p _)) =
      Real.exp _ * (_ * (M * Real.exp (p _)) * (M * Real.exp (p _)))
    have exponent : β*t+s^2/2 + p (-t+c- -u) + p (-t+c- -v) =
        β*(u+v)/2 + p (t-u) + p (t-v) := by
      dsimp [c,p]
      field_simp
      ring
    have coeff := congrArg Real.exp exponent
    simp only [Real.exp_add] at coeff ⊢
    linear_combination (‖f (β*t+s^2/2)‖^2 * M^2) * coeff
  change (∫ t, G (-u) (-v) t) = _ * ∫ t, G u v t
  calc
    _ = ∫ t : ℝ, G (-u) (-v) (-t+c) := by
      exact ((integral_neg_eq_self (fun z : ℝ => G (-u) (-v) (z+c)) volume).trans
        (integral_add_right_eq_self (G (-u) (-v)) c)).symm
    _ = _ := by simp_rw [reflect]; rw [integral_const_mul]
theorem oft_diagonal_bounds {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) :
    0 ≤ oftKernel β s f u u ∧ oftKernel β s f u u ≤ 1 := by
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    one_mul]
  constructor
  · exact integral_nonneg fun _ => sq_nonneg _
  · have bound (x : ℝ) : ‖f x‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 x) 2
    exact le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun _ => bound _)) (by simp)
theorem oft_diagonal_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) : 0 < oftKernel β s f u u := by
  let μ := gaussianReal (s^2/2) (s^2).toNNReal
  let g (x : ℝ) := ‖f (x+β*((u+u)/2))‖^2
  have positive (x : ℝ) : 0 < g x := by
    let y := x+β*((u+u)/2)
    have hM : 0 < ‖fM y‖^2 := by unfold fM; split_ifs <;> simp [Real.exp_ne_zero]
    exact (mul_pos hf.2.2 hM).trans_le (rate_comparison hf y).1
  have hint : Integrable g μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (positive x)]
      simpa [g] using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (x+β*((u+u)/2))) 2
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (integral_pos_iff_support_of_nonneg (fun x => (positive x).le) hint).2
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x => (positive x).ne'
  simp [hsupp, μ]
end PhaseDiagram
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
theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])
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
private theorem local_commutator (i : Fin n) (a b : Fin 3) (z : ℂ)
    (h : pauli a * pauli 2 - pauli 2 * pauli a = (2 * z) • pauli b) :
    spinAt i a * Stot n 2 - Stot n 2 * spinAt i a = z • spinAt i b := by
  have hsame : pauliAt i a * pauliAt i 2 - pauliAt i 2 * pauliAt i a =
      (2 * z) • pauliAt i b := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt i a * pauliAt j 2 - pauliAt j 2 * pauliAt i a) =
      (2 * z) • pauliAt i b := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji.symm _ _).eq
    · simp
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring
theorem local_magnetization_commutators (i : Fin n) :
    spinAt i 0 * Stot n 2 - Stot n 2 * spinAt i 0 = (-Complex.I) • spinAt i 1 ∧
    spinAt i 1 * Stot n 2 - Stot n 2 * spinAt i 1 = Complex.I • spinAt i 0 ∧
    spinAt i 2 * Stot n 2 - Stot n 2 * spinAt i 2 = 0 := by
  refine ⟨local_commutator i 0 1 (-Complex.I) ?_, local_commutator i 1 0 Complex.I ?_, ?_⟩
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc]
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
  · simpa using local_commutator i 2 2 0 (by simp)
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
theorem gap_le_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Module.End ℂ E) (hs : (-L).IsSymmetric)
    {x : E} (hx : x ≠ 0)
    (hK : x ∈ (LinearMap.ker (-L))ᗮ) :
    DaviesMFHeis.gap L ≤ (((inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 : ℝ) : EReal) := by
  let K := (LinearMap.ker (-L))ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → (-L) y ∈ K := by
    intro y _ v hv
    rw [← hs, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := (-L).restrict hinv
  have hS : S.IsSymmetric := hs.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  let r := ⨅ y, q y
  let T := hS.toSelfAdjoint.val
  have hq (y : {y : K // y ≠ 0}) : -‖T‖ ≤ q y :=
    (abs_le.mp (T.rayleighQuotient_le_norm y)).1
  have hle : r ≤ (inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 :=
    ciInf_le (f := q) ⟨-‖T‖, by rintro _ ⟨z, rfl⟩; exact hq z⟩
      ⟨⟨x, hK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩
  have heig : Module.End.HasEigenvalue S (r : ℂ) := hS.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
  have hev : (-L) v = (r : ℂ) • (v : E) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hr₀ : r ≠ 0 := by
    intro hr
    have hker : (v : E) ∈ LinearMap.ker (-L) := by simpa [hr, LinearMap.mem_ker] using hev
    exact hvne (inner_self_eq_zero.mp (v.property v hker))
  have hmem : -(r : ℂ) ∈ DaviesMFHeis.eigsOn L ⊤ \ {0} := by
    refine ⟨⟨v, by simp, hvne, ?_⟩, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr₀)⟩
    simpa using congrArg Neg.neg hev
  calc
    DaviesMFHeis.gap L ≤ ((-(-(r : ℂ)).re : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
    _ = (r : EReal) := by simp
    _ ≤ _ := by exact_mod_cast hle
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
theorem rhoPow_commutes_Stot (n : ℕ) (β u : ℝ) (a : Fin 3) :
    Commute (rhoPow β u n) (Stot n a) := by
  have h : Commute (Hn n) (Stot n a) := (casimir_commutes n a).smul_left _
  exact ((h.smul_left _).exp_left).smul_left _
private theorem trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]
theorem trace_gibbs_Stot_z (n : ℕ) (β : ℝ) : (rhoPow β 1 n * Stot n 2).trace = 0 := by
  have h := trace_commutator _ _ (Stot n 1) (rhoPow_commutes_Stot n β 1 0)
  rw [(Stot_commutators n).1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix ComplexOrder ComplexConjugate
private theorem trace_alternating_le {d : Type*} [Fintype d] [DecidableEq d]
    {W S : Matrix d d ℂ} (hW : W.IsHermitian) (hS : S.IsHermitian) :
    (W * S * W * S).trace.re ≤ (W ^ 2 * S ^ 2).trace.re := by
  let U := W * S
  let V := S * W
  have hUV : Uᴴ = V := by simp [U, V, hS.eq, hW.eq]
  have hVU : Vᴴ = U := by simp [U, V, hS.eq, hW.eq]
  have hp : 0 ≤ ((U - V)ᴴ * (U - V)).trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (U - V)).trace_nonneg).1
  have hVV : (V * V).trace = (U * U).trace := by
    dsimp [U, V]
    rw [mul_assoc S W (S * W), Matrix.trace_mul_comm S _]
    simp only [mul_assoc]
  have hUVsq : (U * V).trace = (W ^ 2 * S ^ 2).trace := by
    dsimp [U, V]
    rw [← mul_assoc, Matrix.trace_mul_comm _ W]
    simp only [pow_two, mul_assoc]
  rw [conjTranspose_sub, hUV, hVU, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm V U, hVV, hUVsq, Complex.sub_re, Complex.sub_re, Complex.sub_re] at hp
  change ((W * S) * W * S).trace.re ≤ _
  rw [mul_assoc (W * S)]
  change (U * U).trace.re ≤ _
  linarith
theorem local_kms_le_quarter {n : ℕ} (β : ℝ) (i : Fin n) (a : Fin 3) :
    (kmsInner β (spinAt i a) (spinAt i a)).re ≤ 1 / 4 := by
  let R := rhoPow β (1/2) n
  have hr : R ^ 2 = rhoPow β 1 n := by rw [pow_two]; exact rhoHalf_sq ..
  have h := trace_alternating_le (rhoPow_posDef n β (1/2)).isHermitian (localSpin_hermitian i a)
  change (_ : ℝ) ≤ (R ^ 2 * (spinAt i a) ^ 2).trace.re at h
  rw [hr, localSpin_sq, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul, trace_gibbs] at h
  rw [kmsInner, (localSpin_hermitian i a).eq]
  simpa using h
private theorem kmsInner_phase_self {n : ℕ} (β : ℝ) (M : Op n) (z : ℂ) (hz : conj z * z = 1) :
    kmsInner β (z • M) (z • M) = kmsInner β M M := by
  have hz' : z * star z = 1 := (mul_comm z _).trans hz
  simp only [kmsInner, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← mul_assoc, hz', one_mul]
theorem dirichlet_Stot_le_quarter (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    dirichlet β (Lloc β n) (Stot n 2) ≤ n / 4 := by
  have hH : Commute (Hn n) (Stot n 2) := (DaviesPort.casimir_commutes n 2).smul_left _
  refine (physical_energy_le_local hβ (Stot n 2) hH).trans ?_
  rw [Fintype.sum_prod_type]
  let C (i : Fin n) (a : Fin 3) := spinAt i a * Stot n 2 - Stot n 2 * spinAt i a
  have hi (i : Fin n) : ∑ a : Fin 3, (kmsInner β (C i a) (C i a)).re ≤ 1 / 2 := by
    dsimp only [C]
    obtain ⟨hx, hy, hz⟩ := local_magnetization_commutators i
    rw [Fin.sum_univ_three, hx, hy, hz, kmsInner_phase_self _ _ _ (by simp),
      kmsInner_phase_self _ _ _ (by simp)]
    have hzero : kmsInner β (0 : Op n) 0 = 0 := by simp [kmsInner]
    rw [hzero, Complex.zero_re, add_zero]
    linarith [local_kms_le_quarter β i 0, local_kms_le_quarter β i 1]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change 1 / 2 * ∑ i, ∑ a, (kmsInner β (C i a) (C i a)).re ≤ (n : ℝ) / 4
  linarith
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort Complex
namespace PhaseDiagram
theorem commuting_transition_diagonal {n : ℕ} (β : ℝ) (X : Op n) (hx : X ∈ commH n)
    (k : ℝ → ℝ → ℝ) :
    transitionTest β X (∑ i : Fin n, ∑ a : Fin 3, ∑ u ∈ bohr n, ∑ v ∈ bohr n,
      (k u v : ℂ) • conjMap (sig i a u)ᴴ (sig i a v)) =
      transitionTest β X (transD (fun w => k w w) n) := by
  classical
  have cross (A B : Op n) : transitionTest β X (conjMap Aᴴ B) = pairTerm β X A B := by
    change coherentTest β X (_ - _ • (_ + _)) = _
    simp [conjMap, pairTerm, mul_assoc, mul_add]
  simp only [transD, map_sum, map_smul, smul_eq_mul, cross, transition_single]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro u hu
  rw [Finset.sum_eq_single u]
  · intro v _ hv
    obtain ⟨hg,hl,hr⟩ := offdiagonal_gain_loss β (pauli_frequency i a u) (pauli_frequency i a v) hx hv.symm
    change _ * (kmsInner β X _ - _ * (kmsInner β X _ + kmsInner β X _)) = _
    rw [hg,hl,hr]; ring
  · exact fun h => (h hu).elim
theorem oft_commuting_bilinear_self {n : ℕ} {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : KMSRel f) (X : Op n) (hx : X ∈ commH n) :
    kmsInner β X (-(LF β s f n X)) =
      (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
        ((oftKernel β s f w w * Real.exp (β*w/2) : ℝ) : ℂ) *
          kmsInner β (MFHeisGibbs.comm (sig k.1 k.2 w) X) (MFHeisGibbs.comm (sig k.1 k.2 w) X) := by
  let r (w : ℝ) := oftKernel β s f w w
  let q (w : ℝ) := r w * Real.exp (β*w/2)
  have rev (w : ℝ) : r (-w) = Real.exp (β*w) * r w := by
    simpa only [r, show β*(w+w)/2 = β*w by ring] using oft_kernel_reflect hβ hs hf w w
  have h₁ (w : ℝ) : q w * Real.exp (-β*w/2) = r w := by
    dsimp only [q]
    rw [mul_assoc, ← Real.exp_add, show β*w/2 + -β*w/2 = 0 by ring, Real.exp_zero, mul_one]
  have h₂ (w : ℝ) : q w * Real.exp (β*w/2) = r (-w) := by
    dsimp only [q]
    rw [rev, mul_assoc, ← Real.exp_add, add_halves, mul_comm]
  refine Eq.trans ?_ (balanced_bilinear r q β h₁ h₂ n X X)
  change coherentTest β X (-(LF β s f n X)) = coherentTest β X (-(lindbladOf (transD r n) X))
  simp only [map_neg, neg_inj]
  exact commuting_transition_diagonal β X hx _
theorem oft_le_metropolis {n : ℕ} {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LF β s f n) X ≤ dirichlet β (LDM β n) X := by
  let r (w : ℝ) := oftKernel β s f w w
  let q (w : ℝ) := r w * Real.exp (β*w/2)
  have rev (w : ℝ) : r (-w) = Real.exp (β*w) * r w := by
    simpa only [r, show β*(w+w)/2 = β*w by ring] using oft_kernel_reflect hβ hs hf.1 w w
  have h₁ (w : ℝ) : q w * Real.exp (-β*w/2) = r w := by
    dsimp only [q]
    rw [mul_assoc, ← Real.exp_add, show β*w/2 + -β*w/2 = 0 by ring, Real.exp_zero, mul_one]
  have rate (w : ℝ) : r w ≤ ‖fM (β*w)‖^2 := by
    by_cases h : β*w ≤ 0
    · simpa [fM, h] using (oft_diagonal_bounds hβ hs hf w).2
    · have bound := (oft_diagonal_bounds hβ hs hf (-w)).2
      change r (-w) ≤ 1 at bound
      rw [rev] at bound
      have mul := mul_le_mul_of_nonneg_left bound (Real.exp_pos (-(β*w))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at mul
      simpa only [fM, if_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        sq, ← Real.exp_add, add_halves] using mul
  have ratio (w : ℝ) : q w ≤ ‖fTilde fM (β*w)‖^2 := by
    apply le_of_mul_le_mul_right (a := Real.exp (-β*w/2)) _ (Real.exp_pos _)
    rw [h₁, fTilde_rate]
    exact rate w
  have e := congrArg Complex.re (oft_commuting_bilinear_self hβ hs hf.1 X hx)
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num] at e
  rw [LDM, filter_energy fM metropolis_KMS.1]
  change (kmsInner β X (-(LF β s f n X))).re ≤ _
  rw [e]
  simp only [Complex.re_ofReal_mul, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (ratio w) ((missionKMSCore n β).re_inner_nonneg _)
theorem oft_magnetization_energy {n : ℕ} {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) : dirichlet β (LF β s f n) (Stot n 2) ≤ n := by
  have hcomm : Stot n 2 ∈ commH n := ((DaviesPort.casimir_commutes n 2).smul_left (-(n : ℂ)⁻¹)).symm.eq
  apply (oft_le_metropolis hβ hs hf _ hcomm).trans
  have e : dirichlet β (LDM β n) (Stot n 2) = 4 * dirichlet β (DaviesMFHeis.Lloc β n) (Stot n 2) := by
    rw [LDM_eq_four_smul]
    simp [dirichlet, kmsInner, ← smul_neg, Complex.mul_re]
  rw [e]
  linarith only [dirichlet_Stot_le_quarter n hβ.le]
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped InnerProductSpace
namespace PhaseDiagram
theorem specGap_le_sector_trial {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Submodule ℂ (Op n)) (hV : ∀ ⦃Y⦄, Y ∈ V → L Y ∈ V)
    (hs : ∀ Y ∈ V, star (kmsInner β Y (L Y)) = kmsInner β Y (L Y))
    {X : Op n} (hX : X ∈ V) (hne : X ≠ 0)
    (hker : ∀ Y ∈ V, L Y = 0 → kmsInner β Y X = 0) :
    specGap L ≤ dirichlet β L X / kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  let T := L.restrict hV
  have sym : T.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real T).2
    intro Y
    rw [← inner_conj_symm]
    change (starRingEnd ℂ) ((starRingEnd ℂ) (kmsInner β Y (L Y))) = (starRingEnd ℂ) (kmsInner β Y (L Y))
    rw [starRingEnd_self_apply]
    exact (hs Y Y.property).symm
  let x : V := ⟨X,hX⟩
  have hx : x ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have cent : x ∈ (LinearMap.ker (-T))ᗮ := by
    intro y hy
    apply hker y y.property
    have h : T y = 0 := by simpa using LinearMap.mem_ker.mp hy
    exact congrArg Subtype.val h
  have negsym : (-T).IsSymmetric := by
    intro A B
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, sym A B]
  have h := gap_le_rayleigh T negsym hx cent
  have incl : (specGap L : EReal) ≤ gap T := by
    apply le_sInf
    rintro _ ⟨z,⟨⟨y,_,hy,e⟩,hz⟩,rfl⟩
    have ev : L.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val e),fun he => hy (Subtype.ext he)⟩
    have finite : {r : ℝ | ∃ l : ℂ, l ≠ 0 ∧ L.HasEigenvalue l ∧ r = -l.re}.Finite := by
      apply (L.finite_hasEigenvalue.image (fun z : ℂ => -z.re)).subset
      rintro _ ⟨u,_,hu,rfl⟩
      exact ⟨u,hu,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le finite.bddBelow ⟨z,hz,ev,rfl⟩)
  have bound := EReal.coe_le_coe_iff.mp (incl.trans h)
  rw [negsym x x, ← inner_self_eq_norm_sq (𝕜 := ℂ)] at bound
  exact bound
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
noncomputable def pairedGain (A B : J → Matrix d d ℂ) (X : Matrix d d ℂ) := ∑ j, (A j)ᴴ * X * B j
private theorem spectral_pair_gain {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : J → Matrix d d ℂ)
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let D := fun w => ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = w)
    let P := specProj hH
    pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X =
      ∑ q ∈ D μ, ∑ p ∈ D ν, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) (w : ℝ) : bohrComp hH (A j) w = ∑ p ∈ D w, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [pairedGain, jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem frequency_pair_covariant (U : Matrix.unitaryGroup d ℂ) {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (A : J → Matrix d d ℂ) (hHU : Commute H U.val)
    (hT : ∀ Y, (Unitary.conjStarAlgAut ℂ _ U) (jumpTwirl A Y) = jumpTwirl A ((Unitary.conjStarAlgAut ℂ _ U) Y))
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    φ (pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X) =
      pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) (φ X) := by
  intro φ
  change ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y) at hT
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by rw [specProj_cfc]; exact hHU.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [spectral_pair_gain, spectral_pair_gain, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]
end PhaseDiagram
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensor (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensor_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem tensor_adjoint (A : Fin n → Matrix Bool Bool ℂ) :
    (tensor A)ᴴ = tensor (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply]
private theorem siteOp_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensor (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensor, Matrix.of_apply]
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
private theorem tensor_update_apply (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensor (Function.update A i B) x y =
      (∏ j ∈ Finset.univ.erase i, A j (x j) (y j)) * B (x i) (y i) := by
  unfold tensor
  rw [Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private noncomputable def depolarize (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (B.trace / 2) • 1 - (1 / 4 : ℂ) • B
private theorem local_conjugations (B : Matrix Bool Bool ℂ) :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • pauli a) * (B * ((1 / 2 : ℂ) • pauli a)) = depolarize B := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Fin.sum_univ_three, depolarize, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_bool, pauli, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
private theorem twirl_tensor (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (tensor A) = ∑ i, tensor (Function.update A i (depolarize (A i))) := by
  simp only [pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)
private theorem depolarize_covariant (U : Matrix.specialUnitaryGroup Bool ℂ) (B : Matrix Bool Bool ℂ) :
    depolarize ((U : Matrix Bool Bool ℂ) * B * (U : Matrix Bool Bool ℂ)ᴴ) =
      (U : Matrix Bool Bool ℂ) * depolarize B * (U : Matrix Bool Bool ℂ)ᴴ := by
  let g : Matrix Bool Bool ℂ := U
  have h₁ : gᴴ * g = 1 := U.property.1.1
  have h₂ : g * gᴴ = 1 := U.property.1.2
  change depolarize (g * B * gᴴ) = g * depolarize B * gᴴ
  rw [depolarize, Matrix.trace_mul_cycle, h₁, one_mul, depolarize]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul, h₂]
private theorem perm_conjugate_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X * (permU π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  have mul_left (x z : Fin n → Bool) : (permU π * X) x z = X (x ∘ π) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · simp [permU, Function.comp_def]
    · intro w _ hw
      have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
      simp [permU, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [mul_left]
    simp [Matrix.conjTranspose_apply, permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, y k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [Matrix.conjTranspose_apply, permU, h]
  · simp
private theorem delta_tensor (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    Delta g π (tensor A) = tensor (fun i ↦ g * A (π.symm i) * gᴴ) := by
  have hp : permU π * tensor A * (permU π)ᴴ = tensor (fun i ↦ A (π.symm i)) := by
    ext x y
    rw [perm_conjugate_apply]
    change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
    simpa using Equiv.prod_comp π (fun i ↦ A (π.symm i) (x i) (y i))
  change (tensor (fun _ ↦ g) * permU π) * tensor A * (tensor (fun _ ↦ g) * permU π)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = tensor (fun _ : Fin n ↦ g) * (permU π * tensor A * (permU π)ᴴ) *
          (tensor (fun _ : Fin n ↦ g))ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hp, tensor_adjoint, tensor_mul, tensor_mul]
private theorem commute_tensor (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (Delta U.val π (tensor A)) = Delta U.val π (pauliTwirl n (tensor A)) := by
  rw [delta_tensor, twirl_tensor, twirl_tensor, map_sum]
  rw [← Equiv.sum_comp π (fun i ↦ tensor (Function.update (fun k ↦ U.val * A (π.symm k) * U.valᴴ)
    i (depolarize (U.val * A (π.symm i) * U.valᴴ))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_tensor, π.symm_apply_apply, depolarize_covariant]
  congr 1
  funext j
  by_cases h : j = π i
  · simp [h]
  · have hj : π.symm j ≠ i := fun he ↦ h (by rw [← he, π.apply_symm_apply])
    simp [h, hj]
private theorem tensor_single (x y : Fin n → Bool) :
    tensor (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext a b
  classical
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor, Matrix.single]
  · have hi : ∃ i, x i ≠ a i ∨ y i ≠ b i := by
      by_contra! hg
      exact h ⟨funext fun i ↦ (hg i).1, funext fun i ↦ (hg i).2⟩
    obtain ⟨i,hi⟩ := hi
    rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    change (∏ j, Matrix.single (x j) (y j) (1 : ℂ) (a j) (b j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ha | hb <;> simp_all
theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta U.val σ X) = Delta U.val σ (pauliTwirl n X) := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (i j : Fin n → Bool) (z : ℂ) :
      pauliTwirl n (Delta U.val σ (Matrix.single i j z)) =
        Delta U.val σ (pauliTwirl n (Matrix.single i j z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, commute_tensor U σ]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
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
theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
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
theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]
theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
private theorem sum_local_spins (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
  simp only [Stot, spinAt_eq_half, Finset.smul_sum]
private theorem casimir_pairs (n : ℕ) :
    S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
  simp only [S2tot, ← sum_local_spins, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem tensorPow_commutes_casimir (n : ℕ) (g : Matrix Bool Bool ℂ) :
    Commute (tensorPow n g) (S2tot n) := by
  rw [casimir_pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin h]
    exact ((tensorPow_commutes_permU g (Equiv.swap i j)).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
theorem Hn_commutes (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (Hn n) (tensorPow n g * permU π) :=
  ((tensorPow_commutes_casimir n g).symm.mul_right (permU_commutes_casimir π).symm).smul_left _
theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
abbrev PhaseCovariant (T : Module.End ℂ (Op n)) : Prop := ∀ (g : Matrix.specialUnitaryGroup Bool ℂ)
    (π : Equiv.Perm (Fin n)) (X : Op n), T (Delta g.val π X) = Delta g.val π (T X)
private abbrev atom (n : ℕ) (j : Fin n × Fin 3) : Op n := pauliAt j.1 j.2
private theorem raw_gain (X : Op n) : jumpTwirl (atom n) X = (4:ℂ) • pauliTwirl n X := by
  simp only [atom, jumpTwirl, Fintype.sum_prod_type, pauliTwirl, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Finset.smul_sum,
    DaviesMissionPort.spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (pauliAt_isHermitian _ _).eq, mul_assoc]
  norm_num
theorem pauli_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) (X : Op n) :
    jumpTwirl (atom n) (Delta g.val π X) = Delta g.val π (jumpTwirl (atom n) X) := by
  rw [raw_gain, raw_gain, map_smul, lemma_B_4]
noncomputable def frequencyTransition (k : ℝ → ℝ → ℂ) (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ j : Fin n × Fin 3, ∑ ν ∈ bohr n, ∑ μ ∈ bohr n,
    k ν μ • conjMap (sig j.1 j.2 ν)ᴴ (sig j.1 j.2 μ)
private theorem frequency_apply (k : ℝ → ℝ → ℂ) (X : Op n) : frequencyTransition k n X =
    ∑ ν ∈ bohr n, ∑ μ ∈ bohr n, k ν μ • pairedGain
      (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, pairedGain, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
theorem fixed_pair_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (ν μ : ℝ) (X : Op n) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) (Delta g.val π X) =
      Delta g.val π (pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X) := by
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have base (Y : Op n) : φ (jumpTwirl (atom n) Y) = jumpTwirl (atom n) (φ Y) :=
    (pauli_gain_covariant g π Y).symm
  exact (frequency_pair_covariant U (Hn_isHermitian n) (atom n) (Hn_commutes _ _) base ν μ X).symm
theorem frequency_transition_covariant (k : ℝ → ℝ → ℂ) (n : ℕ) : PhaseCovariant (frequencyTransition k n) := by
  intro g π X
  simp only [frequency_apply, map_sum, map_smul, fixed_pair_gain_covariant]
theorem oft_transition (β s : ℝ) (f : ℝ → ℂ) :
    transF β s f n = frequencyTransition (fun ν μ => (oftKernel β s f ν μ : ℂ)) n := by
  simp only [transF, frequencyTransition, Fintype.sum_prod_type]
theorem lindblad_covariant (T : Module.End ℂ (Op n)) (h : PhaseCovariant T) : PhaseCovariant (lindbladOf T) := by
  intro g π X
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hs (Y : Op n) : T (φ Y) = φ (T Y) := h _ _ _
  have ho := hs 1
  rw [map_one] at ho
  change T (φ X) - (1/2 : ℂ) • (T 1 * φ X + φ X * T 1) = φ (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  rw [map_sub, map_smul, map_add, map_mul, map_mul, ← ho, hs]
end PhaseDiagram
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
namespace MFHeisGibbs
end MFHeisGibbs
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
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
end HeisenbergPort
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
end QuantumInformation
end
end
section
section
namespace QuantumInformation
open Matrix
@[simp] private theorem pauliMulPhase_false_false_left (x z : Bool) :
    pauliMulPhase false false x z = 0 := by cases x <;> cases z <;> rfl
@[simp] private theorem pauliMulPhase_zx : pauliMulPhase false true true false = 1 := rfl
@[simp]
lemma pauliNUnitary_zero_false_false {n : ℕ} :
    pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 :=
  Subtype.ext pauliNMat_zero_false_false
lemma pauliNUnitary_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNMat_mul k₁ k₂ x₁ z₁ x₂ z₂)
lemma pauliNUnitary_inv {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z)⁻¹ = pauliNUnitary (-k) x z := by
  apply inv_eq_of_mul_eq_one_left
  rw [pauliNUnitary_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, neg_add_cancel, add_zero, Bool.xor_self,
    pauliNUnitary_zero_false_false]
noncomputable def pauliQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := Set.range
    (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦ pauliNUnitary p.1 p.2.1 p.2.2)
  mul_mem' := by
    rintro _ _ ⟨⟨k₁, x₁, z₁⟩, rfl⟩ ⟨⟨k₂, x₂, z₂⟩, rfl⟩
    exact ⟨(k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i),
      fun i ↦ xor (x₁ i) (x₂ i), fun i ↦ xor (z₁ i) (z₂ i)),
      (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
  one_mem' := ⟨⟨0, fun _ ↦ false, fun _ ↦ false⟩, pauliNUnitary_zero_false_false⟩
  inv_mem' := by
    rintro _ ⟨⟨k, x, z⟩, rfl⟩
    exact ⟨⟨-k, x, z⟩, (pauliNUnitary_inv k x z).symm⟩
lemma pauliNUnitary_mem_pauliQubitGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNUnitary k x z ∈ pauliQubitGroup n :=
  ⟨⟨k, x, z⟩, rfl⟩
@[simp, grind =]
theorem mem_pauliQubitGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ pauliQubitGroup n ↔ ∃ k : ZMod 4, ∃ x z : Fin n → Bool, U = pauliNUnitary k x z :=
  ⟨fun ⟨⟨k, x, z⟩, h⟩ ↦ ⟨k, x, z, h.symm⟩, fun ⟨k, x, z, h⟩ ↦ ⟨⟨k, x, z⟩, h.symm⟩⟩
lemma pauliSiteX_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteX i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
lemma pauliSiteY_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteY i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
lemma pauliSiteZ_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteZ i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
theorem pauliQubitGroup_eq_closure_sites {n : ℕ} (hn : 0 < n) :
    pauliQubitGroup n = Subgroup.closure
      ((Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
        Set.range (pauliSiteZ (n := n))) := by
  classical
  let S : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    (Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
      Set.range (pauliSiteZ (n := n))
  change pauliQubitGroup n = Subgroup.closure S
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · let i₀ : Fin n := ⟨0, hn⟩
    have hI_eq : pauliSiteZ i₀ * pauliSiteX i₀ * pauliSiteY i₀ =
        pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false) := by
      simp only [pauliSiteZ_def, pauliSiteX_def, pauliSiteY_def, pauliNUnitary_mul]
      have h1 : ∀ j : Fin n, pauliMulPhase false (Function.update (fun _ ↦ false) i₀ true j)
          (Function.update (fun _ ↦ false) i₀ true j) false =
          if j = i₀ then (1 : ZMod 4) else 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      have h2 : ∀ j : Fin n,
          pauliMulPhase (false ^^ Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j ^^ false)
            (Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j) = 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      simp_rw [h1, h2, Finset.sum_ite_eq', Finset.sum_const_zero, zero_add, add_zero]
      rw [show (if i₀ ∈ Finset.univ then (1 : ZMod 4) else 0) = 1 from by simp]
      congr 1 <;> funext j <;> by_cases hj : j = i₀ <;> simp [hj]
    let pI := pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false)
    have hpI : pI ∈ Subgroup.closure S := by
      dsimp only [pI]
      rw [← hI_eq]
      exact (Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem
        (Subgroup.subset_closure (Or.inr ⟨i₀, rfl⟩))
        (Subgroup.subset_closure (Or.inl (Or.inl ⟨i₀, rfl⟩))))
        (Subgroup.subset_closure (Or.inl (Or.inr ⟨i₀, rfl⟩)))
    have hphase : ∀ m : ZMod 4,
        pauliNUnitary (n := n) m (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S := by
      intro m
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 :=
        match m with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))
      rcases hm with rfl | rfl | rfl | rfl
      · simpa only [pauliNUnitary_zero_false_false] using (Subgroup.closure S).one_mem
      · exact hpI
      · have h2 : pI * pI = pauliNUnitary (n := n) 2 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_mul]
          simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero,
            Bool.false_xor]
          rfl
        rw [← h2]; exact (Subgroup.closure S).mul_mem hpI hpI
      · have h3 : pI⁻¹ = pauliNUnitary (n := n) 3 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_inv]
          rfl
        rw [← h3]; exact (Subgroup.closure S).inv_mem hpI
    have hsingle : ∀ (i : Fin n) (xb zb : Bool),
        pauliNUnitary (n := n) 0 (if xb then Function.update (fun _ ↦ false) i true
          else fun _ ↦ false)
          (if zb then Function.update (fun _ ↦ false) i true else fun _ ↦ false) ∈
          Subgroup.closure S := by
      intro i xb zb
      cases xb <;> cases zb
      · change pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S
        rw [pauliNUnitary_zero_false_false]
        exact (Subgroup.closure S).one_mem
      · exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    have hsupp : ∀ (s : Finset (Fin n)) (x z : Fin n → Bool),
        (∀ j ∉ s, x j = false ∧ z j = false) →
        ∃ k : ZMod 4, pauliNUnitary k x z ∈ Subgroup.closure S := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x z hs
        have hx : x = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).1
        have hz : z = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).2
        subst hx hz
        exact ⟨0, hphase 0⟩
      | insert i s his ih =>
        intro x z hs
        let x' := Function.update x i false
        let z' := Function.update z i false
        obtain ⟨k₀, hk₀⟩ := ih x' z' fun j hj ↦ by
          by_cases hji : j = i
          · simp [x', z', hji]
          · simp only [x', z', Function.update_of_ne hji]
            exact hs j fun hmem ↦ hj ((Finset.mem_insert.mp hmem).resolve_left hji)
        let sx := if x i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        let sz := if z i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        refine ⟨k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j), ?_⟩
        have hmul : pauliNUnitary k₀ x' z' * pauliNUnitary 0 sx sz = pauliNUnitary
            (k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j)) x z := by
          rw [pauliNUnitary_mul]
          congr 1 <;> funext j <;> by_cases hji : j = i
          · subst hji; cases hx : x j <;> simp [x', sx, hx]
          · cases hx : x i <;> simp [x', sx, hji, hx]
          · subst hji; cases hz : z j <;> simp [z', sz, hz]
          · cases hz : z i <;> simp [z', sz, hji, hz]
        rw [← hmul]
        exact (Subgroup.closure S).mul_mem hk₀ (hsingle i (x i) (z i))
    intro U hU
    obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hU
    obtain ⟨m, hm⟩ := hsupp Finset.univ x z fun j hj ↦ absurd (Finset.mem_univ j) hj
    have hmul : pauliNUnitary (n := n) (k - m) (fun _ ↦ false) (fun _ ↦ false) *
        pauliNUnitary m x z = pauliNUnitary k x z := by
      rw [pauliNUnitary_mul]
      simp_rw [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
        sub_add_cancel]
    rw [← hmul]
    exact (Subgroup.closure S).mul_mem (hphase (k - m)) hm
  · rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact pauliSiteX_mem_pauliQubitGroup i
    · exact pauliSiteY_mem_pauliQubitGroup i
    · exact pauliSiteZ_mem_pauliQubitGroup i
end QuantumInformation
end
end
section
section
noncomputable section
open scoped ComplexOrder Kronecker Matrix
namespace QuantumInformation
section PauliStrings
@[simp]
theorem trace_pauliBitMat (x z : Bool) :
    (pauliBitMat x z).trace = if x = false ∧ z = false then 2 else 0 := by
  cases x <;> cases z <;> simp [Matrix.trace, Fin.sum_univ_two]
end PauliStrings
end QuantumInformation
end
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section NormalizedHSInner
variable {ι : Type*} [Fintype ι]
noncomputable def normalizedHSInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace
theorem normalizedHSInner_def (A B : Matrix ι ι ℂ) :
    normalizedHSInner A B = (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace := by
  rfl
@[simp, grind =]
theorem normalizedHSInner_zero_right (A : Matrix ι ι ℂ) :
    normalizedHSInner A 0 = 0 := by
  simp [normalizedHSInner_def]
theorem normalizedHSInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    normalizedHSInner A (B₁ + B₂) = normalizedHSInner A B₁ + normalizedHSInner A B₂ := by
  simp [normalizedHSInner_def, mul_add]
@[simp, grind =]
theorem normalizedHSInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner A (c • B) = c * normalizedHSInner A B := by
  simp only [normalizedHSInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring
theorem normalizedHSInner_sum_right {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → Matrix ι ι ℂ) :
    normalizedHSInner A (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedHSInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, normalizedHSInner_add_right, ih]
theorem normalizedHSInner_eq_div_two_pow {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normalizedHSInner A B = ((2 ^ n : ℂ)⁻¹) * (Aᴴ * B).trace := by
  rw [normalizedHSInner_def]
  congr 2
  simp [Fintype.card_pi]
end NormalizedHSInner
section PauliTraceOrthonormality
lemma trace_pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 ^ n : ℂ) else 0 := by
  have htrace :
      (pauliNMat k x z).trace =
        pauliPhase k * ∏ i : Fin n, (pauliBitMat (x i) (z i)).trace := by
    simp only [Matrix.trace, Matrix.diag, pauliNMat_def]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
      pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Fintype.sum_equiv finTwoEquiv.symm
      (fun b ↦ pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b))
      (fun b' ↦ pauliBitMat (x i) (z i) b' b') (fun _ ↦ rfl)
  rw [htrace]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hex : ∃ i : Fin n, ¬ (x i = false ∧ z i = false) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin n, (pauliBitMat (x j) (z j)).trace) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [trace_pauliBitMat]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hi
    rw [hprod, mul_zero]
private lemma xor_fun_eq_false_iff {n : ℕ} (u v : Fin n → Bool) :
    (fun i ↦ xor (u i) (v i)) = (fun _ ↦ false) ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; exact Bool.xor_self _⟩
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp_all
lemma trace_pauliNMat_conjTranspose_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    ((pauliNMat 0 x₁ z₁)ᴴ * pauliNMat 0 x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliNMat_conjTranspose, neg_zero, pauliNMat_mul, trace_pauliNMat]
  simp only [xor_fun_eq_false_iff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hz : ∀ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₁ i) (z₁ i) = 0 := fun i ↦
      pauliMulPhase_self _ _
    simp_rw [hz, Finset.sum_const_zero, add_zero, pauliPhase_zero, one_mul]
  · rfl
@[simp]
theorem normalizedHSInner_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    normalizedHSInner (pauliNMat 0 x₁ z₁) (pauliNMat 0 x₂ z₂) =
      if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [normalizedHSInner_eq_div_two_pow, trace_pauliNMat_conjTranspose_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · exact mul_zero _
end PauliTraceOrthonormality
section PauliExpansion
noncomputable def pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) : ℂ :=
  normalizedHSInner (pauliNMat 0 x z) A
theorem pauliNCoeff_def {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff A x z = normalizedHSInner (pauliNMat 0 x z) A := by
  rfl
@[simp, grind =]
lemma pauliNCoeff_zero {n : ℕ} (x z : Fin n → Bool) :
    pauliNCoeff (n := n) 0 x z = 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_zero_right]
@[simp, grind =]
lemma pauliNCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (c • A) x z = c * pauliNCoeff A x z := by
  rw [pauliNCoeff_def, normalizedHSInner_smul_right, pauliNCoeff_def]
lemma pauliNCoeff_sum {n : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x z : Fin n → Bool) :
    pauliNCoeff (∑ i ∈ s, f i) x z = ∑ i ∈ s, pauliNCoeff (f i) x z := by
  rw [pauliNCoeff_def, normalizedHSInner_sum_right]
  rfl
@[simp, grind =]
lemma pauliNCoeff_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNCoeff (pauliNMat 0 x₁ z₁) x₂ z₂ = if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_pauliNMat]
  by_cases h : x₁ = x₂ ∧ z₁ = z₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (x₂ = x₁ ∧ z₂ = z₁) := fun ⟨hx, hz⟩ ↦ h ⟨hx.symm, hz.symm⟩
    simp [h, h']
private lemma sum_pauliNCoeff_smul_pauliNMat {n : ℕ}
    (c : (Fin n → Bool) × (Fin n → Bool) → ℂ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (∑ q : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) = c p := by
  have hcongr :
      (∑ q : (Fin n → Bool) × (Fin n → Bool),
        pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) =
        ∑ q : (Fin n → Bool) × (Fin n → Bool), if q = p then c q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliNCoeff_smul, pauliNCoeff_pauliNMat]
    simp only [← Prod.ext_iff]
    split_ifs <;> simp
  rw [hcongr]
  simp
theorem linearIndependent_pauliNMat (n : ℕ) :
    LinearIndependent ℂ
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ pauliNMat 0 p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hcoeff := congrArg (fun M ↦ pauliNCoeff M q.1 q.2) hg
  rw [pauliNCoeff_sum, pauliNCoeff_zero, sum_pauliNCoeff_smul_pauliNMat] at hcoeff
  exact hcoeff
private lemma card_pauliIndex_eq_finrank (n : ℕ) :
    Fintype.card ((Fin n → Bool) × (Fin n → Bool)) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
noncomputable def pauliNBasis (n : ℕ) :
    Module.Basis ((Fin n → Bool) × (Fin n → Bool)) ℂ
      (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)
@[simp, grind =]
theorem pauliNBasis_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    pauliNBasis n p = pauliNMat 0 p.1 p.2 := by
  change (basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)) p = pauliNMat 0 p.1 p.2
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
@[simp, grind =]
theorem pauliNBasis_repr_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliNBasis n).repr A p = pauliNCoeff A p.1 p.2 := by
  have hrepr := congrArg (fun M ↦ pauliNCoeff M p.1 p.2) ((pauliNBasis n).sum_repr A)
  rw [pauliNCoeff_sum] at hrepr
  simp_rw [pauliNBasis_apply] at hrepr
  rw [sum_pauliNCoeff_smul_pauliNMat] at hrepr
  exact hrepr
theorem eq_sum_pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ p : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff A p.1 p.2 • pauliNMat 0 p.1 p.2 := by
  simpa only [pauliNBasis_repr_apply, pauliNBasis_apply] using ((pauliNBasis n).sum_repr A).symm
end PauliExpansion
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation
theorem localSpin_commutant (n : ℕ+) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (h : ∀ a i, Commute (siteSpin a i) X) : ∃ z : ℂ, X = z • 1 := by
  classical
  have hsite (a : Fin 3) (i : Fin (n : ℕ)) : Commute (sitePauli a i) X := by
    have hh := (h a i).smul_left (2 : ℂ)
    have he : (2 : ℂ) • siteSpin a i = sitePauli a i := by
      rw [siteSpin, smul_smul]
      norm_num
    rwa [he] at hh
  have hgroup (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ pauliQubitGroup n) :
      Commute U.val X := by
    rw [pauliQubitGroup_eq_closure_sites n.pos] at hU
    refine Subgroup.closure_induction (p := fun g _ ↦ Commute g.val X) ?_ ?_ ?_ ?_ hU
    · rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hsite 0 i
      · exact hsite 1 i
      · exact hsite 2 i
    · exact Commute.one_left _
    · intro g g' _ _ hg hg'
      exact hg.mul_left hg'
    · intro g _ hg
      exact Commute.units_inv_left (u := Unitary.toUnits g) hg
  have hmat (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Commute A X := by
    rw [eq_sum_pauliNCoeff A]
    apply Commute.sum_left
    intro p _
    apply Commute.smul_left
    exact hgroup (pauliNUnitary 0 p.1 p.2) (mem_pauliQubitGroup_iff.mpr ⟨_, _, _, rfl⟩)
  obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j ↦ hmat _)
  exact ⟨z, hz.symm.trans (Algebra.algebraMap_eq_smul_one z)⟩
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs Matrix DaviesMissionPort Papers.arxiv_2607_21798
theorem scalar_of_commuting_components {n : ℕ} (hn : 1 ≤ n) (X : Op n)
    (hc : ∀ w ∈ bohr n, ∀ k : Fin n × Fin 3, Commute (sig k.1 k.2 w) X) :
    ∃ c : ℂ, X = c • (1 : Op n) := by
  apply localSpin_commutant (⟨n, hn⟩ : ℕ+) X
  intro a i
  rw [siteSpin, ← HeisenbergPort.pauliAt_eq_sitePauli]
  apply Commute.smul_left
  change Commute (@pauliAt n i a) X
  rw [← sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)]
  apply Commute.sum_left
  intro w hw'
  rw [← mission_bohr_component]
  apply hc w _ (i,a)
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  change w ∈ sectorFrequencies (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ)) at hw'
  have freqEq : sectorFrequencies (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ)) = bohr n := by
    rw [lev, bohr, HeisenbergPort.bohrFrequencies_subtype]
    rfl
  exact freqEq ▸ hw'
end PhaseDiagram
end
section
namespace DaviesPort.Covariance
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
end DaviesPort.Covariance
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
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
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
variable [FiniteDimensional ℂ V]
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
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card
private theorem spinZ_diag {n : ℕ} (i : Fin n) :
    spinAt i 2 = diagonal (fun b ↦ (1 / 2 : ℂ) - if b i = true then 1 else 0) := by
  ext b t
  by_cases h : b = t
  · subst t
    cases he : b i <;> norm_num [spinAt,siteOp,pauli,he,Matrix.smul_apply]
  · by_cases ho : ∀ j ≠ i, b j = t j
    · have hi : b i ≠ t i := by
        intro he; apply h; funext j; by_cases hj : j = i
        · simpa [hj] using he
        · exact ho j hj
      simp [spinAt,siteOp,pauli,h,hi,Matrix.smul_apply]
    · simp [spinAt,siteOp,ho,h]
theorem magnetization_diagonal (n : ℕ) :
    Stot n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  have hs : Stot n 2 = ∑ i, spinAt i 2 := by simp [Stot,spinAt_eq_half,Finset.smul_sum]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_eq, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount]
    ring
  · simp [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_ne _ he]
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort DaviesPort.SpinSymmetry
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram
private theorem permutation_commutes_H {n : ℕ} {Y : Op n} (hY : Y ∈ commSn n) :
    Y ∈ commH n := by
  apply permutation_sector_commutes
  rw [commSn, Submodule.mem_iInf] at hY
  intro i j _
  exact (sub_eq_zero.mp (show permU (Equiv.swap i j) * Y - Y * permU (Equiv.swap i j) = 0
    from hY (Equiv.swap i j))).symm
theorem oft_scalar_of_commuting_fixed {n : ℕ} (hn : 1 ≤ n) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (Y : Op n) (hY : Y ∈ commH n) (hL : LF β s f n Y = 0) :
    ∃ c : ℂ, Y = c • (1 : Op n) := by
  let B (w : ℝ) (j : Fin n × Fin 3) := sig j.1 j.2 w
  let W (w : ℝ) := oftKernel β s f w w * Real.exp (β*w/2)
  let Q (w : ℝ) (j : Fin n × Fin 3) := kmsNormSq β (MFHeisGibbs.comm (B w j) Y)
  have hp (w : ℝ) : 0 < W w := mul_pos (oft_diagonal_pos hβ hs hf w) (Real.exp_pos _)
  have hq (w j) : 0 ≤ Q w j := (missionKMSCore n β).re_inner_nonneg _
  have e := congrArg Complex.re (oft_commuting_bilinear_self hβ hs hf.1 Y hY)
  rw [hL, neg_zero, show kmsInner β Y 0 = 0 by simp [kmsInner],
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num] at e
  simp only [Complex.zero_re, Complex.re_ofReal_mul, Complex.re_sum] at e
  change 0 = 1/2 * ∑ w ∈ bohr n, ∑ j, W w * Q w j at e
  have hz := (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  apply scalar_of_commuting_components hn
  intro w hw j
  have hterm w j := mul_nonneg (hp w).le (hq w j)
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Finset.sum_nonneg fun j _ => hterm w j)).mp hz w hw
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm w j)).mp h₁ j (Finset.mem_univ _)
  have hzero := (mul_eq_zero.mp h₂).resolve_left (hp w).ne'
  change (kmsInner β (MFHeisGibbs.comm (B w j) Y) (MFHeisGibbs.comm (B w j) Y)).re = 0 at hzero
  rw [kmsInner_eq_gibbsKMS] at hzero
  exact sub_eq_zero.mp ((Papers.arxiv_2607_21798.gibbsKMS_self_re_eq_zero_iff (Hn_isHermitian n) β _).mp hzero)
theorem oft_magnetization_gap {n : ℕ} (hn : 2 ≤ n) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) :
    specGap (LF β s f n) ≤ (n : ℝ) / gibbsVar β (Stot n 2) := by
  let L := LF β s f n
  let V := commSn n
  have cov : ∀ π X, L (Delta 1 π X) = Delta 1 π (L X) := by
    have hF : PhaseCovariant (transF β s f n) := by rw [oft_transition]; exact frequency_transition_covariant _ n
    exact lindblad_covariant _ hF 1
  have inv : ∀ ⦃Y⦄, Y ∈ V → L Y ∈ V := fun {_} hy => covariant_preserves_commSn n L cov hy
  have hZ : Stot n 2 ∈ V := by
    change _ ∈ commSn n
    rw [commSn, Submodule.mem_iInf]
    intro π
    exact sub_eq_zero.mpr (permU_commutes_Stot π 2).eq
  have hne : Stot n 2 ≠ 0 := by
    intro he
    have e := congrFun (congrFun he (fun _ => false)) (fun _ => false)
    simp [magnetization_diagonal, downCount] at e
    omega
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have sym (Y : Op n) (hy : Y ∈ V) : star (kmsInner β Y (L Y)) = kmsInner β Y (L Y) := by
    have e := oft_commuting_bilinear_self hβ hs hf.1 Y (permutation_commutes_H hy)
    change inner ℂ Y (-(L Y)) = _ at e
    rw [inner_neg_right] at e
    have inner_real (A : Op n) : star (kmsInner β A A) = kmsInner β A A := by
      exact inner_conj_symm A A
    change star (inner ℂ Y (L Y)) = inner ℂ Y (L Y)
    rw [neg_eq_iff_eq_neg.mp e]
    have real_cast (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal _
    simp only [star_neg, star_mul', star_div₀, star_one, star_ofNat, star_sum, real_cast, inner_real]
  have ker (Y : Op n) (hy : Y ∈ V) (hL : L Y = 0) : kmsInner β Y (Stot n 2) = 0 := by
    obtain ⟨c,rfl⟩ := oft_scalar_of_commuting_fixed (by omega) hβ hs hf Y (permutation_commutes_H hy) hL
    change inner ℂ (c • (1 : Op n)) (Stot n 2) = 0
    rw [inner_smul_left]
    change _ * kmsInner β 1 (Stot n 2) = 0
    rw [kmsInner_one, DaviesPort.trace_gibbs_Stot_z, mul_zero]
  have trial := specGap_le_sector_trial β L V inv sym hZ hne ker
  have hnorm : 0 ≤ kmsNormSq β (Stot n 2) := (missionKMSCore n β).re_inner_nonneg _
  have varEq : gibbsVar β (Stot n 2) = kmsNormSq β (Stot n 2) := by
    simp [gibbsVar, DaviesPort.trace_gibbs_Stot_z]
  rw [varEq]
  exact trial.trans (div_le_div_of_nonneg_right (oft_magnetization_energy hβ hs hf) hnorm)
end PhaseDiagram
end
open MFHeisGibbs
theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 0 < s)
    (n : ℕ) (hn : 2 ≤ n) :
    dirichlet β (LF β s f n) (Stot n 2) ≤ (n : ℝ) ∧
    specGap (LF β s f n) ≤ (n : ℝ) / gibbsVar β (Stot n 2) :=
  ⟨PhaseDiagram.oft_magnetization_energy hβ hs hf, PhaseDiagram.oft_magnetization_gap hn hβ hs hf⟩
