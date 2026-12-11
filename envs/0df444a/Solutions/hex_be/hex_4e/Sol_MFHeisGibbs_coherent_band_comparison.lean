-- Prove2me | solution 1 for MFHeisGibbs.coherent_band_comparison
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:53:07.707962+00:00
-- url     : https://prove2.me/submissions/77e0fa7c-05d7-4351-aade-a0b02d611294

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
import Theorems.hex_90.hex_43.Thm_DaviesMFHeis_corollary_C_4

/-! Adapted from the accepted Proposition 1 proof (Formal Papers, PaperLib and Tau Ceti,
Apache 2.0). -/

noncomputable section
namespace CBCAux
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
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem herm_mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem herm_cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
end
section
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
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, herm_mul_cfc hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, herm_cfc_mul hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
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
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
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
omit [DecidableEq d] in
private theorem trace_comm_aux (H R X Y : Matrix d d ℂ) (hH : H.IsHermitian)
    (hc : R * H = H * R) :
    (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace := by
  have h1 : (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * R * (H * Y)).trace := by
    calc (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * (H * R) * Y).trace := by simp only [mul_assoc]
      _ = (R * Xᴴ * (R * H) * Y).trace := by rw [hc]
      _ = _ := by simp only [mul_assoc]
  have h2 : (R * (H * Xᴴ) * R * Y).trace = (R * Xᴴ * R * (Y * H)).trace := by
    calc (R * (H * Xᴴ) * R * Y).trace = ((R * H) * (Xᴴ * R * Y)).trace := by simp only [mul_assoc]
      _ = ((H * R) * (Xᴴ * R * Y)).trace := by rw [hc]
      _ = (R * (Xᴴ * R * Y) * H).trace := by rw [mul_assoc, Matrix.trace_mul_comm H]
      _ = _ := by simp only [mul_assoc]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, h1, h2]
private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  have hc : Commute (thermalWeight H (β / 2)) H := by
    unfold thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  rw [trace_comm_aux H _ X Y hH hc.eq]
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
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
private noncomputable def test {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]
private noncomputable def pairTerm {n : ℕ} (β : ℝ) (X A B : Op n) : ℂ :=
  test β X (Aᴴ * X * B) - (1/2 : ℂ) * (test β X (Aᴴ * B * X) + test β X (X * (Aᴴ * B)))
private theorem pair_diag {n : ℕ} (h : ℝ → ℂ) (β : ℝ) (X : Op n) (hx : X ∈ commH n)
    (i : Fin n) (a : Fin 3) :
    pairTerm β X (sigFilter h i a) (sigFilter h i a) =
      ∑ w ∈ bohr n, ((‖h w‖ ^ 2 : ℝ) : ℂ) * pairTerm β X (sig i a w) (sig i a w) := by
  classical
  let S := bohr n
  let F (w : ℝ) := sig i a w
  change pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) = _
  have expand :
      pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) =
      ∑ w ∈ S, ∑ v ∈ S, (conj (h w) * h v) * pairTerm β X (F w) (F v) := by
    simp only [pairTerm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    simp only [← Complex.star_def]
    ring
  rw [expand]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_eq_single w]
  · congr 1
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  · intro v hv hne
    obtain ⟨hg,hl,hr⟩ := offdiagonal_gain_loss β (pauli_frequency i a w) (pauli_frequency i a v) hx hne.symm
    change _ * (kmsInner β X _ - _ * (kmsInner β X _ + kmsInner β X _)) = _
    simp only [F] at *
    rw [hg, hl, hr]
    ring
  · exact fun hn => (hn hw).elim
private noncomputable def transitionTest {n : ℕ} (β : ℝ) (X : Op n) :
    Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun T := test β X (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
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
private theorem transition_single {n : ℕ} (β : ℝ) (X A : Op n) :
    transitionTest β X (sandwich A) = pairTerm β X A A := by
  change test β X (_ - _ • (_ + _)) = _
  simp [sandwich, conjMap, pairTerm, mul_assoc, mul_add]
theorem coherent_eq_davies_commuting {n : ℕ} (β : ℝ) (f : ℝ → ℂ)
    (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LC β f n) X = dirichlet β (LD β f n) X := by
  let h (w : ℝ) := f (β*w)
  have equal : transitionTest β X (transC h n) =
      transitionTest β X (transD (fun w => ‖h w‖^2) n) := by
    simp only [transC, transD, map_sum, map_smul, smul_eq_mul, transition_single,
      pair_diag h β X hx]
  change ((test β X) (-((LC β f n) X))).re = ((test β X) (-((LD β f n) X))).re
  rw [map_neg, map_neg]
  exact congrArg (fun z : ℂ => (-z).re) equal
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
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
end PhaseDiagram
end
section
open Set
namespace FiltAux
open MFHeisGibbs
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
end FiltAux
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
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798 FiltAux
open scoped Matrix
namespace PhaseDiagram
private theorem ld_as_davies (f : ℝ → ℂ) (β : ℝ) (n : ℕ) :
    LD β f n = DaviesMFHeis.daviesGen (Hn_isHermitian n) (fun w => ‖f (β*w)‖^2)
      (fun k : Fin n × Fin 3 => pauliAt k.1 k.2) := by
  change lindbladLinear n _ = _
  simp only [transD, map_sum, map_smul, lindbladLinear_sandwich, DaviesMFHeis.daviesGen, Fintype.sum_prod_type,
    bohr, sig, Finset.smul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private theorem ld_action (f : ℝ → ℂ) (β : ℝ) (n : ℕ) (Y : Op n) :
    LD β f n Y = ∑ w ∈ bohr n, (‖f (β*w)‖ ^ 2 : ℝ) •
      ∑ k : Fin n × Fin 3, let B := sig k.1 k.2 w
        Bᴴ * Y * B - (1/2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B)) := by
  rw [ld_as_davies]
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.dissipator, LinearMap.sum_apply, bohr,
    mul_assoc, sig]
  simp only [← Complex.ofReal_pow, Complex.coe_smul]
theorem filter_bilinear (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-LD β f n Y) = (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ((‖fTilde f (β*w)‖^2 : ℝ) : ℂ) * kmsInner β
        (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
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
  rw [ld_action, ← freqs]
  simp only [sig, mission_bohr_component, kmsInner_eq_gibbsKMS]
  exact Weighted.gibbsKMS_weighted_divergence (Hn n) hH J (Equiv.refl _) hJ
    (fun w => ‖f (β*w)‖^2) (fun w => ‖fTilde f (β*w)‖^2)
    (fTilde_rate f β) (fTilde_rate_reverse hf β) X Y
theorem filter_energy (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X : Op n) :
    dirichlet β (LD β f n) X = (1/2 : ℝ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ‖fTilde f (β*w)‖^2 * kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w) := by
  have h := congrArg Complex.re (filter_bilinear f hf β n X X)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [dirichlet, kmsNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using h
theorem filter_dirichlet_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ)
    (n : ℕ) (X : Op n) :
    cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
      dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X := by
  let N (w : ℝ) (k : Fin n × Fin 3) :=
    kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
  have hN (w k) : 0 ≤ N w k := (missionKMSCore n β).re_inner_nonneg _
  have rate (w : ℝ) :
      cStar f * ‖fTilde fM (β*w)‖^2 ≤ ‖fTilde f (β*w)‖^2 ∧
      ‖fTilde f (β*w)‖^2 ≤ ‖fTilde fM (β*w)‖^2 := by
    obtain ⟨hl, hu⟩ := rate_comparison hf (β*w)
    simp only [fTilde, norm_mul, mul_pow]
    rw [mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩
  rw [LDM, filter_energy fM metropolis_KMS.1, filter_energy f hf.1, mul_left_comm (cStar f)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp_rw [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).1 (hN w k)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).2 (hN w k)
end PhaseDiagram
end
end CBCAux

namespace CBCAux
namespace Band
open Matrix MFHeisGibbs DaviesMissionPort PhaseDiagram FiltAux

theorem sInf_le_sq {h : ℝ → ℂ} {β x : ℝ} (hx : x ∈ Set.Icc (-β) 0) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) ≤ ‖h x‖ ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨x, hx, rfl⟩

theorem rate_nonpos {h : ℝ → ℂ} {β x : ℝ} (hx : x ∈ Set.Icc (-β) 0) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) * ‖fTilde fM x‖ ^ 2 ≤ ‖fTilde h x‖ ^ 2 := by
  have h1 := sInf_le_sq (h := h) hx
  simp only [fTilde, norm_mul, mul_pow, fM, if_pos hx.2, norm_one, mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

theorem rate_band {h : ℝ → ℂ} (hh : KMSRel h) {β x : ℝ} (hx : |x| ≤ β) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) * ‖fTilde fM x‖ ^ 2 ≤ ‖fTilde h x‖ ^ 2 := by
  rcases le_total x 0 with h0 | h0
  · exact rate_nonpos ⟨by linarith [neg_abs_le x], h0⟩
  · rw [fTilde_norm_reflect hh x, fTilde_norm_reflect metropolis_KMS.1 x]
    exact rate_nonpos ⟨by linarith [le_abs_self x], by linarith⟩

theorem bohrComp_smul {n : ℕ} (c : ℂ) (A : Op n) (w : ℝ) :
    bohrComp (Hn_isHermitian n) (c • A) w = c • bohrComp (Hn_isHermitian n) A w := by
  simp only [bohrComp, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_ite, smul_zero]

theorem sig_band {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (a : Fin 3) {w : ℝ}
    (hw : sig i a w ≠ 0) : |w| ≤ 1 := by
  by_contra hlt
  apply hw
  have hs : bohrComp (Hn_isHermitian n) (DaviesMFHeis.spinAt i a) w = 0 := by
    by_contra h
    exact hlt (DaviesMFHeis.corollary_C_4 n hn i a w h)
  have hp : pauliAt i a = (2 : ℂ) • DaviesMFHeis.spinAt i a := by
    ext x y
    simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, pauliAt, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [sig, hp, bohrComp_smul, hs, smul_zero]

theorem main (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (hn : 2 ≤ n) (X : Op n) (hX : X ∈ commH n) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) * dirichlet β (LDM β n) X ≤
      dirichlet β (LC β h n) X := by
  rw [coherent_eq_davies_commuting β h X hX, LDM, filter_energy fM metropolis_KMS.1 β n X,
    filter_energy h hh β n X, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  by_cases hs : sig k.1 k.2 w = 0
  · simp [hs, kmsNormSq, kmsInner]
  · have hw := sig_band (by omega) k.1 k.2 hs
    have hbw : |β * w| ≤ β := by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_of_le_one_right hβ.le hw
    exact mul_le_mul_of_nonneg_right (rate_band hh hbw) ((missionKMSCore n β).re_inner_nonneg _)

end Band
end CBCAux

open MFHeisGibbs CBCAux

theorem solution (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (hn : 2 ≤ n) (X : Op n) (hX : X ∈ commH n) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) * dirichlet β (LDM β n) X ≤
      dirichlet β (LC β h n) X :=
  Band.main h hh β hβ n hn X hX
