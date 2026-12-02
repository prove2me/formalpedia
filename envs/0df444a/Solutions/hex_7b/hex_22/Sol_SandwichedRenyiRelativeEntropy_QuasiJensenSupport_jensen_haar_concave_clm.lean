-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.QuasiJensenSupport.jensen_haar_concave_clm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:37:00.878629+00:00
-- url     : https://prove2.me/submissions/da53e2dc-1d58-4794-a62d-72125bca0736

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
import Theorems.hex_22.hex_f4.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_concavity_rightTwirl_quasi_invariant
import Theorems.hex_d6.hex_49.Thm_GeneralizedPerspectiveFunction_JointlyConcaveOn_le_map_integral
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
import Theorems.hex_77.hex_96.Thm_HaarUnitaryCLM_integrable_unitaryConj_tensor_right
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_5b.hex_c0.Thm_HaarUnitaryL_twirlRight_eq
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_84.hex_b9.Thm_SandwichedRenyiRelativeEntropy_continuousOn_rpow_nonneg
import Theorems.hex_dd.hex_3e.Thm_SandwichedRenyiRelativeEntropy_jointlyConcaveOn_sandwichedQuasi_re_pdSetLM
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
section RepresentationSupport
variable {ℋ : Type u} [Qudit ℋ]
private lemma rpow_toContinuousLinearMap (A : L ℋ) (p : ℝ) :
    (CFC.rpow A p).toContinuousLinearMap = CFC.rpow A.toContinuousLinearMap p := by
  let e := QuantumChannel.linearToContinuousEndStarAlgEquiv ℋ
  letI : IsScalarTower ℝ≥0 ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  letI : IsScalarTower ℝ≥0 ℂ (B ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let eNN : L ℋ ≃ₐ[ℝ≥0] B ℋ := e.toAlgEquiv.restrictScalars ℝ≥0
  change e (cfc (fun x : ℝ≥0 => x ^ p) A) = cfc (fun x : ℝ≥0 => x ^ p) (e A)
  by_cases hA : 0 ≤ A
  · have heA : (0 : B ℋ) ≤ e A := by
      exact (ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mp hA
    by_cases hf : ContinuousOn (fun x : ℝ≥0 => x ^ p) (spectrum ℝ≥0 A)
    · exact StarAlgHomClass.map_cfc (R := ℝ≥0) (S := ℂ) e _ A hf
        (StarAlgEquiv.isometry e).continuous hA heA
    · have hf' : ¬ ContinuousOn (fun x : ℝ≥0 => x ^ p)
          (spectrum ℝ≥0 (e A)) := by
        rw [show e A = eNN A from rfl, AlgEquiv.spectrum_eq eNN A]
        exact hf
      rw [cfc_apply_of_not_continuousOn A hf,
        cfc_apply_of_not_continuousOn (e A) hf', map_zero]
  · have heA : ¬ (0 : B ℋ) ≤ e A := by
      intro heA
      exact hA ((ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mpr heA)
    rw [cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate (e A) heA, map_zero]
private lemma rpow_toLinearMap (A : L ℋ) (p : ℝ) :
    ((CFC.rpow A.toContinuousLinearMap p : B ℋ) : L ℋ) =
      CFC.rpow A p := by
  simpa using (congrArg ContinuousLinearMap.toLinearMap
    (rpow_toContinuousLinearMap A p)).symm
private lemma rpow_clm_toLinearMap
    (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have hA : (A : L ℋ).toContinuousLinearMap = A := by
    ext x
    rfl
  simpa only [hA] using rpow_toLinearMap (A : L ℋ) p
private lemma sandwichedQuasi_eq_clm_direct
    (a : ℝ) (rho sigma : B ℋ) :
    sandwichedQuasi a (rho : L ℋ) (sigma : L ℋ) =
      Tr ((CFC.rpow
        (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
          CFC.rpow sigma ((1 - a) / (2 * a))) a :
            B ℋ) : L ℋ) := by
  rw [sandwichedQuasi_eq_direct]
  change Tr (CFC.rpow
      (CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a)) * (rho : L ℋ) *
        CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a))) a) =
    Tr ((CFC.rpow
      (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
        CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ)
  rw [rpow_clm_toLinearMap]
  change _ = Tr (CFC.rpow
    (((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ) *
      (rho : L ℋ) *
      ((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ)) a)
  rw [rpow_clm_toLinearMap]
end RepresentationSupport
private lemma sandwichedQuasi_re_continuousOn_nonneg {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (Function.uncurry (fun (ρ σ : B 𝒦) =>
      (sandwichedQuasi α (ρ : L 𝒦) (σ : L 𝒦)).re))
      ({A : B 𝒦 | (0 : B 𝒦) ≤ A} ×ˢ
        {A : B 𝒦 | (0 : B 𝒦) ≤ A}) := by
  set β : ℝ := (1 - α) / (2 * α) with hβ
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  set S : Set (B 𝒦) :=
    {A : B 𝒦 | (0 : B 𝒦) ≤ A} with hS
  have h_rpow_snd : ContinuousOn
      (fun p : B 𝒦 × B 𝒦 => CFC.rpow p.2 β)
      (S ×ˢ S) :=
    (continuousOn_rpow_nonneg hβ_nn).comp continuous_snd.continuousOn
      (fun _ hx => (Set.mem_prod.mp hx).2)
  have h_fst : ContinuousOn
      (fun p : B 𝒦 × B 𝒦 => p.1) (S ×ˢ S) :=
    continuous_fst.continuousOn
  have h_inner_cont :
      ContinuousOn (fun p : B 𝒦 × B 𝒦 =>
        CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β) (S ×ˢ S) :=
    (h_rpow_snd.mul h_fst).mul h_rpow_snd
  have h_inner_nn : ∀ p ∈ S ×ˢ S,
      (0 : B 𝒦) ≤ CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β := by
    rintro ⟨ρ, σ⟩ ⟨hρ, _hσ⟩
    have hP_sa : IsSelfAdjoint (CFC.rpow σ β) :=
      IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
    have h := star_left_conjugate_nonneg hρ (CFC.rpow σ β)
    rwa [hP_sa.star_eq] at h
  have h_pow_cont :
      ContinuousOn (fun p : B 𝒦 × B 𝒦 =>
        CFC.rpow (CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β) α) (S ×ˢ S) :=
    h_inner_cont.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) (f := (· ^ α))
      Filter.univ_mem (ha' := h_inner_nn)
      (hf := (NNReal.continuous_rpow_const hα0.le).continuousOn)
  have h_trace_cont : Continuous
      (fun A : B 𝒦 => (traceCLM A).re) :=
    Complex.continuous_re.comp traceCLM.continuous
  have hfinal :=
    h_trace_cont.comp_continuousOn h_pow_cont
  refine hfinal.congr ?_
  rintro ⟨ρ, σ⟩ ⟨_hρ, _hσ⟩
  simpa [hβ, traceCLM] using
    congrArg Complex.re (sandwichedQuasi_eq_clm_direct α ρ σ)
namespace QuasiJensenSupport
section JointlyConvexNonneg
attribute [local irreducible] quasiVar
end JointlyConvexNonneg
section JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi
private lemma sandwichedQuasi_re_jointlyConcave_nonneg {𝒦 : Type u} [Qudit 𝒦] [Nontrivial
  𝒦]
    {α : ℝ} (hα_ge : 1 / 2 ≤ α) (hα_lt : α < 1) :
    JointlyConcaveOn
      {A : B 𝒦 | (0 : B 𝒦) ≤ A}
      {A : B 𝒦 | (0 : B 𝒦) ≤ A}
      (fun ρ σ => (sandwichedQuasi (ℋ := 𝒦) α
        (ρ : L 𝒦) (σ : L 𝒦)).re) := by
  have hα0 : (0 : ℝ) < α := by linarith
  have hcont := sandwichedQuasi_re_continuousOn_nonneg (𝒦 := 𝒦) hα0 hα_lt.le
  have hpd : JointlyConcaveOn (pdSet (ℋ := 𝒦)) (pdSet (ℋ := 𝒦))
      (fun ρ σ => (sandwichedQuasi α (ρ : L 𝒦) (σ : L 𝒦)).re) := by
    intro ρ₁ ρ₂ σ₁ σ₂ θ hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
    exact jointlyConcaveOn_sandwichedQuasi_re_pdSetLM hα_ge hα_lt
      hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
  intro ρ₁ ρ₂ σ₁ σ₂ θ hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
  simp only [Set.mem_setOf_eq] at hρ₁ hρ₂ hσ₁ hσ₂
  -- Limit of `Re Q_α` at a non-negative pair, approached through pd perturbations `+ ε•1`.
  have key : ∀ a b : B 𝒦, (0 : B 𝒦) ≤ a →
      (0 : B 𝒦) ≤ b →
      Filter.Tendsto
        (fun ε : ℝ => (sandwichedQuasi α
          ((a + (ε : ℂ) • 1 : B 𝒦) : L 𝒦)
          ((b + (ε : ℂ) • 1 : B 𝒦) : L 𝒦)).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sandwichedQuasi α (a : L 𝒦) (b : L 𝒦)).re) := by
    intro a b ha hb
    have hcurve : Continuous (fun ε : ℝ => (a + (ε : ℂ) • 1, b + (ε : ℂ) • 1)) :=
      by fun_prop
    have h_into : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (a + (ε : ℂ) • 1, b + (ε : ℂ) • 1) ∈
          ({A : B 𝒦 | (0 : B 𝒦) ≤ A} ×ˢ
            {A : B 𝒦 | (0 : B 𝒦) ≤ A}) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      have hsmul : (0 : B 𝒦) ≤ (ε : ℂ) • (1 : B 𝒦) :=
        (IsStrictlyPositive.smul (RCLike.ofReal_pos.mpr hε') isStrictlyPositive_one).nonneg
      exact ⟨by simpa using add_nonneg ha hsmul, by simpa using add_nonneg hb hsmul⟩
    have h_tendsto_curve :
        Filter.Tendsto (fun ε : ℝ => (a + (ε : ℂ) • 1, b + (ε : ℂ) • 1))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin (a, b)
            ({A : B 𝒦 | (0 : B 𝒦) ≤ A} ×ˢ
              {A : B 𝒦 | (0 : B 𝒦) ≤ A})) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, h_into⟩
      have h0 : Filter.Tendsto (fun ε : ℝ => (a + (ε : ℂ) • 1, b + (ε : ℂ) • 1))
          (nhds (0 : ℝ)) (nhds (a, b)) := by
        have h := hcurve.tendsto 0; simpa using h
      exact h0.mono_left nhdsWithin_le_nhds
    have hcwa : Filter.Tendsto
        (Function.uncurry (fun ρ σ : B 𝒦 =>
          (sandwichedQuasi α (ρ : L 𝒦) (σ : L 𝒦)).re))
        (nhdsWithin (a, b)
          ({A : B 𝒦 | (0 : B 𝒦) ≤ A} ×ˢ
            {A : B 𝒦 | (0 : B 𝒦) ≤ A}))
        (nhds (sandwichedQuasi α (a : L 𝒦) (b : L 𝒦)).re) :=
      hcont (a, b) ⟨ha, hb⟩
    exact hcwa.comp h_tendsto_curve
  -- Non-negativity of the convex combinations.
  have hρc : (0 : B 𝒦) ≤ (1 - θ) • ρ₁ + θ • ρ₂ :=
    add_nonneg (smul_nonneg (by linarith) hρ₁) (smul_nonneg hθ0 hρ₂)
  have hσc : (0 : B 𝒦) ≤ (1 - θ) • σ₁ + θ • σ₂ :=
    add_nonneg (smul_nonneg (by linarith) hσ₁) (smul_nonneg hθ0 hσ₂)
  -- The perturbed convex combination equals the convex combination of perturbations.
  have hcombo : ∀ a₁ a₂ : B 𝒦, ∀ ε : ℝ,
      ((1 - θ) • a₁ + θ • a₂) + (ε : ℂ) • 1 =
        (1 - θ) • (a₁ + (ε : ℂ) • 1) + θ • (a₂ + (ε : ℂ) • 1) := by
    intro a₁ a₂ ε
    have h1 : ((1 - θ : ℝ)) • ((ε : ℂ) • (1 : B 𝒦)) +
        (θ : ℝ) • ((ε : ℂ) • (1 : B 𝒦)) =
        (ε : ℂ) • (1 : B 𝒦) := by
      rw [← add_smul]; norm_num
    simp only [smul_add]
    rw [show (1 - θ) • a₁ + (1 - θ) • (ε : ℂ) • 1 + (θ • a₂ + θ • (ε :
      ℂ) • 1) =
        ((1 - θ) • a₁ + θ • a₂) + ((1 - θ) • (ε : ℂ) • 1 + θ • (ε : ℂ)
          • 1) from by abel,
        h1]
  -- Pass the pd Jensen inequality to the limit `ε → 0⁺`.
  refine le_of_tendsto_of_tendsto
    (((key ρ₁ σ₁ hρ₁ hσ₁).const_smul (1 - θ)).add ((key ρ₂ σ₂ hρ₂
      hσ₂).const_smul θ))
    (key _ _ hρc hσc) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have perturbed_pd {A : B 𝒦} (hA : (0 : B 𝒦) ≤ A) :
      A + (ε : ℂ) • 1 ∈ pdSet (ℋ := 𝒦) := by
    apply (pdSet_membership_certificate _).2
    exact IsStrictlyPositive.nonneg_add hA
      (IsStrictlyPositive.smul (RCLike.ofReal_pos.mpr hε') isStrictlyPositive_one)
  have hj := hpd (perturbed_pd hρ₁) (perturbed_pd hρ₂)
    (perturbed_pd hσ₁) (perturbed_pd hσ₂) hθ0 hθ1
  rw [hcombo ρ₁ ρ₂ ε, hcombo σ₁ σ₂ ε]
  exact hj
end JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi quasiVar
private theorem concavity_integral_rightTwirl
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env] [Nontrivial ℋ_env]
    (X : L (𝒦 ⊗[ℂ] ℋ_env)) :
    (∫ u, concavityRightTwirlCLM X.toContinuousLinearMap u
      ∂(HaarUnitaryCLM.haarUnitary ℋ_env)) =
      (TensorProduct.map (traceOutRight X)
        ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env))).toContinuousLinearMap := by
  exact congrArg (fun A : L (𝒦 ⊗[ℂ] ℋ_env) => A.toContinuousLinearMap)
    (HaarUnitaryL.twirlRight_eq X)
private lemma concavity_tensorMap_eq_mul_clm
    {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
    (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    HaarUnitaryCLM.tensorMap A B =
      TensorCFC.rTensorContinuousStarAlgHom (ℋ₂ := ℋ₂) A *
        TensorCFC.lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) B := by
  change (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂)).toContinuousLinearMap =
    ((TensorCFC.rTensorStarAlgHom (ℋ₂ := ℋ₂)) (A : L ℋ₁) *
      (TensorCFC.lTensorStarAlgHom (ℋ₁ := ℋ₁)) (B : L ℋ₂)).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorCFC.map_eq_rTensor_mul_lTensor (A : L ℋ₁) (B : L ℋ₂))
private lemma concavity_tensorMap_eq_mul_comm_clm
    {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
    (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    HaarUnitaryCLM.tensorMap A B =
      TensorCFC.lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) B *
        TensorCFC.rTensorContinuousStarAlgHom (ℋ₂ := ℋ₂) A := by
  change (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂)).toContinuousLinearMap =
    ((TensorCFC.lTensorStarAlgHom (ℋ₁ := ℋ₁)) (B : L ℋ₂) *
      (TensorCFC.rTensorStarAlgHom (ℋ₂ := ℋ₂)) (A : L ℋ₁)).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorCFC.map_eq_lTensor_mul_rTensor (A : L ℋ₁) (B : L ℋ₂))
private lemma concavity_tensorMap_star_clm
    {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
    (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    star (HaarUnitaryCLM.tensorMap A B) =
      HaarUnitaryCLM.tensorMap (star A) (star B) := by
  rw [concavity_tensorMap_eq_mul_clm, star_mul]
  rw [← map_star (TensorCFC.lTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)) B,
    ← map_star (TensorCFC.rTensorContinuousStarAlgHom (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)) A]
  exact (concavity_tensorMap_eq_mul_comm_clm (star A) (star B)).symm
section JensenHaarCore
private lemma concavity_rightTwirl_nonneg
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    {X : B (𝒦 ⊗[ℂ] ℋ_env)} (hX : 0 ≤ X) (u : unitary (B ℋ_env)) :
    0 ≤ concavityRightTwirlCLM X u := by
  rw [concavityRightTwirlCLM]
  have h := star_left_conjugate_nonneg hX
    (star (HaarUnitaryCLM.tensorMap (1 : B 𝒦) (u : B ℋ_env)))
  have hstar := concavity_tensorMap_star_clm (1 : B 𝒦) (u : B ℋ_env)
  rw [star_one] at hstar
  rw [star_star] at h
  rwa [← hstar]
private lemma concavity_rightTwirl_jensen
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    [Nontrivial 𝒦] [Nontrivial ℋ_env] [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)]
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_lt : α < 1)
    (Xρ Xσ : L (𝒦 ⊗[ℂ] ℋ_env)) (hXρ : 0 ≤ Xρ) (hXσ : 0 ≤ Xσ)
    (hf : Integrable (fun u => (sandwichedQuasi α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))).re)
      (HaarUnitaryCLM.haarUnitary ℋ_env)) :
    (∫ u, (sandwichedQuasi α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))).re
      ∂(HaarUnitaryCLM.haarUnitary ℋ_env)) ≤
      (sandwichedQuasi α
        (TensorProduct.map (traceOutRight Xρ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))
        (TensorProduct.map (traceOutRight Xσ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))).re := by
  have hρc : 0 ≤ Xρ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff 0 Xρ.toContinuousLinearMap).mp hXρ
  have hσc : 0 ≤ Xσ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff 0 Xσ.toContinuousLinearMap).mp hXσ
  have hJ := GeneralizedPerspectiveFunction.JointlyConcaveOn.le_map_integral
    (E := B (𝒦 ⊗[ℂ] ℋ_env))
    (μ := HaarUnitaryCLM.haarUnitary ℋ_env)
    (g₁ := concavityRightTwirlCLM Xρ.toContinuousLinearMap)
    (g₂ := concavityRightTwirlCLM Xσ.toContinuousLinearMap)
    (convex_Ici (0 : B (𝒦 ⊗[ℂ] ℋ_env))) (convex_Ici (0 : B (𝒦 ⊗[ℂ] ℋ_env)))
    isClosed_Ici isClosed_Ici
    (sandwichedQuasi_re_jointlyConcave_nonneg hα_ge hα_lt)
    (sandwichedQuasi_re_continuousOn_nonneg (by linarith) hα_lt.le)
    (Filter.Eventually.of_forall (concavity_rightTwirl_nonneg hρc))
    (Filter.Eventually.of_forall (concavity_rightTwirl_nonneg hσc))
    (HaarUnitaryCLM.integrable_unitaryConj_tensor_right Xρ.toContinuousLinearMap)
    (HaarUnitaryCLM.integrable_unitaryConj_tensor_right Xσ.toContinuousLinearMap) hf
  rw [concavity_integral_rightTwirl Xρ, concavity_integral_rightTwirl Xσ] at hJ
  exact hJ
end JensenHaarCore
end QuasiJensenSupport
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar
namespace SandwichedRenyiRelativeEntropy.QuasiJensenSupport
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)]
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_lt : α < 1)
    (Xρ Xσ : L (𝒦 ⊗[ℂ] ℋ_env))
    (hXρ_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Xρ)
    (hXσ_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Xσ) :
    ((sandwichedQuasi α
        (TensorProduct.map (traceOutRight Xρ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))
        (TensorProduct.map (traceOutRight Xσ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))).re -
      (sandwichedQuasi α Xρ Xσ).re) * (α - 1) ≤ 0 := by
  have hinv := concavity_rightTwirl_quasi_invariant α Xρ Xσ
  have hf : Integrable (fun u => (sandwichedQuasi α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))).re)
      (HaarUnitaryCLM.haarUnitary ℋ_env) := by
    simp_rw [hinv]
    exact integrable_const _
  have hJ := concavity_rightTwirl_jensen hα_ge hα_lt Xρ Xσ hXρ_nn hXσ_nn hf
  simp_rw [hinv] at hJ
  rw [integral_const, probReal_univ, one_smul] at hJ
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hJ) (by linarith)
end SandwichedRenyiRelativeEntropy.QuasiJensenSupport
