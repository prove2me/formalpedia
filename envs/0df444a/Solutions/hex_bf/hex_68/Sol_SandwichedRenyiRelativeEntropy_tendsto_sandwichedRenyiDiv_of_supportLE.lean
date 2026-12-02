-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_of_supportLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:39:56.163354+00:00
-- url     : https://prove2.me/submissions/ecdb2dc0-64b4-4db5-bbcb-313b3343db5d

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Theorems.hex_c5.hex_1c.Thm_SandwichedRenyiRelativeEntropy_tendsto_continuousLinearMap_of_apply_orthonormalBasis
import Theorems.hex_89.hex_ce.Thm_SandwichedRenyiRelativeEntropy_tendsto_rpow_pair_coeff
import Theorems.hex_a1.hex_27.Thm_SandwichedRenyiRelativeEntropy_tendsto_singular_rpow_sq
import Theorems.hex_e2.hex_ed.Thm_SandwichedRenyiRelativeEntropy_rpow_conj_affine_apply_eigenbasis
import Theorems.hex_f3.hex_cc.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_suppLE
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_1c.hex_09.Thm_QuantumChannel_inner_apply_eq_zero_of_ker_le
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_84.hex_b9.Thm_SandwichedRenyiRelativeEntropy_continuousOn_rpow_nonneg
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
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
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
private lemma continuity_toCLM_toLinearMap
    {ℋ : Type u} [Qudit ℋ] (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
private lemma continuity_rpow_toContinuousLinearMap
    {ℋ : Type u} [Qudit ℋ] (A : L ℋ) (p : ℝ) :
    (CFC.rpow A p).toContinuousLinearMap = CFC.rpow A.toContinuousLinearMap p := by
  let e : L ℋ ≃⋆ₐ[ℂ] B ℋ :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := fun A => by
        rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        exact LinearMap.adjoint_toContinuousLinearMap A }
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
private lemma continuity_rpow_toLinearMap
    {ℋ : Type u} [Qudit ℋ] (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have h := continuity_rpow_toContinuousLinearMap (A : L ℋ) p
  rw [continuity_toCLM_toLinearMap] at h
  simpa using (congrArg ContinuousLinearMap.toLinearMap h).symm
private lemma continuity_sandwichedQuasi_eq_clm_direct
    {ℋ : Type u} [Qudit ℋ] (a : ℝ) (rho sigma : B ℋ) :
    sandwichedQuasi a (rho : L ℋ) (sigma : L ℋ) =
      Tr ((CFC.rpow
        (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
          CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ) := by
  rw [sandwichedQuasi_eq_direct]
  change Tr (CFC.rpow
      (CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a)) * (rho : L ℋ) *
        CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a))) a) =
    Tr ((CFC.rpow
      (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
        CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ)
  rw [continuity_rpow_toLinearMap]
  change _ = Tr (CFC.rpow
    (((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ) * (rho : L ℋ) *
      ((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ)) a)
  rw [continuity_rpow_toLinearMap]
private lemma rpow_conj_tendsto_of_suppLE
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α) {ρ σ : B ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE
      (ρ : L ℋ)
      (σ : L ℋ)) :
    Filter.Tendsto
      (fun ε : ℝ => CFC.rpow (σ + (ε:ℂ)•(1:B ℋ)) ((1-α)/(2*α)) * (ρ +
        (ε:ℂ)•(1:B ℋ))
        * CFC.rpow (σ + (ε:ℂ)•(1:B ℋ)) ((1-α)/(2*α)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (CFC.rpow σ ((1-α)/(2*α)) * ρ * CFC.rpow σ ((1-α)/(2*α)))) := by
  classical
  set β : ℝ := (1-α)/(2*α) with hβ
  have hαpos : 0 < α := by linarith
  have hβneg : β < 0 := by
    rw [hβ]; apply div_neg_of_neg_of_pos (by linarith) (by positivity)
  have h2β : (1:ℝ) + 2*β = 1/α := by rw [hβ]; field_simp; ring
  set n := Module.finrank ℂ ℋ with hn_def
  have hn : Module.finrank ℂ ℋ = n := rfl
  have hσ_pos : σ.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive σ).mp hσ
  have hσ_sym : σ.IsSymmetric := hσ_pos.isSymmetric
  have hρ_sym : ρ.IsSymmetric :=
    ((ContinuousLinearMap.nonneg_iff_isPositive ρ).mp hρ).isSymmetric
  set b := hσ_sym.eigenvectorBasis hn with hb
  set eig := hσ_sym.eigenvalues hn with heig
  have h_eig_nn : ∀ i, 0 ≤ eig i := fun i => hσ_pos.toLinearMap.nonneg_eigenvalues hn i
  have h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ):ℂ) • b i :=
    hσ_sym.apply_eigenvectorBasis hn
  change LinearMap.ker (σ : L ℋ) ≤ LinearMap.ker (ρ : L ℋ) at hsupp
  have h_supp_zero : ∀ i j, (eig i = 0 ∨ eig j = 0) → inner ℂ (b j) (ρ (b i)) =
    (0:ℂ) := by
    exact fun i j hij =>
      QuantumChannel.inner_apply_eq_zero_of_ker_le hρ_sym b eig h_eig_apply hsupp hij
  have hM0 : ∀ i, (CFC.rpow σ β * ρ * CFC.rpow σ β) (b i)
      = ∑ j, ((((eig i)^β * (eig j)^β : ℝ):ℂ) * inner ℂ (b j) (ρ (b i))) • b j := by
    intro i; simpa using rpow_conj_affine_apply_eigenbasis b hσ eig h_eig_apply β 1 0 i
  have hMε : ∀ (ε : ℝ), 0 < ε → ∀ i,
      (CFC.rpow (σ + (ε:ℂ)•(1:B ℋ)) β * (ρ + (ε:ℂ)•(1:B ℋ)) * CFC.rpow (σ +
        (ε:ℂ)•(1:B ℋ)) β) (b i)
      = (∑ j, ((((eig i+ε)^β * (eig j+ε)^β : ℝ):ℂ) * inner ℂ (b j) (ρ (b i))) • b j)
        + (((ε * ((eig i+ε)^β)^2 : ℝ)):ℂ) • b i := by
    intro ε hε i
    have hσε_nn : (0:B ℋ) ≤ σ + (ε:ℂ)•(1:B ℋ) :=
      add_nonneg hσ (smul_nonneg (Complex.zero_le_real.mpr hε.le) zero_le_one)
    have hσε_app : ∀ k, (σ + (ε:ℂ)•(1:B ℋ)) (b k) = ((eig k + ε : ℝ):ℂ) • b
      k := by
      intro k
      rw [ContinuousLinearMap.add_apply, h_eig_apply k, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, ← add_smul]
      push_cast; ring_nf
    simpa using rpow_conj_affine_apply_eigenbasis b hσε_nn
      (fun k => eig k + ε) hσε_app β 1 ε i
  have h_eig_tendsto : ∀ k,
      Filter.Tendsto (fun ε : ℝ => eig k + ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (eig k)) := by
    intro k
    have hcont : Continuous (fun ε : ℝ => eig k + ε) := by fun_prop
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hextra : ∀ i, Filter.Tendsto (fun ε : ℝ => (((ε * ((eig i+ε)^β)^2 : ℝ)) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro i
    simpa using tendsto_singular_rpow_sq
      (β := β) (γ := 1 / α) (cσ := 1) (cρ := 1)
      (by linarith [hβneg]) h2β (one_div_pos.mpr hαpos) one_pos zero_le_one
      (fun ε => eig i + ε)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        linarith [h_eig_nn i])
  have key : ∀ i, Filter.Tendsto
      (fun ε : ℝ => (CFC.rpow (σ + (ε:ℂ)•(1:B ℋ)) β * (ρ + (ε:ℂ)•(1:B ℋ)) *
        CFC.rpow (σ +
        (ε:ℂ)•(1:B ℋ)) β) (b i))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((CFC.rpow σ β * ρ * CFC.rpow σ β) (b i))) := by
    intro i
    rw [hM0 i]
    have hEq : (fun ε : ℝ => (CFC.rpow (σ + (ε:ℂ)•(1:B ℋ)) β * (ρ +
      (ε:ℂ)•(1:B ℋ)) * CFC.rpow (σ
      + (ε:ℂ)•(1:B ℋ)) β) (b i))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε => (∑ j, ((((eig i+ε)^β * (eig j+ε)^β : ℝ):ℂ) * inner ℂ (b j) (ρ
          (b i))) • b j)
          + (((ε * ((eig i+ε)^β)^2 : ℝ)):ℂ) • b i) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hMε ε hε i
    refine Filter.Tendsto.congr' hEq.symm ?_
    rw [show (∑ j, ((((eig i)^β * (eig j)^β : ℝ):ℂ) * inner ℂ (b j) (ρ (b i))) • b j)
        = (∑ j, ((((eig i)^β * (eig j)^β : ℝ):ℂ) * inner ℂ (b j) (ρ (b i))) • b j)
          + (0:ℋ) from
        (add_zero _).symm]
    apply Filter.Tendsto.add
    · apply tendsto_finset_sum
      intro j _
      by_cases hzero : eig i = 0 ∨ eig j = 0
      · have hin0 := h_supp_zero i j hzero
        rw [hin0]
        simp only [mul_zero, zero_smul]
        exact tendsto_const_nhds
      · obtain ⟨hi, hj⟩ := not_or.mp hzero
        have hsc : Filter.Tendsto (fun ε : ℝ => ((((eig i+ε)^β * (eig j+ε)^β :
          ℝ)):ℂ) * inner ℂ
          (b j) (ρ (b i)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (((((eig i)^β * (eig j)^β : ℝ)):ℂ) * inner
              ℂ (b j)
              (ρ (b i)))) := by
          simpa using tendsto_rpow_pair_coeff
            (μ := eig) (ν := fun ε k => eig k + ε) h_eig_tendsto
            (fun _ : ℝ => (1 : ℂ)) tendsto_const_nhds hi hj
            (inner ℂ (b j) (ρ (b i)))
        exact hsc.smul_const (b j)
    · rw [show (0:ℋ) = (0:ℂ) • b i from (zero_smul ℂ (b i)).symm]
      exact (hextra i).smul_const (b i)
  exact tendsto_continuousLinearMap_of_apply_orthonormalBasis b _ _ key
private lemma sandwichedQuasi_tendsto_of_suppLE
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α)
    {ρ σ : (ℋ →L[ℂ] ℋ)} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE
      (ρ : L ℋ)
      (σ : L ℋ)) :
    Filter.Tendsto
      (fun ε : ℝ => sandwichedQuasi α
        ((ρ + (ε : ℂ) • (1 : (ℋ →L[ℂ] ℋ)) : ℋ →L[ℂ] ℋ) : L ℋ)
        ((σ + (ε : ℂ) • (1 : (ℋ →L[ℂ] ℋ)) : ℋ →L[ℂ] ℋ) : L ℋ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sandwichedQuasi α
        (ρ : L ℋ)
        (σ : L ℋ))) := by
  have hαpos : 0 < α := by linarith
  set β : ℝ := (1-α)/(2*α) with hβ
  have hM := rpow_conj_tendsto_of_suppLE hα_gt hρ hσ hsupp
  have hMnn : ∀ A B : (ℋ →L[ℂ] ℋ), 0 ≤ B → (0:(ℋ →L[ℂ] ℋ)) ≤ CFC.rpow A
    β * B * CFC.rpow A β :=
    fun A B hB => conjugate_nonneg_of_nonneg hB CFC.rpow_nonneg
  have hcont : ContinuousWithinAt (fun X : (ℋ →L[ℂ] ℋ) =>
      traceCLM (CFC.rpow X α))
      {X : (ℋ →L[ℂ] ℋ) | 0 ≤ X}
      (CFC.rpow σ β * ρ * CFC.rpow σ β) := by
    have h1 : ContinuousOn (fun X : (ℋ →L[ℂ] ℋ) => CFC.rpow X α) {X : (ℋ →L[ℂ]
      ℋ) | 0 ≤ X} :=
      continuousOn_rpow_nonneg (le_of_lt hαpos)
    have h2 : Continuous (fun A : (ℋ →L[ℂ] ℋ) => traceCLM A) :=
      traceCLM.continuous
    exact (h2.comp_continuousOn h1).continuousWithinAt (hMnn σ ρ hρ)
  have hMwithin : Filter.Tendsto
      (fun ε : ℝ => CFC.rpow (σ+(ε:ℂ)•(1:(ℋ →L[ℂ] ℋ))) β *
        (ρ+(ε:ℂ)•(1:(ℋ →L[ℂ] ℋ))) * CFC.rpow
        (σ+(ε:ℂ)•(1:(ℋ →L[ℂ] ℋ))) β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (CFC.rpow σ β * ρ * CFC.rpow σ β) {X : (ℋ →L[ℂ] ℋ) | 0 ≤ X}) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hM, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε1 : (0:(ℋ →L[ℂ] ℋ)) ≤ (ε:ℂ)•(1:(ℋ →L[ℂ] ℋ)) :=
      smul_nonneg (Complex.zero_le_real.mpr (le_of_lt hε)) zero_le_one
    exact hMnn _ _ (add_nonneg hρ hε1)
  have hcomp := Filter.Tendsto.comp hcont hMwithin
  rw [hβ] at hcomp
  have hfun :
      (fun ε : ℝ => sandwichedQuasi α
        (ContinuousLinearMap.toLinearMap
          (ρ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)))
        (ContinuousLinearMap.toLinearMap
          (σ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)))) =
      (fun ε : ℝ => traceCLM (CFC.rpow
        (CFC.rpow (σ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)) ((1 - α) / (2 * α)) *
          (ρ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)) *
          CFC.rpow (σ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)) ((1 - α) / (2 * α))) α)) := by
    funext ε
    simpa [traceCLM] using
      (continuity_sandwichedQuasi_eq_clm_direct α
        (ρ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ))
        (σ + (ε : ℂ) • (1 : ℋ →L[ℂ] ℋ)))
  have hlim : sandwichedQuasi α
      (ContinuousLinearMap.toLinearMap ρ)
      (ContinuousLinearMap.toLinearMap σ) =
      traceCLM (CFC.rpow
        (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
          CFC.rpow σ ((1 - α) / (2 * α))) α) :=
    by simpa [traceCLM] using
      (continuity_sandwichedQuasi_eq_clm_direct α ρ σ)
  rw [hfun, hlim]
  exact hcomp
private lemma trace_tendsto_perturbed
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    (ρ : L ℋ) :
    Filter.Tendsto
      (fun ε : ℝ => Tr (ρ + (ε : ℂ) • (1 : L ℋ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Tr ρ)) := by
  have hpath : Filter.Tendsto
      (fun ε : ℝ => ρ + (ε : ℂ) • (1 : L ℋ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ) := by
    have hcont : Continuous
        (fun ε : ℝ => ρ + (ε : ℂ) • (1 : L ℋ)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htrace : Continuous (fun A : L ℋ => Tr A) := by fun_prop
  exact (htrace.tendsto ρ).comp hpath
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ)
    (hρ0 : ρ ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ => sandwichedRenyiDiv α
        (ρ + (ε : ℂ) • (1 : L ℋ))
        (σ + (ε : ℂ) • (1 : L ℋ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sandwichedRenyiDiv α ρ σ)) := by
  unfold sandwichedRenyiDiv
  have h_tr : (Tr ρ).re ≠ 0 :=
    ne_of_gt (QuantumEntropy.trace_re_pos_of_ne_zero hρ hρ0)
  have h_Q : (sandwichedQuasi α ρ σ).re ≠ 0 :=
    sandwichedQuasi_re_ne_zero_of_suppLE hα_gt hρ hσ hsupp hρ0
  -- (1) `Q_α(ρ+εI ‖ σ+εI) → Q_α(ρ ‖ σ)` as ε → 0+ (deep step under `SupportLE`).
  have hQ : Filter.Tendsto
      (fun ε : ℝ =>
        (sandwichedQuasi α
          (ρ + (ε : ℂ) • (1 : L ℋ))
          (σ + (ε : ℂ) • (1 : L ℋ))).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sandwichedQuasi α ρ σ).re) := by
    have hρc : (0 : B ℋ) ≤ ρ.toContinuousLinearMap :=
      (ContinuousLinearMap.coe_le_coe_iff _ _).mp (by simpa using hρ)
    have hσc : (0 : B ℋ) ≤ σ.toContinuousLinearMap :=
      (ContinuousLinearMap.coe_le_coe_iff _ _).mp (by simpa using hσ)
    have hQ_C := sandwichedQuasi_tendsto_of_suppLE hα_gt hρc hσc hsupp
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hQ_C
  -- (2) `Tr(ρ+εI) → Tr ρ` (immediate, linear).
  have hT : Filter.Tendsto
      (fun ε : ℝ => (Tr (ρ + (ε : ℂ) • (1 : L ℋ))).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Tr ρ).re) :=
    (Complex.continuous_re.tendsto _).comp (trace_tendsto_perturbed (ℋ := ℋ) ρ)
  -- (3)+(4) Quotient and `log`: continuous since both limits are nonzero.
  exact ((Real.continuousAt_log (div_ne_zero h_Q h_tr)).tendsto.comp
    (Filter.Tendsto.div hQ hT h_tr)).const_mul _
end SandwichedRenyiRelativeEntropy
