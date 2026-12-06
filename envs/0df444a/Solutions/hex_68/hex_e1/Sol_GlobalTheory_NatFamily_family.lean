-- Prove2me | solution 1 for GlobalTheory.NatFamily.family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:35:37.658913+00:00
-- url     : https://prove2.me/submissions/233758b7-d900-412f-a5bc-279b52e84887

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaVectorFamilyOfCurveDatum
import Definitions.hex_ec.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqAndAlg
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_2e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZero
import Theorems.hex_82.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_c9.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_standard_basis_ok_link
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_61.hex_ec.Thm_Formalism_L2_Ker_Base_vec_mem_ne
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_11.hex_17.Thm_GlobalTheory_MomEq_eq_and_alg
import Theorems.hex_2d.hex_52.Thm_GlobalTheory_NatFamily_U_zero
import Theorems.hex_a3.hex_37.Thm_GlobalTheory_NatFamily_exists_taylor_ne
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_ProdThetaConj_taylor_const_mul
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_97.hex_db.Thm_GlobalTheory_TrueTheta_exists_family_of_curve
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.NatFamily
theorem coef {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ) {χ : IdE D → ℂ}
    (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : IsChi D χ) {N N' : ℕ}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hA : admitted D N N' L L')
    (hmem : B.eNat χ N N' L L' ∈ Th D B.tor L L') :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ CoefIn D (B.eNat χ N N' L L') M := by
  have hC : Crv D cc δ := ⟨hcc, hδ⟩
  obtain ⟨χ', e, -, hv, -⟩ := GlobalTheory.TrueTheta.exists_family_of_curve D cc δ hC
  obtain ⟨he, hne, M₀, hfd, hM₀⟩ := hv N N' L L' hA
  obtain ⟨hN, hN', hL, hL'⟩ := hA
  obtain ⟨c, hc⟩ := (GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hC N N'
    (La D (tor0 D cc δ) L L') (Or.inr ⟨L, L', hL, hL', rfl⟩)).1 _ hmem _ he hne
  have hdiff : Differentiable ℂ (e N N' L L') := he.1
  have htay : ∀ α, Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α = c * Formalism.MainNotions.TaylorLogMetric.taylor D (e N N' L L') α := by
    intro α
    rw [hc]
    exact GlobalTheory.ProdThetaConj.taylor_const_mul hdiff c α
  obtain ⟨α₀, hα₀⟩ := exists_taylor_ne D hdiff hne
  have halg : Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α₀ ∈ Qbar := by
    have h := (GlobalTheory.MomEq.eq_and_alg).2 D cc δ B χ hcc hδ hχ N N' L L' ⟨hN, hN', hL, hL'⟩ 0
      ⟨1, one_pos, by simp⟩ α₀
    rwa [U_zero] at h
  have hM₀Q : ∀ x ∈ M₀, x ∈ Qbar := by
    intro x hx
    rw [mem_algebraicClosure_iff]
    have : IsIntegral ℚ (⟨x, hx⟩ : M₀) := IsIntegral.of_finite ℚ _
    exact (IntermediateField.isIntegral_iff.1 this).isAlgebraic
  have hcQ : c ∈ Qbar := by
    have e1 : c = Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α₀ / Formalism.MainNotions.TaylorLogMetric.taylor D (e N N' L L') α₀ := by
      rw [htay, mul_div_cancel_right₀ _ hα₀]
    rw [e1]
    exact div_mem halg (hM₀Q _ (hM₀ α₀))
  have hcI : IsIntegral ℚ c := (mem_algebraicClosure_iff.1 hcQ).isIntegral
  haveI := IntermediateField.adjoin.finiteDimensional hcI
  refine ⟨M₀ ⊔ IntermediateField.adjoin ℚ {c}, inferInstance, fun α => ?_⟩
  rw [htay]
  exact mul_mem ((le_sup_right : IntermediateField.adjoin ℚ {c} ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ c))
    ((le_sup_left : M₀ ≤ _) (hM₀ α))
end GlobalTheory.NatFamily
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NatFamily
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ),
    IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → B.VecP χ ∧ B.LatAll ∧ ∀ a b, B.ThZeroMem a b := by
  intro D cc δ B χ hcc hδ hχ
  have h0 : δ ≠ 0 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_nonempty D cc δ B
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.standard_basis_ok_link D cc hcc δ hδ B
  refine ⟨fun N N' L L' hA => ?_, B.latAll hcc hδ h0, fun a b => B.thZeroMem hS a b⟩
  have hv := B.vec_mem_ne hcc hδ h0 hS χ hχ N N' L L' hA
  exact ⟨hv.1, hv.2, coef B hcc hδ hχ hA hv.1⟩
