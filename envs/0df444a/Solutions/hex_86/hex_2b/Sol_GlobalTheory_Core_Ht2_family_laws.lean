-- Prove2me | solution 1 for GlobalTheory.Core.Ht2.family_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:35:39.300465+00:00
-- url     : https://prove2.me/submissions/94b4f7b6-2b39-4276-b66f-e2ead03977f5

import Mathlib
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColMatchAll
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_2e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZero
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLaws
import Theorems.hex_82.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_c9.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_standard_basis_ok_link
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_61.hex_ec.Thm_Formalism_L2_Ker_Base_vec_mem_ne
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_3a.hex_6a.Thm_GlobalTheory_Mem_ChiIdeal_isChi_chiId
import Theorems.hex_06.hex_17.Thm_GlobalTheory_Mem_Col2_AmbIn_ok_iff
import Theorems.hex_73.hex_15.Thm_GlobalTheory_Mem_NatEqui_eqP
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
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.NatFamily
theorem family : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ),
    IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → B.VecP χ ∧ B.LatAll ∧ ∀ a b, B.ThZeroMem a b := by
  intro D cc δ B χ hcc hδ hχ
  have h0 : δ ≠ 0 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_linkage_nonempty D cc δ B
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.standard_basis_ok_link D cc hcc δ hδ B
  refine ⟨fun N N' L L' hA => ?_, B.latAll hcc hδ h0, fun a b => B.thZeroMem hS a b⟩
  have hv := B.vec_mem_ne hcc hδ h0 hS χ hχ N N' L L' hA
  exact ⟨hv.1, hv.2, coef B hcc hδ hχ hA hv.1⟩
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Ht2
theorem solution : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (h : I.Ok) (hX : B.fields.Ok) (l : I.Laws)
    (Z : TC.Later B (I.cols l)), (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G).EqP I.chi ∧
      (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G).VecP I.chi := by
  intro B X I h _ l Z
  have hcc : TaylorLogMetric.IsCurveIdeal (assemble B (I.cols l) Z.W Z.V Z.S Z.N Z.G) ⊤ := ⟨top_ne_bot, by simp⟩
  have hδ := ((I.J.ok_iff B (I.cols l) Z.W Z.V Z.S Z.N Z.G).1 h.amb_ok).1
  have hχ : TaylorLogMetric.IsChi (assemble B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi := GlobalTheory.Mem.ChiIdeal.isChi_chiId _ _ I.C.isChi
  exact ⟨GlobalTheory.Mem.NatEqui.eqP _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ,
    (GlobalTheory.NatFamily.family _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ).1⟩
