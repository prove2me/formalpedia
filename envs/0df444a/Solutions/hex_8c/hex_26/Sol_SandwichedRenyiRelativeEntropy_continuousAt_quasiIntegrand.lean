-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.continuousAt_quasiIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:17.089016+00:00
-- url     : https://prove2.me/submissions/d4a92dd9-7312-41e3-8540-f7019b3d8008

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_c3.hex_59.Thm_CFC_continuous_rpow_exponent
import Theorems.hex_ea.hex_7e.Thm_CFC_rpow_eq_normedSpace_exp_smul_log
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
import Theorems.hex_5d.hex_03.Thm_QuantumState_continuous_normedSpace_exp
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : B ℋ}
    (hρ : ρ ∈ pdSet (ℋ := ℋ)) (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ
                * CFC.rpow σ ((1 - p.1) / (2 * p.1))) p.2
            * CFC.log (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ
                * CFC.rpow σ ((1 - p.1) / (2 * p.1))) : B ℋ) : L ℋ)).re)
      (1, 1) := by
  set K : ℝ → B ℋ := fun α =>
    CFC.rpow σ ((1 - α) / (2 * α)) * ρ * CFC.rpow σ ((1 - α) / (2 * α)) with hKdef
  have hKpd : ∀ α, K α ∈ pdSet (ℋ := ℋ) := by
    intro α
    rw [hKdef]
    have hPsp : IsStrictlyPositive (CFC.rpow σ ((1 - α) / (2 * α))) := by
      rw [CFC.rpow_eq_pow]
      exact IsStrictlyPositive.rpow σ ((1 - α) / (2 * α))
        (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ)
    apply (pdSet_membership_certificate _).2
    change IsStrictlyPositive (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
      CFC.rpow σ ((1 - α) / (2 * α)))
    exact ⟨conjugate_nonneg_of_nonneg (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
      hρ).nonneg
        CFC.rpow_nonneg,
      ((hPsp.isUnit.mul (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
        hρ).isUnit).mul hPsp.isUnit)⟩
  have hKsp : ∀ α, IsStrictlyPositive (K α) := fun α =>
    GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet (hKpd α)
  have hc : ContinuousAt (fun α : ℝ => (1 - α) / (2 * α)) 1 := by
    apply ContinuousAt.div <;> [fun_prop; fun_prop; norm_num]
  have hrpow : ContinuousAt (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) 1 :=
    (CFC.continuous_rpow_exponent (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
      hσ)).continuousAt.comp hc
  have hK : ContinuousAt K 1 := (hrpow.mul continuousAt_const).mul hrpow
  have hmemS : ∀ α, K α ∈ {a : B ℋ | IsSelfAdjoint a ∧ IsUnit a} := fun α =>
    ⟨(hKsp α).1.isSelfAdjoint, (hKsp α).2⟩
  have hlogK : ContinuousAt (fun α => CFC.log (K α)) 1 := by
    have htend : Filter.Tendsto K (𝓝 1)
        (𝓝[{a : B ℋ | IsSelfAdjoint a ∧ IsUnit a}] (K 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hK
        (Filter.Eventually.of_forall hmemS)
    exact (CFC.continuousOn_log (K 1) (hmemS 1)).tendsto.comp htend
  have hfeq : (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (K p.1) p.2 * CFC.log (K p.1) : B ℋ) : L ℋ)).re)
      = (fun p : ℝ × ℝ =>
          (Tr ((NormedSpace.exp (p.2 • CFC.log (K p.1)) *
            CFC.log (K p.1) : B ℋ) : L ℋ)).re) := by
    funext p; rw [CFC.rpow_eq_normedSpace_exp_smul_log (hKsp p.1)]
  change ContinuousAt (fun p : ℝ × ℝ =>
    (Tr ((CFC.rpow (K p.1) p.2 * CFC.log (K p.1) : B ℋ) : L ℋ)).re) (1, 1)
  rw [hfeq]
  have h1 : ContinuousAt (fun p : ℝ × ℝ => CFC.log (K p.1)) (1, 1) :=
    ContinuousAt.comp (g := fun α => CFC.log (K α)) (f := Prod.fst)
      (x := ((1 : ℝ), (1 : ℝ))) hlogK continuousAt_fst
  exact QuantumState.continuous_re_trace.continuousAt.comp
    ((QuantumState.continuous_normedSpace_exp.continuousAt.comp
      (continuousAt_snd.smul h1)).mul h1)
end SandwichedRenyiRelativeEntropy
