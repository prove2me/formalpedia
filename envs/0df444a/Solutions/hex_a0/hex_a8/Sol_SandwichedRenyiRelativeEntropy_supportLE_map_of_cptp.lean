-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.supportLE_map_of_cptp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:16.677123+00:00
-- url     : https://prove2.me/submissions/dbeef036-5566-4b69-b5cd-e313b1f044f0

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Theorems.hex_d7.hex_b6.Thm_QuantumChannel_nonneg_eq_zero_of_le_of_apply_eq_zero
import Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (h : SupportLE ρ σ) :
    SupportLE (Φ.toFun ρ) (Φ.toFun σ) := by
  intro x hx
  have hΦρ_nn : 0 ≤ Φ.toFun ρ :=
    map_nonneg Φ.toCompletelyPositiveMap hρ
  obtain ⟨lam, hlam_pos, hlam_le⟩ := nonneg_le_smul_of_suppLE hρ hσ h
  have hΦρ_le :
      Φ.toFun ρ ≤ (lam : ℂ) • Φ.toFun σ := by
    have h1 := map_nonneg Φ.toCompletelyPositiveMap (sub_nonneg.mpr hlam_le)
    rw [map_sub, map_smul] at h1
    exact sub_nonneg.mp h1
  exact QuantumChannel.nonneg_eq_zero_of_le_of_apply_eq_zero hΦρ_nn hΦρ_le (by
    rw [LinearMap.smul_apply, hx, smul_zero])
end SandwichedRenyiRelativeEntropy
