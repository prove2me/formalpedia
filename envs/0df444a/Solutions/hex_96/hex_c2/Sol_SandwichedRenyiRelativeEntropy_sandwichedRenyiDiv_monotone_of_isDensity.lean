-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_of_isDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:43:42.288309+00:00
-- url     : https://prove2.me/submissions/db378b73-4f53-4b56-8dfd-559bcdb25ea9

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Theorems.hex_f3.hex_ea.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone_of_isDensity
import Theorems.hex_07.hex_c4.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_eq_real_of_pd
import Theorems.hex_b6.hex_f0.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_isPositiveDefinite_certificate


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {α : ℝ}
    (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hρpd : ρ ∈ pdSetLM (ℋ := ℋ)) (hσpd : σ ∈ pdSetLM (ℋ := ℋ))
    (hΦρpd : Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦))
    (hΦσpd : Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦)) :
    sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤ sandwichedRenyiDiv α ρ σ := by
  have hα : 0 < α := by linarith
  have h := sandwichedRenyiDivNN_monotone_of_isDensity Φ hα_ge hα_ne1 hρ hσ
    ((pdSetLM_isPositiveDefinite_certificate σ).1 hσpd)
  rw [sandwichedRenyiDivNN_eq_real_of_pd hα hΦρpd hΦσpd,
    sandwichedRenyiDivNN_eq_real_of_pd hα hρpd hσpd] at h
  exact_mod_cast h
end SandwichedRenyiRelativeEntropy
