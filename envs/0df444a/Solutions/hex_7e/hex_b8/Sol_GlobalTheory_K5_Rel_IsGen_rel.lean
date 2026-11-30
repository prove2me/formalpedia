-- Prove2me | solution 1 for GlobalTheory.K5.Rel.IsGen.rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:17.487932+00:00
-- url     : https://prove2.me/submissions/2fc01ae1-e229-4332-808f-4a4aaf0d23dd

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_64.hex_6b.Thm_GlobalTheory_K5_Rel_IsGen_tau_pow_zeta
import Theorems.hex_36.hex_53.Thm_GlobalTheory_K5_Rel_IsGen_tau_pow_qq
import Theorems.hex_0d.hex_7f.Thm_GlobalTheory_KumDlog_mem_Hinf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
namespace GlobalTheory.K5.Rel
namespace IsGen
theorem _root_.solution (h : IsGen T m s τ γ) : (τ ^ (1 + p ^ m) * γ)⁻¹ * (γ * τ) ∈ Hinf T := by
  refine mem_Hinf.2 fun n => ⟨?_, ?_⟩
  · rw [AlgEquiv.mul_apply]
    apply (τ ^ (1 + p ^ m) * γ).injective
    refine ((τ ^ (1 + p ^ m) * γ).apply_symm_apply _).trans ?_
    simp only [AlgEquiv.mul_apply, h.1, h.2.2.1, map_pow, h.tau_pow_zeta]
  · rw [AlgEquiv.mul_apply]
    apply (τ ^ (1 + p ^ m) * γ).injective
    refine ((τ ^ (1 + p ^ m) * γ).apply_symm_apply _).trans ?_
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h.2.1, h.2.2.2, map_mul, map_pow, h.2.2.1, h.2.2.2,
      h.tau_pow_qq, ← pow_mul, mul_comm (p ^ s)]
end IsGen
end GlobalTheory.K5.Rel
