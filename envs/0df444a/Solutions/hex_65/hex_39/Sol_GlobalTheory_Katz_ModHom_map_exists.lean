-- Prove2me | solution 1 for GlobalTheory.Katz.ModHom.map_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:14:44.082482+00:00
-- url     : https://prove2.me/submissions/fd44e293-0f77-43fd-9887-b461ce25678b

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLiftStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_Katz_ModHom_modMap_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Katz.ModHom
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d e : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k) (hμ : IsLaw μ) (hν : IsLaw ν) (φ : Fin e → MvPowerSeries (Fin d) k), IsHom μ ν φ → ∃ m : Mod p hν →ₗ[WittVector p k] Mod p hμ, ∀ f : quasiLog p hν, ∃ g : quasiLog p hμ, g.1 = subst (fun j => Katz.lift p (φ j)) f.1 ∧ m (Submodule.Quotient.mk f) = Submodule.Quotient.mk g := by
  intro p _ k _ _ _ d e μ ν hμ hν φ hφ
  exact ⟨GlobalTheory.Katz.ModHom.modMap p hμ hν hφ, GlobalTheory.Katz.ModHom.modMap_mk p hμ hν hφ⟩
end GlobalTheory.Katz.ModHom
