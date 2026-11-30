-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.psi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:07.132443+00:00
-- url     : https://prove2.me/submissions/5ce4255f-3ba5-4b9f-966f-292a36623154

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_88.hex_f3.Thm_Formalism_L2_SG_Pf_unitaryCongruence_gmul_divN
import Theorems.hex_f3.hex_4b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ)
variable {ψ : I.E ⊗[I.F] Af I.F → ℂ} (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
  (hint : ∀ x ∈ IntAf I.F I.E, ψ x = 1)
include hadd hint
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution (hg : g ≠ 0) {c : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E) : ‖ψ (divN I g c)‖ = 1 := by
  have h : ψ (divN I g c) ^ g = 1 := by
    rw [← psi_pow I hadd hint g, gmul_divN I g hg]
    exact hint c hc
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hg).1 (by rw [← norm_pow, h, norm_one])
end Formalism.L2.SG.Pf.unitaryCongruence
