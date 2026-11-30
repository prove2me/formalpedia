-- Prove2me | solution 1 for GlobalTheory.T.exists_uniformiserIdele_multiplicative_on_ideals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:50:46.908145+00:00
-- url     : https://prove2.me/submissions/7565fd6b-0fe0-4242-a1fb-e1bf4896a029

import Mathlib
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Theorems.hex_8b.hex_94.Thm_GlobalTheory_CMVal_IdealIdele_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], ∃ t : Ideal (𝓞 E) → (Af E)ˣ, t ⊤ = 1 ∧ (∀ I J, I ≠ ⊥ → J ≠ ⊥ → t (I * J) = t I * t J) ∧ (∀ v : HeightOneSpectrum (𝓞 E), t v.asIdeal = unifAt v) ∧ (∀ I, I ≠ ⊥ → modF (t I) = ((Ideal.absNorm I : ℕ) : ℝ)⁻¹) ∧ (∀ I, I ≠ ⊥ → ∀ w : HeightOneSpectrum (𝓞 E), Valued.v ((t I : Af E) w) ≤ 1 ∧ (w.asIdeal ∣ I → Valued.v ((t I : Af E) w) < 1) ∧ (¬ w.asIdeal ∣ I → (t I : Af E) w = 1)) ∧ (∀ I J, I ≠ ⊥ → J ≠ ⊥ → (∀ w, Valued.v ((t I : Af E) w) = Valued.v ((t J : Af E) w)) → I = J) ∧ ∀ z : (Af E)ˣ, (∀ w, Valued.v ((z : Af E) w) ≤ 1) → ∃ I, I ≠ ⊥ ∧ ∀ w, Valued.v ((t I : Af E) w) = Valued.v ((z : Af E) w) := by
  first | exact @GlobalTheory.CMVal.IdealIdele.main | exact GlobalTheory.CMVal.IdealIdele.main | (intros; apply GlobalTheory.CMVal.IdealIdele.main <;> assumption)
end _root_.GlobalTheory.T
