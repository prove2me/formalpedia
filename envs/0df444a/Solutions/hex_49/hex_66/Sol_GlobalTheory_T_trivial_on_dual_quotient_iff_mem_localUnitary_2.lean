-- Prove2me | solution 2 for GlobalTheory.T.trivial_on_dual_quotient_iff_mem_localUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:05.400992+00:00
-- url     : https://prove2.me/submissions/e3d4f96d-c099-4b64-a04c-a9b086c11881

import Mathlib
import Definitions.hex_45.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitary
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_48.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitaryStatement
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_St_G_FunFix_trivial_iff_mem_Uloc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (bad : Set (HeightOneSpectrum (𝓞 F))) (S : StepLevel F E cm.sig J T f bad), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∀ y ∈ levelVL cm.sig J v S.Lb, (∀ x ∈ loc v (dualL cm.sig J S.Lb), (y.1 - 1) *ᵥ x ∈ loc v S.Lb) ↔ y ∈ S.Uloc v := by
  first | exact @GlobalTheory.St.G.FunFix.trivial_iff_mem_Uloc | exact GlobalTheory.St.G.FunFix.trivial_iff_mem_Uloc | (intros; apply GlobalTheory.St.G.FunFix.trivial_iff_mem_Uloc <;> assumption)
end _root_.GlobalTheory.T
