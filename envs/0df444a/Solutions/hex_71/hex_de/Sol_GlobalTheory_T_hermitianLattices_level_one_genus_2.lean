-- Prove2me | solution 2 for GlobalTheory.T.hermitianLattices_level_one_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:40:14.128703+00:00
-- url     : https://prove2.me/submissions/bbc836ba-4689-4400-8997-d3de773aa722

import Mathlib
import Definitions.hex_4d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenus
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenusStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_75.hex_1a.Thm_GlobalTheory_St_G_tlat_one_genus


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → TLat cm.sig J T f M → ∃ h : UPts cm.sig J (Ad F), ∀ x, (h⁻¹).1.1 *ᵥ x ∈ hat F L ↔ x ∈ hat F M := by
  first | exact @GlobalTheory.St.G.tlat_one_genus | exact GlobalTheory.St.G.tlat_one_genus | (intros; apply GlobalTheory.St.G.tlat_one_genus <;> assumption)
end _root_.GlobalTheory.T
