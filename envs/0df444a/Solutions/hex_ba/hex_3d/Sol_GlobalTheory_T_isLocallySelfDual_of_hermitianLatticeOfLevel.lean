-- Prove2me | solution 1 for GlobalTheory.T.isLocallySelfDual_of_hermitianLatticeOfLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:15:48.045217+00:00
-- url     : https://prove2.me/submissions/35ad316b-63ef-40e0-9a68-e7de252bef88

import Mathlib
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevel
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Theorems.hex_b1.hex_a5.Thm_GlobalTheory_St_G_selfDualAt_of_tLat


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∉ v.asIdeal → SelfDualAt cm.sig J v L := by
  first | exact @GlobalTheory.St.G.selfDualAt_of_tLat | exact GlobalTheory.St.G.selfDualAt_of_tLat | (intros; apply GlobalTheory.St.G.selfDualAt_of_tLat <;> assumption)
end _root_.GlobalTheory.T
