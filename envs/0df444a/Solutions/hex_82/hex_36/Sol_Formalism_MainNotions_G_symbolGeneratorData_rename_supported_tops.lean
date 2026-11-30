-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.rename_supported_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:46.070721+00:00
-- url     : https://prove2.me/submissions/ff68d764-6db2-4545-a9c7-0e3c07954146

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_aa.hex_5f.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_position_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {R : Type*} [CommRing R] {k : ℕ} (P : MvPolynomial (Fin (Mj F j) × Fin k) R) :
    OnTops F (rename (rho F j k) P) := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 (vars_rename (rho F j k) P hv)
  exact letter_enum_position_top F j u.1
end Formalism.MainNotions.G.symbolGeneratorData
