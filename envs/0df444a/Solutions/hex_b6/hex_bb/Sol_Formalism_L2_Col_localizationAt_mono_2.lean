-- Prove2me | solution 2 for Formalism.L2.Col.localizationAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:03:00.08076+00:00
-- url     : https://prove2.me/submissions/8b202161-4e71-492d-822b-9a541520ee78

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {A B : Submodule (𝓞 E) (Sp E n)} (h : A ≤ B) :
    localization₂ P.asIdeal A ≤ localization₂ P.asIdeal B := by
  rintro x ⟨s, hs, hx⟩
  exact ⟨s, hs, h hx⟩
end Formalism.L2.Col
