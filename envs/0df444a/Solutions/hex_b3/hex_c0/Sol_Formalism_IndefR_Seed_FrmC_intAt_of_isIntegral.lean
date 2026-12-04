-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.intAt_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:18.837669+00:00
-- url     : https://prove2.me/submissions/37b1f982-24fb-4589-9693-df6472b67654

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_6f.hex_aa.Thm_Formalism_IndefR_Seed_FrmC_intAt_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (PP : HeightOneSpectrum (𝓞 E)) {x : E} (hx : IsIntegral ℤ x) : IntAt PP x := by
  obtain ⟨y, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E)).1 hx
  exact intAt_alg PP y
end Formalism.IndefR.Seed.FrmC
