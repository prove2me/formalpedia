-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.intAt_inv_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:13.562924+00:00
-- url     : https://prove2.me/submissions/bc4689f7-3c83-4259-b9a2-4585ed1be450

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_68.hex_8e.Thm_Formalism_IndefR_Seed_FrmC_val_nat_eq_one
import Theorems.hex_5c.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__Tame_val_nat_eq_one_5b47ed1a4a71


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
theorem _root_.solution (PP : HeightOneSpectrum (𝓞 E)) (p : ℕ) (h : ((p : ℕ) : 𝓞 E) ∉ PP.asIdeal) :
    IntAt PP ((p : E)⁻¹) := by
  unfold IntAt
  rw [map_inv₀, val_nat_eq_one PP p h, inv_one]
end Formalism.IndefR.Seed.FrmC
