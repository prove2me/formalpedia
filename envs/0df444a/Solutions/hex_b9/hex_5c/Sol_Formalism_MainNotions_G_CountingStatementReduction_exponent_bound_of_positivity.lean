-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.exponent_bound_of_positivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:52:48.034013+00:00
-- url     : https://prove2.me/submissions/8513fee6-b506-48a3-86c5-c342c25f6bcd

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_11.hex_0e.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_poly
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) (X : flipOneThree.Inst)
    (h1 : adm1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X) : adm3 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X := by
  intro hH LL hLL j hj la _
  have : CharZero (KK X.O) := dvr_fraction_field_char_zero X.std.1.prime X.setting
  obtain ⟨⟨e', he'⟩, hall⟩ := ((h1 hH LL hLL).1 j hj).2
    {fun a : Fin (X.r - 1) => la (Fin.castLE (Nat.sub_le X.r 1) a)}
  obtain ⟨-, hint, -⟩ := hall e' he'
  obtain ⟨P, hPP, hr, hk, hadj, hPe⟩ := ext_poly D (K := KK X.O) (⟨LL.vec⟩ : Letters (Fin (2 * X.s + 1)))
    {i : Fin (2 * X.s + 1) | (i : ℕ) < j} (Fin.castLE (Nat.sub_le X.r 1)) (Fin.castLE_injective _) la e' he'
  refine ⟨P, hPP, hr, hk, hadj, fun F hF hFi hFw => ?_⟩
  rw [hPe F hFw]
  exact hint F hF hFi
end Formalism.MainNotions.G.CountingStatementReduction
