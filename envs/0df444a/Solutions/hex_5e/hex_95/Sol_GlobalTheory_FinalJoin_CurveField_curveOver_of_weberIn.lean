-- Prove2me | solution 1 for GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:16.361706+00:00
-- url     : https://prove2.me/submissions/5a0c6c07-4f78-461c-92af-1a28d33c0188

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Theorems.hex_30.hex_f4.Thm_GlobalTheory_FinalJoin_CurveField_exists_periodPair
import Theorems.hex_b6.hex_80.Thm_GlobalTheory_FinalJoin_CurveField_actsBy_of_dvd
import Theorems.hex_0b.hex_4b.Thm_GlobalTheory_CompRat_Weber_fixesCurve_of_weber
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_QuadraticZeta_exists_periodPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.CurveField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FinalJoin.CurveField
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (F : IntermediateField ℚ ℂ) (n : ℕ), 0 < n → (H.rt0 ∈ F → WeberIn H F n → CurveOver H F n) ∧ ∀ m, m ∣ n → CurveOver H F n → CurveOver H F m := by
  intro E _ _ _ H F n hn
  refine ⟨fun h0 hW τ hτ => ?_, fun m hm h τ hτ => ?_⟩
  · obtain ⟨L, hL⟩ := exists_periodPair H
    exact GlobalTheory.CompRat.Weber.fixesCurve_of_weber E H L n hn hL τ (hτ _ h0) (hτ _ (hW L hL).1)
      fun s hs => hτ _ ((hW L hL).2 s hs)
  · obtain ⟨C, ι, h'⟩ := h τ hτ
    exact ⟨C, ι, actsBy_of_dvd C τ ι hn hm _ h'⟩
end GlobalTheory.FinalJoin.CurveField
