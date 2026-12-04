-- Prove2me | solution 1 for GlobalTheory.CompModel.exists_frame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:56:59.944346+00:00
-- url     : https://prove2.me/submissions/ac27a071-c74c-41be-a523-ede1e1a75148

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_ad.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousOnHolomorphicFramedFamily
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponent
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IdemMulMemCusp
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Theorems.hex_b2.hex_73.Thm_GlobalTheory_CompModel_rdU_apply
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_SupGeneric_evR_of_frMap
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.CompModel
theorem _root_.solution {U : Formalism.L2.PjFree.Unf Xo c σ r} {h : GenFrEx Xo c} {k : U.Comp} {Z : Comp Xo c}
    (hk : CarriesGeneric U h k Z) : ∃ x ∈ (U.X k).dom, ∀ a n, ∀ f ∈ sec Xo c a n,
      (evC h Z f = 0 ↔ Formalism.L2.PjFree.rdU U f k x = 0) := by
  obtain ⟨hL, -, -, -⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨P, w, x, t, hw, ht⟩ := hk
  obtain ⟨-, -, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  refine ⟨x.1, x.2, fun a n f hf => ?_⟩
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  have e1 := GlobalTheory.SupGeneric.evR_of_frMap hL hf P hw
  have e2 := hL.wt a n f hf _ t _ _ (hL.test _ _) (hL.test _ _) ht
  have e3 := hL.wt a n f hf _ _ _ _ (hL.test _ _) (hL.test _ _) (hinv _ _ _ ht)
  rw [rdU_apply]
  change evR Xo c f (genFr h Z) = 0 ↔ evR Xo c f (U.un k x) = 0
  constructor
  · intro h0
    rw [e3, e1, h0, map_zero, mul_zero]
  · intro h0
    rw [h0, mul_zero, e1] at e2
    exact (map_eq_zero_iff P.toRingHom P.toRingHom.injective).1 e2
end GlobalTheory.CompModel
