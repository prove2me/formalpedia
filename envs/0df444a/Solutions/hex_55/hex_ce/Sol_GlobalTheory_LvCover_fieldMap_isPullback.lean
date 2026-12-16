-- Prove2me | solution 1 for GlobalTheory.LvCover.fieldMap_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:37.765594+00:00
-- url     : https://prove2.me/submissions/1c7eabaf-5a28-40fd-acc5-1c8f07ca0397

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_78.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDivides
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover
namespace GlobalTheory.LvCover
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} (Xo : Moduli D l) {c c' : Coeff l} (h : c.F ≤ c'.F) :
    IsPullback (fieldMap Xo h) (pullback.snd _ _) (pullback.snd _ _)
      (spMap (IntermediateField.inclusion h).toRingHom) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := Xo.s)
    (h₂₂ := spMap (IntermediateField.inclusion c.le).toRingHom) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have e : fieldMap Xo h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [e, GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm.spMap_inclusion_comp]
    exact IsPullback.of_hasPullback _ _
  · exact pullback.lift_snd _ _ _
end GlobalTheory.LvCover
