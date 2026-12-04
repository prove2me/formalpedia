-- Prove2me | solution 1 for GlobalTheory.ConstLin.lieImg_iff_isLieComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:43.699287+00:00
-- url     : https://prove2.me/submissions/7624044f-d8e7-4faa-a5ab-095929700440

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Theorems.hex_bd.hex_2d.Thm_GlobalTheory_ConstLin_Thru_isZero
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ConstLin_Thru_isPull
import Theorems.hex_89.hex_bd.Thm_GlobalTheory_ConstLin_Thru_isAdd
import Theorems.hex_33.hex_60.Thm_GlobalTheory_ConstLin_dualMapR_over
import Theorems.hex_16.hex_59.Thm_GlobalTheory_ConstLin_exists_reads
import Theorems.hex_62.hex_be.Thm_GlobalTheory_ConstLin_lieImg_iff
import Theorems.hex_eb.hex_73.Thm_GlobalTheory_ConstLin_scale_dualMapR
import Theorems.hex_6e.hex_b8.Thm_GlobalTheory_ConstLin_chain
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_ArcTransport_GtRel_isAdd
import Theorems.hex_03.hex_bc.Thm_GlobalTheory_ArcTransport_GtRel_isZero
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_88.hex_59.Thm_GlobalTheory_FormalPoint_isPointOf_one
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_TorusCoord_IsPointOf_isPull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_isAdicComplete_map_of_finite
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory GlobalTheory.ConstLin
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory.ConstLin
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (m : ℕ) (cf : Fin m → A) (e : Fin m → Out.GtPt a.D₀ (epsR A)) (ν : Out.GtPt a.D₀ (epsR A)) (v : Fin m → (epsR (PowerSeries A) ⟶ W.t.G)) (w : epsR (PowerSeries A) ⟶ W.t.G), (∀ i, LieImg W (e i) (v i)) → GtComb cf e ν → (LieImg W ν w ↔ IsLieComb (fun i => PowerSeries.C (R := A) (cf i)) v w) := by
  intro hG E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W m cf e ν v w hv ⟨u, p, hu, h₀, hp, hν⟩
  subst hν
  choose rd hrd using exists_reads hG W
  let u' : Fin m → (epsR (PowerSeries A) ⟶ W.t.G) := fun i => scaleOver (PowerSeries.C (cf i)) ≫ v i
  have hu' : ∀ i, FormalPoint.IsPointOf W.P.U.toUnifPre (rd (u i)) (u' i) := fun i =>
    ((lieImg_iff W (hrd _) _).1 (hv i)).pull _ (Thru.isPull W.spec.1 (hrd (e i)) (hrd (u i))
      (scaleOver (PowerSeries.C (cf i))) (scale_dualMapR _ _) (hu i))
  have hs := chain (fun q x => FormalPoint.IsPointOf W.P.U.toUnifPre (rd q) x) m p u' 1
    (FormalPoint.isPointOf_one _ (Thru.isZero W.spec.1 (hrd _) h₀)) fun i y hy =>
      hy.mul hG (hu' i) (Thru.isAdd W.spec.1 hG W.spec.2.1 (dualMapR_over _) (hrd _) (hrd _) (hrd _) (hp i))
  rw [_root_.one_mul] at hs
  rw [lieImg_iff W (hrd _)]
  have := ConstTan.isLocalRing_dual (PowerSeries A)
  have : Module.Finite (PowerSeries A) (DualNumber (PowerSeries A)) :=
    inferInstanceAs (Module.Finite (PowerSeries A) (PowerSeries A × PowerSeries A))
  have := isAdicComplete_map_of_finite (Ideal.span {(PowerSeries.X : PowerSeries A)}) (DualNumber (PowerSeries A))
  refine ⟨fun h => ⟨u', fun i => rfl, h.unique hs⟩, fun ⟨u'', h₁, h₂⟩ => ?_⟩
  obtain rfl : u'' = u' := funext fun i => Over.OverMorphism.ext (h₁ i)
  rw [h₂]
  exact hs
end GlobalTheory.ConstLin
