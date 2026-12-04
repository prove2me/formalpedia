-- Prove2me | solution 1 for GlobalTheory.ConstLie.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:29.049387+00:00
-- url     : https://prove2.me/submissions/790fe2d6-62c8-4090-bd4c-2d83bccd65be

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_ConstLie_exists_isPullGt
import Theorems.hex_2c.hex_ec.Thm_GlobalTheory_ConstLie_isZero_iff_zeroAlong
import Theorems.hex_e4.hex_a7.Thm_GlobalTheory_ConstLie_isZero_iff_eq_one
import Theorems.hex_79.hex_59.Thm_GlobalTheory_ConstLie_Through_zeroAlong_iff
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_71.hex_19.Thm_GlobalTheory_ConstLie_lieImg_of_isPointOf
import Theorems.hex_10.hex_75.Thm_GlobalTheory_ConstLie_eq_of_lieImg
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_ConstPoint_exists_gtPt_through
import Theorems.hex_81.hex_22.Thm_GlobalTheory_ConstTan_dualMapR_inl
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_FormalPoint_existsUnique_isPointOf
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_isAdicComplete_map_of_finite
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
namespace GlobalTheory.ConstLie
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (ν : Out.GtPt a.D₀ (epsR A)), (∃! v : epsR (PowerSeries A) ⟶ W.t.G, LieImg W ν v) ∧ ∀ v, LieImg W ν v → (GtTanR ν ↔ IsTangent v) := by
  intro hG E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W ν
  have := isLocalRing_dual (PowerSeries A)
  have : Module.Finite (PowerSeries A) (DualNumber (PowerSeries A)) :=
    inferInstanceAs (Module.Finite (PowerSeries A) (PowerSeries A × PowerSeries A))
  have := isAdicComplete_map_of_finite (Ideal.span {(PowerSeries.X : PowerSeries A)}) (DualNumber (PowerSeries A))
  obtain ⟨gp, hw, -, -, hc, -⟩ := W.spec
  obtain ⟨g, hg⟩ := ConstPoint.exists_gtPt_through hG gp hw W.e.symm.toAddEquiv.toAddMonoidHom
    (fun y => by have := hc (W.e.symm y); rwa [LinearEquiv.apply_symm_apply] at this)
    (T := epsR A) (T' := epsR (PowerSeries A)) (spMap (dualMapR (PowerSeries.C (R := A))))
    ((spMap_comp' _ _).trans ((congrArg spMap (RingHom.ext fun r => dualMapR_inl _ r)).trans (spMap_comp' _ _).symm)) ν
  have hT : Through W.w W.e (spMap (dualMapR (PowerSeries.C (R := A)))) ν g := fun x => by
    have := hg (W.e x)
    have e : W.e.symm.toAddEquiv.toAddMonoidHom (W.e x) = x := W.e.symm_apply_apply x
    rw [e] at this
    exact this
  obtain ⟨v, hv, -⟩ := existsUnique_isPointOf W.P.U.toUnifPre g
  refine ⟨⟨v, lieImg_of_isPointOf hT hv, fun v' h => eq_of_lieImg hT hv h⟩, fun v' h => ?_⟩
  obtain rfl := eq_of_lieImg hT hv h
  have sec : ∀ (R : Type) [CommRing R], spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ (epsR R).hom = 𝟙 (Sp R) :=
    fun R _ => (spMap_comp' _ _).trans (Spec.map_id _)
  let p₀ : Over.mk (𝟙 (Sp A)) ⟶ epsR A := Over.homMk _ (sec A)
  let p : Over.mk (𝟙 (Sp (PowerSeries A))) ⟶ epsR (PowerSeries A) := Over.homMk _ (sec _)
  obtain ⟨g₀, h₀⟩ := exists_isPullGt p₀ ν
  obtain ⟨g₁, h₁⟩ := exists_isPullGt p g
  have e₁ : GtTanR ν ↔ ZeroAlong ν p₀ :=
    ⟨fun ⟨_, hz, hp⟩ => (isZero_iff_zeroAlong (ρ := p₀) hp).1 hz, fun hz => ⟨g₀, (isZero_iff_zeroAlong h₀).2 hz, h₀⟩⟩
  have e₂ : ZeroAlong ν p₀ ↔ ZeroAlong g p :=
    hT.zeroAlong_iff gp.1 W.e.surjective p₀ p (spMap (PowerSeries.C (R := A)))
      ((spMap_comp' _ _).trans ((congrArg spMap (RingHom.ext fun r => fst_dualMapR _ r)).trans (spMap_comp' _ _).symm))
      (spMap (PowerSeries.constantCoeff (R := A)))
      ((spMap_comp' _ _).trans ((congrArg spMap PowerSeries.constantCoeff_comp_C).trans (Spec.map_id _)))
  have e₃ : p ≫ v' = 1 ↔ IsTangent v' := by
    have o : (1 : Over.mk (𝟙 (Sp (PowerSeries A))) ⟶ W.t.G).left = η[W.t.G].left := Category.id_comp _
    exact ⟨fun h => (congrArg (fun q : Over.mk (𝟙 (Sp (PowerSeries A))) ⟶ W.t.G => q.left) h).trans o, fun h => Over.OverMorphism.ext (h.trans o.symm)⟩
  exact e₁.trans (e₂.trans ((isZero_iff_zeroAlong h₁).symm.trans ((isZero_iff_eq_one (hv.pull p h₁)).trans e₃)))
end GlobalTheory.ConstLie
