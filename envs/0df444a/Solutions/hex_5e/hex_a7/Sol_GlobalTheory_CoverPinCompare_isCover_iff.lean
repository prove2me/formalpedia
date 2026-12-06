-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.isCover_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:22.92966+00:00
-- url     : https://prove2.me/submissions/a8552f81-ec90-4bfa-ad03-bb68076bb354

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_CoverPinCompare_dvd_of_level
import Theorems.hex_35.hex_78.Thm_GlobalTheory_LevCover_levelMap_finite_etale_surjective_of_laws
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution (hr : 1 ≤ Dw.p + Dw.q) (d : DeltaDat Xo c n) (N : ℕ) (I : Ideal (𝓞 E)) :
    IsCover d N I ↔ d.pd = N ∧ d.I = I ∧ d.l₂.M = l.M * d.pd ∧ d.l₂.Mb = l.Mb * d.I ∧ d.l₂.A = l.A ∧ OverBase d ∧
      d.EtaOK ∧ Lifts d := by
  constructor
  · rintro ⟨rfl, rfl, h1, h2, h3, ⟨j, hj, h4⟩, h5, -, h6⟩
    exact ⟨rfl, rfl, h1, h2, h3, fun h => by rw [h4, eq_incl h j hj], h5, h6⟩
  · rintro ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩
    have hle : KA l ≤ KA d.l₂ := by rw [KA, KA, h3]
    have hdiv : d.l₂.M / l.M = d.pd := by
      rw [h1]; exact Nat.mul_div_cancel_left _ (by have := l.three_le; omega)
    have hw : (pullback.fst _ _ ≫ d.r) ≫ Xo.s =
        (pullback.snd d.Xo₂.s (spMap (IntermediateField.inclusion d.c₂.le).toRingHom) ≫
          spMap (IntermediateField.inclusion d.hF.ge).toRingHom) ≫
            spMap (IntermediateField.inclusion c.le).toRingHom := by
      rw [Category.assoc, h4 hle, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, spMap_comp',
        spMap_comp']
      rfl
    refine ⟨rfl, rfl, h1, h2, h3, ⟨_, coe_incl hle, h4 hle⟩, h5,
      ⟨pullback.lift _ _ hw, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩, h6⟩
    exact GlobalTheory.LevCover.levelMap_finite_etale_surjective_of_laws GlobalTheory.firstFiveLaws.1 E H Dw l d.l₂ Xo d.Xo₂ hr
      (dvd_of_level h1 h2 h3) d.r _ d.m ⟨coe_incl hle, h4 hle, by rw [hdiv]; exact h5.1, h5.2⟩ c d.c₂ d.hF.symm _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
