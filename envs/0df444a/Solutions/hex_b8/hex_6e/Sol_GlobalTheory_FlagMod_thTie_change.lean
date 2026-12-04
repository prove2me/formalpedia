-- Prove2me | solution 1 for GlobalTheory.FlagMod.thTie_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:45.502992+00:00
-- url     : https://prove2.me/submissions/cea242a0-6005-473b-a226-dda30484170b

import Mathlib
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppLEInjective
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Theorems.hex_4e.hex_76.Thm_GlobalTheory_FlagMod_thRel_cast
import Theorems.hex_b9.hex_79.Thm_GlobalTheory_FlagMod_thRel_change
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_c2.Thm_GlobalTheory_Reg_LiftUnique_thTie
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_34.hex_d2.Thm_GlobalTheory_Reg_TieUniq_thTie_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S T : Type} [CommRing S] [CommRing T]
variable [Algebra c.F S]
namespace GlobalTheory.FlagMod
theorem _root_.solution (M M' : GChart Y) {x : Sp S ⟶ Y.X} (h : ⊤ ≤ x ⁻¹ᵁ M.U) (h' : ⊤ ≤ x ⁻¹ᵁ M'.U)
    (hh : ⊤ ≤ x ⁻¹ᵁ (M.U ⊓ M'.U)) {x₀ : Sp S ⟶ Xo.X} (Λ : M.toMChart.Lift (ev x M.U h) x₀)
    (Λ' : M'.toMChart.Lift (ev x M'.U h') x₀) {s s' : LB.Sec (PPx x₀)} (hs : Λ.ThTie s) (hs' : Λ'.ThTie s')
    (i : (PPx x₀).ι) : s'.f i = scal x₀ (ev x _ hh (thRat M M')) i * s.f i := by
  obtain ⟨n, hn, hn'⟩ := thRel_cast (spMap_ev x M.hU h) Λ.m1 Λ.m2
  obtain ⟨n', hm, hm'⟩ := thRel_cast (spMap_ev x M'.hU h').symm Λ.m1 n
  have key := hm' _ _ _ (thRel_change M M' hh Λ.m1 n (hn' _ _ _ hs))
  let Λ'' : M'.toMChart.Lift (ev x M'.U h') x₀ :=
    ⟨Λ.xF, Λ.xF_fst, Λ.xF_snd, Λ.xF_j.trans ((spMap_ev x M.hU h).trans (spMap_ev x M'.hU h').symm), Λ.t', Λ.m', Λ.m1,
      n', Λ.liftedChartMap_eq, hm.trans (hn.trans Λ.matrix_two_by_two_congr)⟩
  rw [TieUniq.thTie_unique Λ'' (LiftUnique.thTie Λ' Λ'' s' hs') key]
  rfl
end GlobalTheory.FlagMod
