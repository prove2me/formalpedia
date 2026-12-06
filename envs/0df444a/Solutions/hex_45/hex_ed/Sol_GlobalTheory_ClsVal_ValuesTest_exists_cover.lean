-- Prove2me | solution 1 for GlobalTheory.ClsVal.ValuesTest.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:00:22.285134+00:00
-- url     : https://prove2.me/submissions/e8fff273-656b-4c8c-b1b8-60c032a7bad4

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotLatsOKEven
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSpanningHypotheses
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_HypothesesHold
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_09.hex_4b.Thm_GlobalTheory_CanonConn_exists_isNab
import Theorems.hex_7d.hex_1f.Thm_GlobalTheory_ClsVal_ValuesTest_inclusion_eq
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_LevelCover_exists_point_over
import Theorems.hex_3d.hex_36.Thm_GlobalTheory_LevelCover_one_mem_sec_zero
import Theorems.hex_fb.hex_91.Thm_GlobalTheory_SpanInhab_exists_split_cover
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_T_exists_moduli_scheme_polarized_abelian_level
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_56.hex_45.Thm_GlobalTheory_frames_lift_to_cover
import Theorems.hex_85.hex_05.Thm_GlobalTheory_levelMaps_closed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.ValuesTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
theorem solution (Xo : Moduli Dw l) (h1 : 1 ≤ Dw.p + Dw.q) :
    ∃ c : Coeff l, ∀ n : ℕ, ∃ d : DeltaDat Xo c n, 3 < d.pd ∧ d.IsLev ∧ d.l₂.A = l.A ∧
      (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) ∧
      (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) ∧ d.cδ = 1 := by
  have hL : Out.Laws := GlobalTheory.firstFiveLaws.1
  obtain ⟨pd, J, l₂, c, c₂, -, h3, hF, hd, hM, hco, hMb, hJ, hA₂⟩ := GlobalTheory.SpanInhab.exists_split_cover H l
  obtain ⟨Xo₂⟩ : Nonempty (Moduli Dw l₂) := GlobalTheory.T.exists_moduli_scheme_polarized_abelian_level E H Dw l₂ h1
  obtain ⟨r, jK, m, hj, hs, he, heA, -, hrF⟩ := GlobalTheory.levelMaps_closed hL E H Dw h1 l l₂ Xo Xo₂ hd
  obtain ⟨rF, h₁, h₂, hfin, -, hsur, -⟩ := hrF c c₂ hF.symm
  obtain ⟨st, nab, hnab⟩ := GlobalTheory.CanonConn.exists_isNab hL E H Dw l₂ Xo₂ c₂
  refine ⟨c, fun n => ?_⟩
  let d : DeltaDat Xo c n :=
    { pd := pd, I := J, l₂ := l₂, Xo₂ := Xo₂, c₂ := c₂, hF := hF, r := r, m := m, nab₂ := nab, cδ := 1,
      φδ := fun _ => 1 }
  have hdiv : l₂.M / l.M = pd := by
    rw [hM]; exact Nat.mul_div_cancel_left _ (by have := l.three_le; omega)
  refine ⟨d, h3, ⟨hd, hM, hco, hMb, hJ, ⟨?_, heA⟩, ?_, GlobalTheory.LevelCover.one_mem_sec_zero Xo₂ c₂, ?_⟩, hA₂,
    fun h => ?_, ⟨st, hnab⟩, rfl⟩
  · rw [hdiv] at he; exact he
  · intro k _ _ _ i₂ hk y
    obtain ⟨x₂, hx, hs⟩ := @GlobalTheory.LevelCover.exists_point_over E _ _ _ H Dw l l₂ Xo c Xo₂ c₂ hF.symm r rF hfin hsur
      h₁ h₂ k _ _ _ i₂ hk y.x y.x_over
    obtain ⟨y₂, -, hy⟩ := (GlobalTheory.frames_lift_to_cover hL E H Dw l Xo c n d).1 k hk y x₂ hx hs
    exact ⟨y₂, hy⟩
  · intro k _ _ _ y₂
    have h := GlobalTheory.Frames.allTest_of_secBaseChange hL.secBaseChange E H Dw l₂ Xo₂ c₂ k y₂
    have e : evR d.Xo₂ d.c₂ d.cδ y₂ = 1 := evalAt_one _ _ y₂ h
    rw [e]; exact one_ne_zero
  · exact hs.trans (congrArg (fun j => Xo₂.s ≫ Geo.Tor.spMap j) (inclusion_eq h jK hj).symm)
