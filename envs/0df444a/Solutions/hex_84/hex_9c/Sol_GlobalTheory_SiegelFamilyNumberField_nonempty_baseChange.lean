-- Prove2me | solution 1 for GlobalTheory.SiegelFamilyNumberField.nonempty_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:59.806843+00:00
-- url     : https://prove2.me/submissions/f5c01041-ff37-4adf-96bf-b68d49222406

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_13.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptySiegelFamilyOverArithmeticBaseStatement
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilyLocalisedCyclotomicIntegers
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrime
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_ff.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberField
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_ea.hex_55.Thm_GlobalTheory_SiegelFamilyBaseChange_inj_baseChange
import Theorems.hex_c6.hex_42.Thm_GlobalTheory_SiegelFamilyBaseChange_rep_baseChange
import Theorems.hex_ef.hex_dc.Thm_GlobalTheory_SiegelRingChange_siegPre_pull_ringChange
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_47.hex_fc.Thm_GlobalTheory_isQProjOver_baseChange_and_finite_restrict
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegelFamilyNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open NumberField Polynomial
namespace GlobalTheory.SiegelFamilyNumberField
namespace _root_.GlobalTheory.SiegelFamilyNumberField
theorem _root_.solution {h k : ℕ} {o B : Type} [CommRing o] [CommRing B] {ζ : o}
    (F : _root_.GlobalTheory.ZM.SFam h k ζ)
    (j : o →+* B) (hinj : Function.Injective j) : Nonempty (_root_.GlobalTheory.ZM.SFam h k (j ζ)) := by
  obtain ⟨hex, hprin, -⟩ := _root_.GlobalTheory.SiegelRingChange.siegPre_pull_ringChange h k o B ζ (j ζ) j F.X
    (pullback F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j)) F.s (pullback.snd F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j)) (pullback.fst F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j))
    rfl pullback.condition
  obtain ⟨U, hU⟩ := hex F.univ
  have hsmooth : SmoothOfRelativeDimension (h * (h + 1) / 2) (pullback.snd F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j)) := by
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (h * (h + 1) / 2)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (h * (h + 1) / 2))
      (IsPullback.of_hasPullback F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j)) F.3
  refine ⟨⟨pullback F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j), pullback.snd F.s (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap j), hsmooth,
    (_root_.GlobalTheory.isQProjOver_baseChange_and_finite_restrict o B j F.X F.s).1 F.4, U,
    hprin F.univ U hU F.6, ?_, ?_⟩⟩
  · intro S s' c hS hdense hc
    refine _root_.GlobalTheory.SiegelFamilyBaseChange.rep_baseChange F j rfl U hU s' c hS (hdense.mono ?_) hc
    intro x hx
    change Ideal.comap j (s' x).asIdeal = ⊥
    rw [show (s' x).asIdeal = ⊥ from hx]
    exact Ideal.comap_bot_of_injective j hinj
  · intro R _ _ x y s' c hxy hx hy
    exact _root_.GlobalTheory.SiegelFamilyBaseChange.inj_baseChange F j rfl U hU x y s' c hxy hx hy
end _root_.GlobalTheory.SiegelFamilyNumberField
end GlobalTheory.SiegelFamilyNumberField
