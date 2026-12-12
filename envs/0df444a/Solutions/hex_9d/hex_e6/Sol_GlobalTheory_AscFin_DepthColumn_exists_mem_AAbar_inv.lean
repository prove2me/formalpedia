-- Prove2me | solution 1 for GlobalTheory.AscFin.DepthColumn.exists_mem_AAbar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:03:05.740814+00:00
-- url     : https://prove2.me/submissions/52cfd69c-dacf-4009-9aab-bc1dd9b285fc

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletion
import Definitions.hex_cf.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualModulusShiftHalfMemCompletedModulusHom
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameOddLatticeLeft
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_6a.Thm_GlobalTheory_ChiGrid_StairConj_conj_AA_and_stA
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_DualLat_mem_one_iff
import Theorems.hex_2f.hex_4a.Thm_GlobalTheory_HalfCompare_exists_prime_under
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_HalfCompare_prime_dvd_absNorm_halfDifferent
import Theorems.hex_d9.hex_db.Thm_GlobalTheory_IdealTransport_mem_one_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f2.hex_66.Thm_GlobalTheory_Member_LatSelfDual_AAbar_ne_zero
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_SeamSelfDual_mem_one_iff
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_95.hex_af.Thm_GlobalTheory_UnRep_ClassFin_mem_one_iff
import Theorems.hex_6d.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_mem_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DepthColumn
open GlobalTheory.FinPl (SplitPt Frame latMul)
open GlobalTheory.FinPl.FrameLat
open scoped Pointwise
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.AscFin.DepthColumn
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} (h : ((D.host.QS * D.host.q : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) :
    ∃ n : 𝓞 D.host.E, n ∉ w.asIdeal ∧ (n : D.host.E) ∈ D.host.AAbar⁻¹ := by
  refine ⟨((Ideal.absNorm D.host.𝔟 : ℕ) : 𝓞 D.host.E), fun hm => ?_, ?_⟩
  · obtain ⟨p, hp, hP⟩ := GlobalTheory.HalfCompare.exists_prime_under w
    exact h ((hP _).2 ((GlobalTheory.HalfCompare.prime_dvd_absNorm_halfDifferent D hp).1 ((hP _).1 hm)))
  · rw [FractionalIdeal.mem_inv_iff (GlobalTheory.Member.LatSelfDual.AAbar_ne_zero D)]
    intro a ha
    obtain ⟨c, hc⟩ := ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.int_of_mem_b D (Ideal.absNorm_mem _)
      (((GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA D).1.2 a).1 ha)
    refine (FractionalIdeal.mem_one_iff _).2 ⟨GlobalTheory.IdemSupport.cO D c, ?_⟩
    change star (algebraMap _ D.host.E c) = _
    rw [hc, star_mul', star_star, star_natCast, mul_comm]
    rfl
end GlobalTheory.AscFin.DepthColumn
