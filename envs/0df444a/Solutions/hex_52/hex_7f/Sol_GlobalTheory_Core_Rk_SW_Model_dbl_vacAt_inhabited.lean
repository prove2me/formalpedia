-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SW.Model.dbl_vacAt_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:52:58.601477+00:00
-- url     : https://prove2.me/submissions/1f6a32cf-ee1b-4285-9afe-b96eeaab8108

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_c1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingVectorFockPairIsCompactFinite
import Definitions.hex_96.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaVectorFixedUnramifiedStabilizer
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSphericalVacuaToDoubledLatticeVacuum
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardChar
import Definitions.hex_46.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHaarCovolumeOneSkewHermitianAdelic
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Theorems.hex_27.hex_39.Thm_GlobalTheory_Core_Rk_SW_Model_exists_split
import Theorems.hex_2b.hex_08.Thm_GlobalTheory_Core_Rk_SW_Model_exists_dbl_vacAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_ab.hex_12.Thm_GlobalTheory_AdelicUnimod_exists_split
import Theorems.hex_5d.hex_45.Thm_GlobalTheory_AppellHumbert_exists_split
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_2f.hex_38.Thm_GlobalTheory_ThetaMean_Model_isAniso_posSpace
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_TvAdjust_exists_split
import Theorems.hex_87.hex_aa.Thm_GlobalTheory_UnRep_NormOne_exists_split
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.SW GlobalTheory.Core.Rk.SW.Model
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
variable {D : D7}
namespace GlobalTheory.Core.Rk.SW.Model
theorem _root_.solution (D : D7) {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    ∃ (A B : HSp D) (ψ : _) (χB : _) (omh : _) (a : _) (ν : _) (𝓨 : _) (mH : _) (κ : _) (𝓒 : _) (f : _) (q : _),
      A.rank = n ∧ B.rank = n + t ∧ Dbl ψ A B χB omh a ν 𝓨 mH κ 𝓒 f ∧ swSec A B omh ν 𝓨 f 1 = 1 ∧
      VacAt ψ A B χB omh (frameLat B) q f := by
  let A : HSp D := Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral n
  let B : HSp D := Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (n + t)
  obtain ⟨q, hq⟩ := exists_split D
  obtain ⟨ψ, χB, omh, a, ν, 𝓨, mH, κ, 𝓒, f, h1, h2, -, h3⟩ := exists_dbl_vacAt A B (Examples₂.posSpace_sigOK _ _)
    (Examples₂.posSpace_sigOK _ _) hn (show n + 2 ≤ n + t by omega)
    (.inl (wittIndex_eq_zero_iff_isAniso.2 (GlobalTheory.ThetaMean.Model.isAniso_posSpace _)))
  exact ⟨A, B, ψ, χB, omh, a, ν, 𝓨, mH, κ, 𝓒, f, q, rfl, rfl, h1, h2, h3 q hq⟩
end GlobalTheory.Core.Rk.SW.Model
