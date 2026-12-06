-- Prove2me | solution 1 for GlobalTheory.DownEigen.diag_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:42.505007+00:00
-- url     : https://prove2.me/submissions/fa5db709-2adc-4604-8ed8-25927c6bca27

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFormEigenMemSinglePart
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_b8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHowe
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OntoPartAtOfZeroOrInjAt
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_7b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftEigenformIsEigenform
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_KerRangeCount_gaussBin_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
noncomputable section
open GlobalTheory GlobalTheory.DownEigen
open Formalism.IndefR GlobalTheory.Hk3
variable {D : D7}
namespace GlobalTheory.DownEigen
theorem _root_.solution (P : Pl D.host.E) (χS χT : (AE D)ˣ →* Circle) (x : (AE D)ˣ) (nS nT t k : ℕ) :
    (Ideal.absNorm P.asIdeal : ℂ) ^ ((nT - k) * (k - k)) * (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) t (k - k) : ℂ) *
      ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ nT)⁻¹ ^ k *
      ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ nS) ^ k ≠ 0 := by
  have hq0 : Ideal.absNorm P.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P.ne_bot
  have hs0 : (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast Nat.pos_of_ne_zero hq0))
  have hT : (χT x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hS : (χS x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul, GlobalTheory.KerRangeCount.gaussBin_zero_right, Nat.cast_one, one_mul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hT (pow_ne_zero _ hs0))))
    (pow_ne_zero _ (mul_ne_zero hS (pow_ne_zero _ hs0)))
end GlobalTheory.DownEigen
