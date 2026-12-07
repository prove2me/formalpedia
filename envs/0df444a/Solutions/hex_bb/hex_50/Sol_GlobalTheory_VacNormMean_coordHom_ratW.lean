-- Prove2me | solution 1 for GlobalTheory.VacNormMean.coordHom_ratW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:28:22.485481+00:00
-- url     : https://prove2.me/submissions/9dfde18a-92f1-46d2-9501-b5284c9f7c52

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueAdelicMatrixRealComponentsFinitePart
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_e7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineReadingAdelicNormEqTorusMeanSquare
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open GlobalTheory GlobalTheory.VacNormMean
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf YYl embV)
open Formalism.MainNotions.StandardLatticesGL3 (stdL La0)
variable {D : D7}
namespace GlobalTheory.VacNormMean
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (S T : HSp D) (δ : ℂ) (r : D.host.E)
    (M : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    coordHom θ S T δ r (ratW T S M) = fun τ i j => δ * embT D τ (r * M i j) := by
  funext τ i j
  change δ * embT D τ r * θ τ (infPart D (incA D (M i j))) = _
  rw [GlobalTheory.FockCompare.comp_incA hθ, map_mul, mul_assoc]
  rfl
end GlobalTheory.VacNormMean
