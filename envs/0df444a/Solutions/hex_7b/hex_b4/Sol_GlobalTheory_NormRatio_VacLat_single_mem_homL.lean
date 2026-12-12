-- Prove2me | solution 1 for GlobalTheory.NormRatio.VacLat.single_mem_homL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:05:54.553826+00:00
-- url     : https://prove2.me/submissions/36f3bf6e-cd4e-4eb6-b8ef-9f4675f6c706

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_0c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemScaleLat
import Definitions.hex_e2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealExtendConjMulEqAbsNorm
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOfUnitVacuum
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticesConsecutiveStep
import Definitions.hex_1b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualImageOrthonormalFrameLattice
import Definitions.hex_57.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeVacuumReading
import Theorems.hex_06.hex_4a.Thm_GlobalTheory_NormRatio_VacLat_single_mem
import Theorems.hex_2e.hex_87.Thm_Formalism_CyclotomicNorms_PrismSpan_single_mem
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_single_mem
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_8c.hex_f3.Thm_Formalism_L2_G_Cmp_mem_stdL
import Theorems.hex_9a.hex_eb.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_single_mem
import Theorems.hex_e3.hex_29.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_mem_stdL
import Theorems.hex_2c.hex_2f.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_mem_homL
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_aa.hex_51.Thm_GlobalTheory_FourthRootStd_mem_stdL
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_8e.hex_55.Thm_GlobalTheory_GaloisTwist_mem_homL
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_Mem_Col2_ThetaVec_single_mem
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_PlaceDiv_single_mem
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_f3.hex_79.Thm_GlobalTheory_SplitCoord_single_mem
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_32.hex_34.Thm_GlobalTheory_ThetaLatImage_mem_homL
import Theorems.hex_56.hex_f0.Thm_GlobalTheory_ThetaLatImage_mem_stdL
import Theorems.hex_43.hex_25.Thm_GlobalTheory_ThetaLatticePoints_single_mem
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_TriangleRows_single_mem
import Theorems.hex_53.hex_69.Thm_GlobalTheory_UnRep_StdInhab_single_mem
import Theorems.hex_81.hex_c2.Thm_GlobalTheory_UnitarySwap_single_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2c.hex_5b.Thm_UpperTheory_Reformulated_B_ModuliIntegralCharts_single_mem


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
noncomputable section
open GlobalTheory GlobalTheory.NormRatio GlobalTheory.NormRatio.VacLat
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U YYl homL)
open Formalism.MainNotions.StandardLatticesGL3 (stdL pt SD)
open GlobalTheory.InertSign (IntE RL)
open GlobalTheory.VacRead (cE)
variable {D : D7} {r : D.host.E}
variable {a d : ℕ}
namespace GlobalTheory.NormRatio.VacLat
theorem _root_.solution {J : Submodule (𝓞 D.host.E) D.host.E} {u : D.host.E} (hu : u ∈ J) (i : Fin d) (j : Fin a) :
    Matrix.single i j u ∈ homL D (stdL D a) (Submodule.pi Set.univ fun _ : Fin d => J) := by
  refine GlobalTheory.ThetaLatImage.mem_homL.2 fun x hx k _ => ?_
  obtain ⟨o, ho⟩ := GlobalTheory.ThetaLatImage.mem_stdL.1 hx j
  rw [Matrix.single_mulVec]
  refine single_mem i (u := u * x j) ?_ k
  rw [← ho, mul_comm]
  exact J.smul_mem o hu
end GlobalTheory.NormRatio.VacLat
