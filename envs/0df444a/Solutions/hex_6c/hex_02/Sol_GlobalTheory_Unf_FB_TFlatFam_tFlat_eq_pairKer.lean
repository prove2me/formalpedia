-- Prove2me | solution 1 for GlobalTheory.Unf.FB.TFlatFam.tFlat_eq_pairKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:27:27.502933+00:00
-- url     : https://prove2.me/submissions/771ff16a-c763-4a02-8baf-159aeb35edcc

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatIntertwinesWeilActionStatement
import Definitions.hex_32.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalOrbitPointEqBesselBasePointStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJointStatement
import Definitions.hex_72.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctionsStatement
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarianStatement
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPaStatement
import Definitions.hex_49.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedFlatMapFamilyContinuousInvariantIntegral
import Theorems.hex_d9.hex_e4.Thm_GlobalTheory_Unf_FB_TFlatFam_om_split
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_T_jacobiToBesselFlat_intertwines_weilAction
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.TFlatFam
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {J : JacLev D (σ + 1)} {B : BesLev D σ}
namespace GlobalTheory.Unf.FB.TFlatFam
theorem _root_.solution (hD : Descent D) (s : StepFB ψ J B) (vL : VolM D B.L.rank J.W₀.rank)
    (Y : GA D J.W₀ → WO J.W₀ B.L → ℂ) (Φ : WO J.W B.V → ℂ) (hΦ : IsThetaFunO ψ J.W B.V Φ) (h₀ : GA D J.W₀)
    (h : GA D B.V) :
    tFlat s vL (Y h₀) (s.om (J.d.emb0 h₀, h) Φ) = pairKer s vL Y (flatFB s (s.om (1, h) Φ)) h₀ 1 := by
  have hc := GlobalTheory.T.jacobiToBesselFlat_intertwines_weilAction D hD ψ σ J B s (s.om (1, h) Φ) (s.weil.om_pres _ _ hΦ) h₀ 1
  rw [(embA B.d B.o).map_one, ← om_split] at hc
  have h1 : B.o.emb ((1 : GA D B.A), (1 : GA D B.L)) = 1 := B.o.emb.map_one
  rw [h1] at hc
  unfold tFlat pairKer
  rw [hc, h1]
end GlobalTheory.Unf.FB.TFlatFam
