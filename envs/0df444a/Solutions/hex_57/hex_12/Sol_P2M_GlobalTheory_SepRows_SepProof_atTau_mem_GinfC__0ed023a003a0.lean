-- Prove2me | solution 1 for P2M_GlobalTheory_SepRows_SepProof_atTau_mem_GinfC__0ed023a003a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:21.238103+00:00
-- url     : https://prove2.me/submissions/1d83dba4-b2b3-47be-a284-ca2862a4b936

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslateSobolevSepContinuous
import Definitions.hex_19.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactMeetsBesselTopRationalOrbitsStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneAdditiveBoundedCompactStatement
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneSimultaneousRightTranslateStatement
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneRightTranslateUnipotentStatement
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbeddingStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AtRealPlaceMemUnipotentFlagAdelicStatement
import Definitions.hex_81.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopSeparation
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Mi.SepPer (contLeft)
noncomputable section
open GlobalTheory GlobalTheory.SepRows GlobalTheory.SepRows.SepProof
open Classical
namespace GlobalTheory.SepRows.SepProof
theorem _root_.solution {D : D7} (θ : InfFam D) (V : HSp D) (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    atTau θ V τ g ∈ GinfC V := by
  unfold atTau; split_ifs with h
  exacts [h.choose_spec.1, one_mem _]
end GlobalTheory.SepRows.SepProof
