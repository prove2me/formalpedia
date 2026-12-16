-- Prove2me | solution 1 for GlobalTheory.RowShape.big_primAt_rowN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:50:16.606613+00:00
-- url     : https://prove2.me/submissions/f7e5e218-c811-4503-9ad1-124d59edc31a

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbeddingColumnLatticeIff
import Definitions.hex_13.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlaceStatement
import Definitions.hex_9c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrimAtOfMonoId
import Definitions.hex_bb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSquareFittedIdentity
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_51.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagCharacterPrimitiveRowTestMovedLattice
import Theorems.hex_38.hex_58.Thm_GlobalTheory_RowShape_primAt_rowN
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d5.hex_4a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_big_mono
import Theorems.hex_4f.hex_b3.Thm_Formalism_MainNotions_RadialRules_big_mono
import Theorems.hex_50.hex_29.Thm_GlobalTheory_BigTop_Fun_OneSqTie_big_std
import Theorems.hex_5e.hex_13.Thm_GlobalTheory_RowReal_big_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowShape
namespace GlobalTheory.RowShape
theorem _root_.solution : Big fun {D} {Γ} _ _ {Pl0 T} {A} {Ks} _ _ _ {R} ch => ∀ j σ (hj : j + 2 * σ + 2 = D.R.m) v,
    GlobalTheory.FinPl.PrimAt ch.W.ψ (besDecAt ch.G j σ hj) (GlobalTheory.RowShape.rowN ch.G j) v :=
  big_mono (fun ch h j σ hj v => primAt_rowN h ch.G j σ hj v) GlobalTheory.BigTop.Fun.OneSqTie.big_std
end GlobalTheory.RowShape
