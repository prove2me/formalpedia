-- Prove2me | solution 2 for GlobalTheory.ChainFr.ptF_ofModel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:26:36.426488+00:00
-- url     : https://prove2.me/submissions/aba62766-1186-475d-ac5e-ad6d6bb1e8bb

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_19.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LoweredSignatureVanishing
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.Size GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped ENNReal
open GlobalTheory GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {V W : HSp D} {S S' : D.what₂.Tau → SPar} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (M : DSModel V S) (M' : DSModel W S') (f : WO V W → ℂ) :
    ptF ψ θ (Fr.ofModel M) (Fr.ofModel M') f = ptOf ψ θ M M' f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
