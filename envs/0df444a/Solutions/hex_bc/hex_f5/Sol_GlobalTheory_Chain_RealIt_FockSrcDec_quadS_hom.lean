-- Prove2me | solution 1 for GlobalTheory.Chain.RealIt.FockSrcDec.quadS_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:32.377419+00:00
-- url     : https://prove2.me/submissions/028adb98-9949-4af2-91b2-70800cfc769c

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSourceGlActionEqQuadraticAddNonRaising
import Theorems.hex_ed.hex_60.Thm_GlobalTheory_Chain_RealIt_FockSrcDec_quad_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.FockSrcDec
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool)
namespace GlobalTheory.Chain.RealIt.FockSrcDec
theorem _root_.solution (X : Matrix (Fin a) (Fin a) ℂ) : (quadS τ ε ε' X).IsHomogeneous 2 :=
  (MvPolynomial.homogeneousSubmodule _ ℂ 2).sum_mem fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ <|
      Submodule.sum_mem _ fun i _ => quad_hom τ ε ε' i j k
end GlobalTheory.Chain.RealIt.FockSrcDec
