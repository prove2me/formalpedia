-- Prove2me | solution 2 for GlobalTheory.EvenOnto.chainPar_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:55.425566+00:00
-- url     : https://prove2.me/submissions/9ca3befd-55a8-472b-972d-09adef50bd80

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ChainParSucc
import Theorems.hex_ce.hex_9b.Thm_GlobalTheory_ChainOnto_chainPar_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.Chain (IsVacVec ptOf signed)
open GlobalTheory.ChainOnto (stepPar)
open GlobalTheory GlobalTheory.EvenOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {c : Com D} {s s' : PiLocalization₂ D}
theorem solution (c : Com D) (B : GlobalTheory.LFun.Fam D.host.E) (k : ℕ) :
    chainPar c B (k + 1) = stepPar (c.χ k) (c.χ k) c.t (chainPar c B k) := by 
  rfl
