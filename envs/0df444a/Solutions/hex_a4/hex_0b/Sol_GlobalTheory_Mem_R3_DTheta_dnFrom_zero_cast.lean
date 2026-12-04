-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.dnFrom_zero_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:03.330621+00:00
-- url     : https://prove2.me/submissions/41356cd9-a694-40f8-8201-2a2a8ee73985

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (C : ChainReal D) (b : Bool) (μ : D.what₂.Tup)
    (io : ∀ k, C.CC b μ (k + 1) →ₗ[ℂ] C.CC b μ k) :
    ∀ (n : ℕ) (h : n = 0) (y : C.CC b μ n),
      ((Lift.dnFrom (C.CC b μ) io n y : C.CC b μ 0) : C.Amb 0) = cast (congrArg C.Amb h) (y : C.Amb n) := by
  intro n h y
  subst h
  rfl
end GlobalTheory.Mem.R3.DTheta
