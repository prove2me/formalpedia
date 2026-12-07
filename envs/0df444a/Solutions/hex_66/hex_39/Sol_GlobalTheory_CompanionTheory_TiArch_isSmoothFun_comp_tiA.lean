-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.isSmoothFun_comp_tiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:30.705437+00:00
-- url     : https://prove2.me/submissions/bd6d6c65-33b4-453a-aa9b-a33b6ca53a1d

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
import Theorems.hex_07.hex_9e.Thm_GlobalTheory_CompanionTheory_TiArch_tiA_mul
import Theorems.hex_21.hex_a0.Thm_GlobalTheory_CompanionTheory_TiArch_tiA_expG
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution {f : archGroup K n → ℂ} (hf : (isExpLieAlgebra K n).IsSmoothFun f) :
    (isExpLieAlgebra K n).IsSmoothFun (fun x => f (tiA x)) := by
  rw [IsExpLieAlgebra.isSmoothFun_iff] at hf ⊢
  intro g
  haveI : FiniteDimensional ℝ (archLie K n) := FiniteDimensional.finiteDimensional_submodule _
  have hL : ContDiff ℝ (∞) (dtiA (K := K) (n := n)) :=
    (LinearMap.toContinuousLinearMap (dtiA (K := K) (n := n))).contDiff
  have e : (fun Y : archLie K n => f (tiA (g * (isExpLieAlgebra K n).expG Y))) =
      (fun Y : archLie K n => f (tiA g * (isExpLieAlgebra K n).expG Y)) ∘ dtiA := by
    funext Y
    rw [Function.comp_apply, tiA_mul, tiA_expG]
  rw [e]
  exact (hf (tiA g)).comp hL
end GlobalTheory.CompanionTheory.TiArch
