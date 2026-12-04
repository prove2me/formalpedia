-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.hasDerivAt_Rder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:41:24.417305+00:00
-- url     : https://prove2.me/submissions/6fa97df6-14b8-4d20-aca7-caa08690a1bd

import Mathlib
import Definitions.hex_f1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfConstSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Theorems.hex_56.hex_6c.Thm_GlobalTheory_Mem_AutSpace_differentiable_oneP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift
variable {D : D7} {θ : InfF D} {V : HSp D} {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.Mem.Lift
theorem _root_.solution {φ : GA D V → ℂ} (hφ : φ ∈ SmFun θ V) (hX : X ∈ lieAt V τ) (g : GA D V) :
    HasDerivAt (fun t : ℝ => φ (g * oneP θ V τ X t)) (Rder θ V τ X φ g) 0 :=
  (differentiable_oneP hφ hX g 0).hasDerivAt
end GlobalTheory.Mem.Lift
