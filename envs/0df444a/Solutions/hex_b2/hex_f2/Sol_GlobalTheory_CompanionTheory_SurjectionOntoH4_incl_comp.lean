-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.incl_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:59.901145+00:00
-- url     : https://prove2.me/submissions/396e4cb2-8433-45e8-9ed3-a394022c7d84

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {M M' M'' : AddSubmonoid (Gam n d)} (h : M ≤ M') (h' : M' ≤ M'') :
    (incl (K := K) h').comp (incl h) = incl (h.trans h') := by
  refine AlgHom.ext fun x => ?_
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single m c =>
    simp only [incl, AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply]
    simp
    rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4
