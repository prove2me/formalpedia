-- Prove2me | solution 1 for GlobalTheory.HerbFin.sat_kerMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:20.704806+00:00
-- url     : https://prove2.me/submissions/665d0c1d-c5c0-442f-a310-70fb1f30a755

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]
namespace GlobalTheory.HerbFin
theorem _root_.solution (a : S → Int0 v) (r : RS a) (Q : Type) [AddCommGroup Q] [Module (RS a) Q]
    [Module (Int0 v) Q] [IsScalarTower (Int0 v) (RS a) Q]
    (htf : ∀ (c : Int0 v) (y : Q), c ≠ 0 → c • y = 0 → y = 0) :
    GlobalTheory.IsSaturatedSubmodule (kerMul a r Q) := by
  rw [GlobalTheory.isSaturatedSubmodule_iff]
  intro c hc x hx
  simp only [kerMul, Submodule.restrictScalars_mem, LinearMap.mem_ker, LinearMap.lsmul_apply] at hx ⊢
  rw [smul_comm] at hx
  exact htf c _ hc hx
end GlobalTheory.HerbFin
