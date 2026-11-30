-- Prove2me | solution 1 for GlobalTheory.ChernCompare.pot_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:21:46.620256+00:00
-- url     : https://prove2.me/submissions/ea1e590c-1acc-4b73-b1e1-d8ba1d3879f1

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernCompare
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (x : X) {z : Fin e → ℂ}
    (hz : z ∈ ψ.target) (hx : ψ.symm z ∈ P.U x) : ContDiffAt ℝ 2 (P.φ x ∘ ψ.symm) z :=
  ((ReciprocityTheory.AnForm.M.PLAux.contDiffOn_compat hψ (P.isOpen_U x) (hP.1 x)).contDiffAt
    ((ψ.isOpen_inter_preimage_symm (P.isOpen_U x)).mem_nhds ⟨hz, hx⟩)).of_le
    (WithTop.coe_le_coe.2 le_top)
end GlobalTheory.ChernCompare
