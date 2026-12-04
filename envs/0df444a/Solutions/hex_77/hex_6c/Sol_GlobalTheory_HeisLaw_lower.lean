-- Prove2me | solution 1 for GlobalTheory.HeisLaw.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:05.050886+00:00
-- url     : https://prove2.me/submissions/8de43598-a469-4a37-bcff-b2e279690055

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Theorems.hex_53.hex_68.Thm_GlobalTheory_HeisLaw_mem_NS
import Theorems.hex_95.hex_fd.Thm_GlobalTheory_BesselClosed_mem_NS_iff
import Theorems.hex_dd.hex_32.Thm_GlobalTheory_BesselClosed_spanLt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution {n : GA D B} (hn : n ∈ d.N) {k : ℕ} {v} (hv : v ∈ spanLt B d.e (k + 1)) :
    (mt B n).mulVec v - v ∈ spanLt B d.e k := by
  obtain ⟨c, hc, rfl⟩ := hv
  rw [← Matrix.mulVecLin_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, ← smul_sub]
  rcases lt_or_ge l.1 (k + 1) with hl | hl
  · exact Submodule.smul_mem _ _ (spanLt_mono (by omega) ((mem_NS_iff.1 (mem_NS d hn)).1 l))
  · rw [hc l hl, zero_smul]; exact zero_mem _
end GlobalTheory.HeisLaw
