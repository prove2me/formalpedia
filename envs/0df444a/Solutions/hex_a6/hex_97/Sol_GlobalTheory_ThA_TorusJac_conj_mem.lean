-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:53:26.377982+00:00
-- url     : https://prove2.me/submissions/323e082a-50da-47a1-b4e0-80e02df37b81

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_ThA_TorusElt_conj_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem _root_.solution {α : ℂ} (h : α ≠ 0) {n : B.Mat k r} (hn : n ∈ Nset k r) :
    aT k r α * n * (aT k r α)⁻¹ ∈ Nset k r := by
  first
  | exact (GlobalTheory.ThA.TorusElt.conj_mem h hn)
  | (intros; exact (GlobalTheory.ThA.TorusElt.conj_mem h hn))
  | (apply GlobalTheory.ThA.TorusElt.conj_mem <;> first | assumption | infer_instance)
