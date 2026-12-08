-- Prove2me | solution 3 for PositivityTheory.KB.JoinReconstruction.intS_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:39:02.224604+00:00
-- url     : https://prove2.me/submissions/6ab8f3a3-24c8-48ea-aee5-ab29e48cdb7b

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
theorem solution {q : ℕ} (ω : Form (HS L N) q) (y : Fin (q + 1) → HS L N) :
    intS ω y = ∫ t in sx q, ω (pt y t) fun j => y j.succ - y 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold intS; try unfold j.succ; first | rfl | omega | ring | norm_num | simp_all | grind)
