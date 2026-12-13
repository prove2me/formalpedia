-- Prove2me | solution 4 for GroundTheory.PAdicHodge.mem_maxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:31:01.224516+00:00
-- url     : https://prove2.me/submissions/b773db0e-292d-4cb4-818c-2a746a7849bc

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_80.hex_b0.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_UnramifiedClosureCountableNeighbourhoods
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Filter Topology
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
theorem solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {x : PadicAlgCl p} :
    x ∈ maxUnramified p K ↔ x ∈ K ∧ x ∈ unramifiedClosure p := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold maxUnramified; try unfold unramifiedClosure; first | tauto | simp_all | grind | aesop)
