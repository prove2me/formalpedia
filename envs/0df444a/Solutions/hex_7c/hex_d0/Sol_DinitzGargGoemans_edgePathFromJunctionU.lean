-- Prove2me | solution 1 for DinitzGargGoemans.edgePathFromJunctionU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:03:59.770592+00:00
-- url     : https://prove2.me/submissions/9fe800a0-612f-4d58-85d9-0b6e19ec446d

import Definitions.hex_92.hex_32.Def_DinitzGargGoemans_Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_a5.hex_79.Def_DinitzGargGoemans_Proof
import Theorems.hex_5f.hex_73.Thm_DinitzGargGoemans_univCommodity
import Theorems.hex_dd.hex_81.Thm_DinitzGargGoemans_univRouteChoice
import Theorems.hex_ef.hex_94.Thm_DinitzGargGoemans_univArc
import Theorems.hex_b4.hex_66.Thm_DinitzGargGoemans_edgePathFromTerminal3
import Theorems.hex_6d.hex_18.Thm_DinitzGargGoemans_edgePathFromJunctionV
attribute [local simp] DinitzGargGoemans.univCommodity
attribute [local simp] DinitzGargGoemans.univRouteChoice
attribute [local simp] DinitzGargGoemans.univArc

set_option autoImplicit true
open scoped BigOperators
open DinitzGargGoemans
namespace DinitzGargGoemans
theorem _root_.solution (as : List Arc) (v : Vertex) :
    edgePath .junctionU as v ↔
      (as = [] ∧ v = .junctionU) ∨
      (as = [.uV] ∧ v = .junctionV) ∨
      (as = [.uT3] ∧ v = .terminal3) ∨
      (as = [.uV, .vT1] ∧ v = .terminal1) ∨
      (as = [.uV, .vW] ∧ v = .junctionW) ∨
      (as = [.uV, .vW, .wT2] ∧ v = .terminal2) ∨
      (as = [.uV, .vW, .wT3] ∧ v = .terminal3) := by
  cases as with
  | nil => simpa [edgePath] using (eq_comm : (.junctionU = v ↔ v = .junctionU))
  | cons a rest =>
    cases a <;>
      simp [edgePath, arcTail, arcHead, edgePathFromTerminal3,
        edgePathFromJunctionV]
end DinitzGargGoemans
