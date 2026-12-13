-- Prove2me | solution 2 for GlobalTheory.ConjugationEquiv.coe_conjEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:47.247453+00:00
-- url     : https://prove2.me/submissions/1ab74d8b-9d71-4312-a571-891eb7190919

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugationEquiv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (N : Subgroup G) (b : G) (hb : ∀ u : G, u ∈ N ↔ b * u * b⁻¹ ∈ N)
    (u : N) : ((conjEquiv N b hb u : N) : G) = b * (u : G) * b⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
