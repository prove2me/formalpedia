-- Prove2me | solution 3 for Formalism.Schi_eq_Sa
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:06.601289+00:00
-- url     : https://prove2.me/submissions/093cdb69-f3f0-4dea-8f69-004bfa4f856d

import Definitions.hex_1c.hex_a0.Def_Formalism_DefsOC
import Definitions.hex_42.hex_2a.Def_Formalism_ZetaNonvanishing_Assembly
import Definitions.hex_4f.hex_98.Def_Formalism_ZetaNonvanishing_MeasurableGchi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Formalism
open ArithmeticFunction
theorem solution {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Schi χ = Sa (fun n => Λ n * (χ n).re) := by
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
  | (try unfold Schi; first | rfl | omega | ring | norm_num | simp_all | grind)
