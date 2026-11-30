-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.Geo.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:26.748776+00:00
-- url     : https://prove2.me/submissions/5b9f5244-a414-4889-a543-59e6bbb402c1

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)
namespace UpperTheory.V.Lit.Dr.Geo
theorem _root_.solution (f : S → Fin d → ℂ) (s : S) {p : V} (hp : p ∈ G.Y) (v : Fin 0 → V) : (G.incl f).1 s p v = f s := by
  simp [incl, hp]
end UpperTheory.V.Lit.Dr.Geo
