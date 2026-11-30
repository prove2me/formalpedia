-- Prove2me | solution 1 for LateralTheory.E.RootPowPf.prim_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:29:02.441351+00:00
-- url     : https://prove2.me/submissions/f582a71f-2ad4-49de-ba1a-b41a926478d0

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_eb.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_RootPowPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.RootPowPf
namespace LateralTheory.E.RootPowPf
theorem _root_.solution {q : ℕ} {A : Type} [CommRing A] (ζ : Prim q A) : IsRoot (cyclotomic q A) ζ.1 := by
  have h := ζ.2.2
  rw [IsRoot.def, ← map_cyclotomic_int q A, Polynomial.eval_map]
  rw [aeval_def] at h
  exact h
end LateralTheory.E.RootPowPf
