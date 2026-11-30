-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE.eval_pdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:49:29.875639+00:00
-- url     : https://prove2.me/submissions/d3182ce1-e1a9-4137-92a4-075130a0c72c

import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
import Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
open MvPolynomial
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
theorem _root_.solution {Ω : Type} [Field Ω] {n N : ℕ} {j0 : Fin (N + 1)} {B : Set {j // j ≠ j0}} (e : Fin n ≃ B)
    (a : {j // j ≠ j0} → B → Ω) (φ : Ω →+* ℂ) (t : Fin (n + 1) × Fin (N + 1) → ℂ) :
    eval₂ φ (fun q : Fin n × {j // j ≠ j0} => t (q.1.succ, q.2.1)) (pdet e a) =
      (Matrix.of fun i k : Fin n => ∑ j : {j // j ≠ j0}, t (i.succ, j.1) * φ (a j (e k))).det := by
  classical
  rw [pdet, ← coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext i k
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
