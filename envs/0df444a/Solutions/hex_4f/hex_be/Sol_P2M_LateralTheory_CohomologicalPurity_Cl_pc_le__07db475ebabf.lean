-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:24.018805+00:00
-- url     : https://prove2.me/submissions/26adc111-9dc3-44b4-82f7-69bef7455d44

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (p : Pc U) : p.j.opensRange.ι ⁻¹ᵁ U ≤ p.j.isoOpensRange.inv ⁻¹ᵁ p.V := by
  rw [p.hV]
  intro y hy
  change (p.j.isoOpensRange.inv ≫ p.j) y ∈ U
  rw [Scheme.Hom.isoOpensRange_inv_comp]; exact hy
end LateralTheory.CohomologicalPurity.Cl
