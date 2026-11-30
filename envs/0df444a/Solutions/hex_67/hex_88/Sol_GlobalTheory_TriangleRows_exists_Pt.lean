-- Prove2me | solution 1 for GlobalTheory.TriangleRows.exists_Pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:08.200132+00:00
-- url     : https://prove2.me/submissions/e4a3891b-49cc-4367-96ea-8de687ec4dbf

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_ac.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaledStatement
import Definitions.hex_33.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLatticeStatement
import Definitions.hex_c6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDiagonalDataOfSelfDualNeighbourTriple
import Theorems.hex_e9.hex_98.Thm_GlobalTheory_T_thetaLattice_image_rationalHomLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TriangleRows
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {n : ℕ}
namespace GlobalTheory.TriangleRows
theorem _root_.solution {δ : ℂ} (hδ : δ ≠ 0) {N N' : ℕ} {L : Lat D N} {v : VC D N N'}
    (hv : v ∈ La D (tor0 D cc δ) L (stdL D N')) : ∃ z, v = Pt D cc δ N N' z := by
  obtain ⟨w, -, e⟩ := ((GlobalTheory.T.thetaLattice_image_rationalHomLattice D cc δ hδ N N').2.1 L _ v).1 hv
  exact ⟨w, e⟩
end GlobalTheory.TriangleRows
