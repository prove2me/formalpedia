-- Prove2me | solution 1 for GlobalTheory.TopMinorWedge.herm_cmp_wedge_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:06:51.727161+00:00
-- url     : https://prove2.me/submissions/e502bf47-fe0d-4dbf-8ffa-a3320bd67e38

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_TopMinorWedge_cmp_mulVec_wedge
import Theorems.hex_e8.hex_79.Thm_GlobalTheory_TopMinorWedge_star_wedge_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.TopMinorWedge
namespace GlobalTheory.TopMinorWedge
theorem _root_.solution : ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r),
    Formalism.QuantumDeterminants.herm (cmp (r + 1) (Formalism.QuantumDeterminants.Hpk k r)) (cmp (r + 1) g *ᵥ wedge (Formalism.QuantumDeterminants.fvec k r z'))
      (wedge (Formalism.QuantumDeterminants.fvec k r z)) = (Formalism.QuantumDeterminants.Zhat k r z z' g).det := by
  intro k r z z' g
  rw [Formalism.QuantumDeterminants.herm, cmp_mulVec_wedge, cmp_mulVec_wedge, star_wedge_dot]
  rfl
end GlobalTheory.TopMinorWedge
