-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.stmt_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:50.643191+00:00
-- url     : https://prove2.me/submissions/e1ca36f9-1c29-4410-91f1-61e58b799e72

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_3a.hex_c0.Thm_Formalism_MainNotions_flipTwoThree_exists_projection_estimate
import Theorems.hex_16.hex_89.Thm_Formalism_MainNotions_flipTwoThree_heckeValue_estimate_of_record_value
import Theorems.hex_32.hex_66.Thm_Formalism_MainNotions_flipTwoThree_propZ_second_holds
import Theorems.hex_3d.hex_97.Thm_Formalism_MainNotions_flipTwoThree_ramifiedLattice_of_chain_estimates
import Theorems.hex_4f.hex_ec.Thm_Formalism_MainNotions_flipTwoThree_classMap_estimate_of_partial
import Theorems.hex_18.hex_00.Thm_Formalism_MainNotions_flipTwoThree_baseChange_preserves_unitary_of
import Theorems.hex_6e.hex_19.Thm_Formalism_MainNotions_flipTwoThree_supBound_holds
import Theorems.hex_15.hex_c5.Thm_Formalism_MainNotions_flipTwoThree_opNorm_estimate_of_theta_mass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (C₀ C5 : ℝ) (h2 : 2 ≤ C₀) (Cn Cd Cper Cth : ℝ) : ∃ C1 C2 C4 C5' C6 : ℝ, ∀ (D : D7) (x : ℝ),
    max Cn 1 ≤ x → Open D C₀ C5 → Stmt D Cn Cd Cper Cth C1 C2 C4 C5' C6 x := by
  obtain ⟨C1, h1⟩ := baseChange_preserves_unitary_of C₀ h2 Cn
  obtain ⟨C2, hZ1⟩ := opNorm_estimate_of_theta_mass Cn Cd C1
  obtain ⟨CP, hP⟩ := exists_projection_estimate Cn
  obtain ⟨C4, h4⟩ := heckeValue_estimate_of_record_value Cn Cd Cper Cth C2 CP
  obtain ⟨C5', h5⟩ := ramifiedLattice_of_chain_estimates Cn
  obtain ⟨C6, h6⟩ := classMap_estimate_of_partial Cn C5
  refine ⟨C1, C2, C4, C5', C6, fun D x hx ⟨oM, o3, oa, ob⟩ ⟨a1, a2, _, _, a6, _⟩ => ?_⟩
  have p1 := h1 D x oM
  have p2 := hZ1 D x Cth a2 p1
  exact ⟨p1, p2, o3, h4 D x a1 a2 p2 (hP D x a6), h5 D x hx oa, h6 D x hx ob, supBound_holds D, propZ_second_holds⟩
end Formalism.MainNotions.flipTwoThree
