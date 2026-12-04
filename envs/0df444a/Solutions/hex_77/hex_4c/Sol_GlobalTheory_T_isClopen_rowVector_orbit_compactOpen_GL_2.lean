-- Prove2me | solution 2 for GlobalTheory.T.isClopen_rowVector_orbit_compactOpen_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:08.960389+00:00
-- url     : https://prove2.me/submissions/382a8d1d-1092-48e6-963c-baa45d8545c8

import Mathlib
import Definitions.hex_f0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGL
import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_d5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGLStatement
import Theorems.hex_19.hex_64.Thm_GlobalTheory_JSW_Orbit_isClopen_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [NormedField F] {n : ℕ} (B : Subgroup (GL (Fin n) F)), IsCompact (B : Set (GL (Fin n) F)) → IsOpen (B : Set (GL (Fin n) F)) → ∀ r₀ : Fin n → F, r₀ ≠ 0 → IsClopen {r : Fin n → F | ∃ b ∈ B, r = r₀ ᵥ* (b : Matrix (Fin n) (Fin n) F)} := by
  first | exact @GlobalTheory.JSW.Orbit.isClopen_orbit | exact GlobalTheory.JSW.Orbit.isClopen_orbit | (intros; apply GlobalTheory.JSW.Orbit.isClopen_orbit <;> assumption)
end _root_.GlobalTheory.T
