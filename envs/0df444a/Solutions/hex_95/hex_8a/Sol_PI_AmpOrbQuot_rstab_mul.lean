-- Prove2me | solution 1 for PI.AmpOrbQuot.rstab_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:52:12.993565+00:00
-- url     : https://prove2.me/submissions/ba765501-96b8-44df-89e3-b95a1a4f1458

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_3c.hex_b0.Thm_PI_AmpOrbQuot_nset_mul
import Theorems.hex_6d.hex_fb.Thm_PI_AmpOrbQuot_conj_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ RStab k r g) (hb : b ∈ RStab k r g) : a * b ∈ RStab k r g := ⟨nset_mul ha.1 hb.1, by rw [conj_mul hg]; exact nset_mul ha.2 hb.2⟩
end PI.AmpOrbQuot
