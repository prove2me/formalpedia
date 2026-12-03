-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.HW.kset_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:48.199433+00:00
-- url     : https://prove2.me/submissions/07be13be-8322-4086-9697-ce83039d5a62

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_89.hex_c6.Thm_P2M_Formalism_L2_SG_Pf_IdBlocks2_HW_jm_allPos__3cbf24085a59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
variable {k : ℕ} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
namespace Formalism.L2.SG.Pf.IdBlocks2.HW
theorem _root_.solution {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos k)) :
    gᴴ ∈ Formalism.REAL.Kset (allPos k) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff'.mp hg.1
    rwa [Matrix.star_eq_conjTranspose] at h
  · rw [jm_allPos', Matrix.mul_one, Matrix.one_mul]
end Formalism.L2.SG.Pf.IdBlocks2.HW
