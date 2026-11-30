-- Prove2me | solution 1 for GlobalTheory.norm_ratCast_padicComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:28:56.560829+00:00
-- url     : https://prove2.me/submissions/40dab6f1-4fa1-4059-b9b3-96b807674a6e

import Mathlib
import Definitions.hex_7e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ‖(q : ℂ_[p])‖ = padicNorm p q := by
  have h := PadicComplex.norm_extends' p (q : ℚ_[p])
  rw [Padic.eq_padicNorm] at h
  rw [← h]
  congr 1
  rw [map_ratCast]
  exact (map_ratCast (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]) q).symm
end GlobalTheory
