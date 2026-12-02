-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ringEquiv_pow_apply_symm_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:35:58.815511+00:00
-- url     : https://prove2.me/submissions/bba3da26-ef32-4e9f-a863-986a1f8375c5

import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
omit [CharP R p] [PerfectRing R p]
theorem _root_.solution {S : Type*} [Semiring S] (f : S ≃+* S) (n : ℕ)
    (y : S) : (f ^ n) ((f.symm ^ n) y) = y  := by
  first
    | (simp; exact Function.RightInverse.iterate f.right_inv n y)
    | exact Function.RightInverse.iterate f.right_inv n y
    | (rw [show f.symm = f⁻¹ from rfl, ← inv_pow]; exact (f ^ n).apply_symm_apply y)

