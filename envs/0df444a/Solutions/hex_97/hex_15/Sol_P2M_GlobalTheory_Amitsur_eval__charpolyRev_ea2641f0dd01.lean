-- Prove2me | solution 1 for P2M_GlobalTheory_Amitsur_eval__charpolyRev_ea2641f0dd01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:07:11.448204+00:00
-- url     : https://prove2.me/submissions/d18a9f91-49a4-439e-a328-6d8b8d6eaa39

import Mathlib
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemOfCharpolyCoeffMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
open GlobalTheory.Amitsur
open Matrix Polynomial
namespace GlobalTheory.Amitsur
theorem _root_.solution {R A ι : Type*} [CommRing R] [CommRing A] [Fintype ι] [DecidableEq ι]
    (φ : R →+* A) (u : A) (s : Matrix ι ι R) :
    (1 - u • s.map φ).det = s.charpolyRev.eval₂ φ u := by
  rw [← coe_eval₂RingHom, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring
end GlobalTheory.Amitsur
