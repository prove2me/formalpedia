-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:11.594677+00:00
-- url     : https://prove2.me/submissions/c2c6d5f3-988c-4d19-9ba0-4ff1bd4f0127

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {R : Type*} [CommRing R] {P : ℕ → Type*} [∀ b, AddCommGroup (P b)] [∀ b, Module R (P b)]
  {Q : ℕ → Type*} [∀ b, AddCommGroup (Q b)] [∀ b, Module R (Q b)]
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution (t : ∀ b, P (b + 1) →ₗ[R] P b) (s : ∀ b, Q (b + 1) →ₗ[R] Q b)
    (f : ∀ b, P b →ₗ[R] Q b) (h : ∀ b x, s b (f (b + 1) x) = f b (t b x)) (b : ℕ) (x : towerLim t) :
    towerProj s b (towerMap t s f h x) = f b (towerProj t b x) := rfl
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
