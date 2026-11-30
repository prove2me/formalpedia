-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProIso.congr_of_map_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:14.308017+00:00
-- url     : https://prove2.me/submissions/93a4f5d1-a484-4358-820e-3999748fa52f

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_0b.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSectionLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] {L L' : Type} [AddCommGroup L] [Module O L] [AddCommGroup L']
  [Module O L'] {B : LinearMap.BilinForm ℤ L} {B' : LinearMap.BilinForm ℤ L'}
namespace GlobalTheory.CompanionTheory.Ar
namespace ProIso
theorem _root_.solution (f : ProIso O B B') {n : ℕ} (hn : 0 < n) {x x' : L} {e : L'}
    (h : f.a n x = f.a n x' + n • e) : ∃ d, x = x' + n • d := by
  obtain ⟨d, hd⟩ := (f.inj n hn (x - x')).1 ⟨e, by rw [map_sub, h]; abel⟩
  exact ⟨d, by rw [← hd]; abel⟩
end ProIso
end GlobalTheory.CompanionTheory.Ar
