-- Prove2me | solution 1 for GlobalTheory.associated_of_pow_associated_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:40:58.044788+00:00
-- url     : https://prove2.me/submissions/82394a78-a105-4044-97a9-4ffbd4266c6b

import Mathlib
import Definitions.hex_b4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {W : Type} [CommRing W] [IsDomain W] {ϖ x : W}
    (hϖ : Irreducible ϖ) {j : ℕ} (hj : 1 ≤ j) (h : Associated (x ^ j) ϖ) : Associated x ϖ := by
  have hirr : Irreducible (x ^ j) := h.symm.irreducible hϖ
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases m with _ | m
  · simpa using h
  · exfalso
    rw [pow_succ] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have hx : IsUnit x := isUnit_of_dvd_unit (dvd_pow_self x (Nat.succ_ne_zero m)) hu
      exact hirr.not_isUnit (hu.mul hx)
    · exact hirr.not_isUnit ((hu.pow (m + 1)).mul hu)
end GlobalTheory
