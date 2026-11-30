-- Prove2me | solution 1 for Nikodym.LowerBound.height_eq_of_isMaximal_mvPolynomial_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:47:53.723248+00:00
-- url     : https://prove2.me/submissions/049b9a81-fd03-407c-b936-332d6a2a6c25

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]
namespace Nikodym.LowerBound
theorem _root_.solution :
    ∀ (s : ℕ) (𝔫 : Ideal (MvPolynomial (Fin s) K)), 𝔫.IsMaximal → 𝔫.height = s
  | 0, 𝔫, h => by
    haveI := h
    let e := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    have hmax : (𝔫.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    rcases Ideal.eq_bot_or_top (𝔫.map e) with h0 | h0
    · rw [← e.height_map 𝔫, h0, Ideal.height_bot]
      simp
    · exact absurd h0 hmax.ne_top
  | s + 1, 𝔫, h => by
    haveI := h
    let e := (MvPolynomial.finSuccEquiv K s).toRingEquiv
    haveI : (𝔫.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hmax : ((𝔫.map e).under (MvPolynomial (Fin s) K)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing (𝔫.map e)
    haveI := Ideal.over_under (A := MvPolynomial (Fin s) K) (𝔫.map e)
    rw [← e.height_map 𝔫, Polynomial.height_eq_height_add_one ((𝔫.map e).under _) (𝔫.map e),
      solution s _ hmax]
    push_cast
    rfl
end Nikodym.LowerBound
