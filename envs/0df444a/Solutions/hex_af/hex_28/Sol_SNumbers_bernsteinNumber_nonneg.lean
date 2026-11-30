-- Prove2me | solution 1 for SNumbers.bernsteinNumber_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T03:41:34.661925+00:00
-- url     : https://prove2.me/submissions/e202dcac-6146-45e2-a100-29937f93afb0

module
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
public import Definitions.hex_2f.hex_e2.Def_SNumbers_Injectivity
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Theorems.hex_38.hex_8a.Thm_SNumbers_gainOnSubspace_nonneg

set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
namespace SNumbers
theorem _root_.solution (S : X →L[𝕜] Y) (n : ℕ) :
    0 ≤ bernsteinNumber S n :=
  Real.sSup_nonneg <| by rintro _ ⟨M, _, rfl⟩; exact gainOnSubspace_nonneg S M
end SNumbers
