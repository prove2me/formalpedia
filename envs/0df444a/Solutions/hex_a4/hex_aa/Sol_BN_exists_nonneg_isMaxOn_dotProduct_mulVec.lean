-- Prove2me | solution 1 for BN.exists_nonneg_isMaxOn_dotProduct_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:37.06444+00:00
-- url     : https://prove2.me/submissions/16719a5c-63f7-45c4-b219-b96413287e4a

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_82.hex_20.Thm_BN_dotProduct_mulVec_le_abs
import Theorems.hex_7f.hex_e1.Thm_BN_exists_isMaxOn_dotProduct_mulVec
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hB : B.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B i j) [Nonempty n] :
    ∃ u, u ∈ l2Sphere ∧ (∀ i, 0 ≤ u i) ∧
      IsMaxOn (fun x : n → ℝ => x ⬝ᵥ B *ᵥ x) l2Sphere u := by
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_dotProduct_mulVec hB
  refine ⟨|u|, ?_, fun i => abs_nonneg _, ?_⟩
  · simpa [l2Sphere, sq_abs] using hu
  · intro y hy
    exact (hmax hy).trans (dotProduct_mulVec_le_abs hnn u)
end BN
