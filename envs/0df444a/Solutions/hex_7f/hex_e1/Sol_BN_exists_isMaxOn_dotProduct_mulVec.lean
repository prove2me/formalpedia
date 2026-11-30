-- Prove2me | solution 1 for BN.exists_isMaxOn_dotProduct_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:02:13.111132+00:00
-- url     : https://prove2.me/submissions/d810e991-ad48-4356-9fbd-a848b0cbffa3

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_27.hex_4b.Thm_BN_isCompact_l2Sphere
import Theorems.hex_1b.hex_02.Thm_BN_l2Sphere_nonempty
import Theorems.hex_e9.hex_1e.Thm_BN_continuous_dotProduct_mulVec

set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution (_hB : B.IsHermitian) [Nonempty n] :
    ∃ u, u ∈ l2Sphere ∧ IsMaxOn (fun x : n → ℝ => x ⬝ᵥ B *ᵥ x) l2Sphere u :=
  isCompact_l2Sphere.exists_isMaxOn l2Sphere_nonempty
    continuous_dotProduct_mulVec.continuousOn
end BN
