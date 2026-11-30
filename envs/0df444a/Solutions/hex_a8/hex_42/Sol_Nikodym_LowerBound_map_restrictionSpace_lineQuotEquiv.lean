-- Prove2me | solution 1 for Nikodym.LowerBound.map_restrictionSpace_lineQuotEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:38:37.069368+00:00
-- url     : https://prove2.me/submissions/1337a494-b5a8-4806-a232-40271f0a8ee8

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_e4.hex_e6.Thm_Nikodym_LowerBound_map_lineRes_restrictTotalDegree

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    (restrictionSpace (lineIdeal b v) t).map
        ((lineQuotEquiv b hv).toLinearEquiv : MvPolynomial (Fin d) K ⧸ lineIdeal b v →ₗ[K]
          Polynomial K) =
      Polynomial.degreeLT K (t + 1) := by
  rw [restrictionSpace, ← Submodule.map_comp, ← map_lineRes_restrictTotalDegree b hv t]
  rfl
end Nikodym.LowerBound
