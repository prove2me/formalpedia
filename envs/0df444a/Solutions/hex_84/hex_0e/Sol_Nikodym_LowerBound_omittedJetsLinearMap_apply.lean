-- Prove2me | solution 1 for Nikodym.LowerBound.omittedJetsLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:42.310065+00:00
-- url     : https://prove2.me/submissions/f7368677-7028-4e01-89b8-cbb7d1b79ca9

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
omit [Fintype F]
namespace Nikodym.LowerBound
theorem _root_.solution (v : restrictionSpace I T) (x : {x : Fin d → F // x ∉ B₀}) :
    omittedJetsLinearMap I r B₀ T v x =
      gridJetsLinearMap I r (v : MvPolynomial (Fin d) K ⧸ I) x.1 :=
  rfl
end Nikodym.LowerBound
