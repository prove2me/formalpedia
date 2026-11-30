-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_pi_jetSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:59.331866+00:00
-- url     : https://prove2.me/submissions/32d02313-8d27-4396-9387-6e216a3dbe94

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution :
    Module.finrank K (∀ x : Fin d → F, JetSpace I (liftPt x) r) =
      ∑ x : Fin d → F, jetDim I (liftPt x) r :=
  Module.finrank_pi_fintype K
end Nikodym.LowerBound
