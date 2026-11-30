-- Prove2me | solution 1 for Nikodym.LowerBound.exists_grid_jets_eq_liftPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:19.817513+00:00
-- url     : https://prove2.me/submissions/44ffc9bc-bf07-46ab-8906-5c48cff73f72

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Theorems.hex_3c.hex_18.Thm_Nikodym_LowerBound_exists_grid_jets_eq


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
omit [Fintype F]
namespace Nikodym.LowerBound
theorem _root_.solution [Finite F] (w : ∀ x : Fin d → F, JetSpace I (liftPt x) r) :
    ∃ f : MvPolynomial (Fin d) K, ∀ x : Fin d → F,
      Ideal.Quotient.mk (jetIdeal I (liftPt x) r) f = w x :=
  exists_grid_jets_eq I r w
end Nikodym.LowerBound
