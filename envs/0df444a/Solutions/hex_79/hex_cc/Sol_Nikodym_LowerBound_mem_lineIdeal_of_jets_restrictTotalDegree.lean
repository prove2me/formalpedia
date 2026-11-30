-- Prove2me | solution 1 for Nikodym.LowerBound.mem_lineIdeal_of_jets_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:12:08.592215+00:00
-- url     : https://prove2.me/submissions/08cc6856-ed4a-45f9-bf8a-2f8983c2ea8f

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_2c.hex_62.Thm_Nikodym_LowerBound_lineRes_eq_zero_of_jets_restrictTotalDegree
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → F)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ)
    {g : MvPolynomial (Fin d) K}
    (hdeg : g ∈ restrictTotalDegree (Fin d) K (r * (Fintype.card F - 1) - 1))
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    g ∈ lineIdeal (liftPt b) (liftPt v) :=
  mem_lineIdeal.mpr (lineRes_eq_zero_of_jets_restrictTotalDegree b v hI r hdeg hr hg)
end Nikodym.LowerBound
