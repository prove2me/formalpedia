-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_eq_zero_of_jets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:55:32.693705+00:00
-- url     : https://prove2.me/submissions/5a9b732c-5912-408b-9f01-818d4919b48c

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_2f.hex_ea.Thm_Nikodym_LowerBound_eq_zero_of_dvd_nonzero
import Theorems.hex_2b.hex_39.Thm_Nikodym_LowerBound_dvd_lineRes_of_mem_jetIdeal_liftPt
import Theorems.hex_8e.hex_64.Thm_Nikodym_LowerBound_natDegree_lineRes_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → F) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ) {g : MvPolynomial (Fin d) K}
    (hdeg : g.totalDegree ≤ r * (Fintype.card F - 1) - 1)
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    lineRes (liftPt b) (liftPt v) g = 0 := by
  refine eq_zero_of_dvd_nonzero r ?_ fun a ha ↦
    dvd_lineRes_of_mem_jetIdeal_liftPt b v a hI r (hg a ha)
  refine (natDegree_lineRes_le (liftPt b) (liftPt v) g).trans_lt ?_
  omega
end Nikodym.LowerBound
