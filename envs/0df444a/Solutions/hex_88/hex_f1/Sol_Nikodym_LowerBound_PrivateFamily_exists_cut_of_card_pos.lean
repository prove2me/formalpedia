-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.exists_cut_of_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:02:08.852352+00:00
-- url     : https://prove2.me/submissions/38e1b889-7371-4eda-a2f0-1b2ce349c6ae

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Theorems.hex_04.hex_ec.Thm_Nikodym_LowerBound_PrivateFamily_exists_cut

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) (hE : 0 < Fintype.card E) {r : ℕ}
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ Fintype.card F)
    (hL : 8 * d ^ 2 * (degree I * Fintype.card F ^ quotDim I) < r * Fintype.card E) :
    ∃ g : MvPolynomial (Fin d) K, g ∉ I ∧ g.totalDegree ≤ r * (Fintype.card F - 1) - 1 ∧
      (∀ e, g ∈ P.lineIdeal (K := K) e) ∧ I ⊔ Ideal.span {g} ≠ ⊤ :=
  haveI : Nonempty E := Fintype.card_pos_iff.mp hE
  P.exists_cut H hI hd hk hIP hr hrq hL
end Nikodym.LowerBound.PrivateFamily
