-- Prove2me | solution 1 for Nikodym.LowerBound.choose_le_jetDim_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:16:01.081244+00:00
-- url     : https://prove2.me/submissions/86f5c6d6-31a6-4bd6-88ed-5dbe70271faa

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Theorems.hex_f4.hex_cb.Thm_Nikodym_LowerBound_choose_le_jetDim_origin
import Theorems.hex_f9.hex_d7.Thm_Nikodym_LowerBound_quotDim_comap_translate
import Theorems.hex_db.hex_84.Thm_Nikodym_LowerBound_comap_translate_le_idealOfVars
import Theorems.hex_2d.hex_c9.Thm_Nikodym_LowerBound_jetDim_eq_jetDim_comap_translate

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (x : Fin d → K) (hx : I ≤ pointIdeal x) {r : ℕ} (hr : 1 ≤ r) :
    (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r := by
  haveI : (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)).IsPrime :=
    Ideal.IsPrime.comap _
  rw [jetDim_eq_jetDim_comap_translate, ← quotDim_comap_translate I x]
  exact choose_le_jetDim_origin _ (comap_translate_le_idealOfVars I x hx) hr
end Nikodym.LowerBound
