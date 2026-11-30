-- Prove2me | solution 1 for Nikodym.LowerBound.sum_minimalPrimes_sup_map_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:50:24.833171+00:00
-- url     : https://prove2.me/submissions/5e7c80c8-178a-406c-9aab-74a6cbc981d9

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_87.hex_7f.Thm_Nikodym_LowerBound_toFinset_minimalPrimes_sup_map_ratFunc
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup
import Theorems.hex_51.hex_52.Thm_Nikodym_LowerBound_map_injective


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K))
    (g : MvPolynomial (Fin d) K) (φ : Ideal (MvPolynomial (Fin d) (RatFunc K)) → ℕ) :
    ∑ J ∈ (finite_minimalPrimes_sup (RatFunc K) (I.map ι) (ι g)).toFinset, φ J =
      ∑ J ∈ (finite_minimalPrimes_sup K I g).toFinset, φ (J.map ι) := by
  rw [toFinset_minimalPrimes_sup_map_ratFunc]
  exact Finset.sum_image fun _ _ _ _ h ↦ map_injective h
end Nikodym.LowerBound
