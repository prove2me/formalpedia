-- Prove2me | solution 1 for Nikodym.LowerBound.map_mem_minimalPrimes_map_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:23:31.862933+00:00
-- url     : https://prove2.me/submissions/a7f76008-61ed-4ca9-8144-ab1b4204963c

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_f1.hex_08.Thm_Nikodym_LowerBound_comap_map_eq_self
import Theorems.hex_b3.hex_29.Thm_Nikodym_LowerBound_isPrime_map_ratFunc


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution {I J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ I.minimalPrimes) : J.map ι ∈ (I.map ι).minimalPrimes := by
  haveI : J.IsPrime := hJ.1.1
  refine ⟨⟨isPrime_map_ratFunc J, Ideal.map_mono hJ.1.2⟩, fun q hq hqJ ↦ ?_⟩
  haveI : q.IsPrime := hq.1
  have h1 : I ≤ q.comap ι := Ideal.map_le_iff_le_comap.mp hq.2
  have h2 : q.comap ι ≤ J := by
    have h := Ideal.comap_mono (f := ι) hqJ
    rwa [comap_map_eq_self] at h
  have hJ' : Minimal (fun q ↦ q.IsPrime ∧ I ≤ q) J := hJ
  have h3 : q.comap ι = J := hJ'.eq_of_le ⟨Ideal.comap_isPrime ι q, h1⟩ h2
  calc J.map ι = (q.comap ι).map ι := by rw [h3]
    _ ≤ q := Ideal.map_comap_le
end Nikodym.LowerBound
