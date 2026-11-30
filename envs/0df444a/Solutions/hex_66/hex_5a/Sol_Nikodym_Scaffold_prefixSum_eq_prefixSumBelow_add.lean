-- Prove2me | solution 1 for Nikodym.Scaffold.prefixSum_eq_prefixSumBelow_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:42:25.198068+00:00
-- url     : https://prove2.me/submissions/d7ff4155-9a5d-4912-8dc5-785ff24b7b17

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (w : Fin k → R) (i : Fin k) :
    prefixSum n q k w i = prefixSumBelow n q k w i + (D (radix n q k) i : R) * w i := by
  unfold prefixSum prefixSumBelow
  rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
end Nikodym.Scaffold
