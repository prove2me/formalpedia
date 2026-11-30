-- Prove2me | solution 1 for Nikodym.Scaffold.injOn_base_B
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:13.523718+00:00
-- url     : https://prove2.me/submissions/f36c288b-c4d7-46df-936a-b495da6b12f8

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_33.hex_fb.Thm_Nikodym_Scaffold_eq_of_map_base_eq

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    Set.InjOn (φ ∘ base n q k) ↑B := fun _w hw _w' hw' h ↦
  S.eq_of_map_base_eq hn hn1 hqF hq1 hρ (hB hw) (hB hw') h
end Nikodym.Scaffold
