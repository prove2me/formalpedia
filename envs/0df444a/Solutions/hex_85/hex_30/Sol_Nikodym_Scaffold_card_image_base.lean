-- Prove2me | solution 1 for Nikodym.Scaffold.card_image_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:55:45.245667+00:00
-- url     : https://prove2.me/submissions/849a97f8-24cc-4a40-89e7-0d37c78f28ed

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_00.hex_a4.Thm_Nikodym_Scaffold_card_image_base_of_subset

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) :
    ((digitSpace S n q k ρ).image (base n q k)).card = (digitSpace S n q k ρ).card :=
  card_image_base_of_subset S hρ' hq Finset.Subset.rfl
end Nikodym.Scaffold
