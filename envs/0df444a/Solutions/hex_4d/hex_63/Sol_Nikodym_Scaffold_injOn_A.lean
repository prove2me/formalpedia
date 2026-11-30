-- Prove2me | solution 1 for Nikodym.Scaffold.injOn_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:43:01.950622+00:00
-- url     : https://prove2.me/submissions/fd50145c-f464-4df2-8066-d15c74fa54ac

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_14.hex_e6.Thm_Nikodym_Scaffold_one_le_M
import Theorems.hex_db.hex_e8.Thm_Nikodym_Scaffold_injOn_of_box

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hγ : γ = 1 / 10) {A : Finset R}
    (hA : A ⊆ S.boxFinset (γ * Params.M n q)) : Set.InjOn φ ↑A := by
  refine S.injOn_of_box hn hn1 hqF hq1 ?_ hA
  have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
  rw [hγ]
  linarith
end Nikodym.Scaffold
