-- Prove2me | solution 1 for Nikodym.Scaffold.abs_sub_prefixSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:44:28.490158+00:00
-- url     : https://prove2.me/submissions/12e65eb8-2449-4574-92db-756100c7ae41

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_9a.hex_97.Thm_Nikodym_Scaffold_abs_prefixSum_le
import Theorems.hex_93.hex_d9.Thm_Nikodym_Scaffold_box_sub


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w' i - prefixSum n q k w i)| ≤
      2 * ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
  have := box_sub (fun ε ↦ abs_prefixSum_le S hq hρ hw' i ε)
    (fun ε ↦ abs_prefixSum_le S hq hρ hw i ε) ε
  linarith
end Nikodym.Scaffold
