-- Prove2me | solution 1 for GlobalTheory.VertForm.add_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:52:13.209618+00:00
-- url     : https://prove2.me/submissions/872f7a40-11df-4161-9311-756873e32a1f

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.Mean4O
open scoped NNReal
open GlobalTheory GlobalTheory.VertForm
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : ℕ}
variable {num : Form E D} {G : Set E}
namespace GlobalTheory.VertForm
theorem _root_.solution {x y : E} (hx : x ∈ cone num G) (hy : y ∈ cone num G) : x + y ∈ cone num G := by
  obtain ⟨z, hz, h⟩ := hx
  obtain ⟨w, hw, h'⟩ := hy
  exact ⟨z + w, add_mem hz hw, by rw [add_sub_add_comm]; exact add_mem h h'⟩
end GlobalTheory.VertForm
