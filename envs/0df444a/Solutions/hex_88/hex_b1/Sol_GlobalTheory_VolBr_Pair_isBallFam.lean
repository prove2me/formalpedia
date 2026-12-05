-- Prove2me | solution 1 for GlobalTheory.VolBr.Pair.isBallFam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:47:54.242409+00:00
-- url     : https://prove2.me/submissions/605be965-736b-4fe7-8f02-9b823af1f827

import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_67.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBalls
import Theorems.hex_dc.hex_b9.Thm_GlobalTheory_VolBr_BallFam_Pair_nu_nsmul
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_VolBr_BallFam_Pair_nu_sub
import Theorems.hex_bb.hex_68.Thm_GlobalTheory_VolBr_BallFam_Pair_nu_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
set_option autoImplicit false
noncomputable section
open GlobalTheory.VolBr.BallFam
theorem solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (P : Pair p), ∀ a b : ℤ, IsBallFam (P.H a b) (P.Bl a b) := by
  intro k _ X _ p P a b
  exact {
    subset := fun r f hf => hf.1
    zero_mem := fun r hr => ⟨zero_mem _, fun σ y => by rw [Pair.nu_zero]; exact hr⟩
    sub_mem := fun r r' f g hf hg => ⟨sub_mem hf.1 hg.1, fun σ y =>
      (Pair.nu_sub P a b hf.1 hg.1 σ y).trans (add_le_add (hf.2 σ y) (hg.2 σ y))⟩
    nsmul_iff := fun n r f hn hf => by
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [VolBr.Pair.Bl, Set.mem_setOf_eq, Pair.nu_nsmul P a b hf, mul_le_mul_iff_right₀ h0,
        and_iff_right (nsmul_mem hf n), and_iff_right hf] }
