-- Prove2me | solution 1 for GlobalTheory.TorusTateLie.exists_tate_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:18.844268+00:00
-- url     : https://prove2.me/submissions/e236c22f-a4b8-405f-a0df-8482faaf985c

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_TorusTateLie_evalChar_gm
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_TorusTateLie_gm_ext
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_GmPoints_unitOf_bijective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateTest GlobalTheory.PDiv GlobalTheory.SplitTorusPow
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusTateLie
variable (C : Type) [Field C] {O : Type} [CommRing O] [Algebra O C] {X : Type} [AddCommGroup X]
variable {C} {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorusTateLie
theorem _root_.solution {v : Valuation C ℝ≥0} (hv : v.Integers O) (ε : Tate p Cˣ) :
    ∃ ζ : Tate p (specO O O ⟶ GmO O), Tate.map p (evalChar C (ULift.up (1 : ℤ))) ζ = ε := by
  have h1 : ∀ n, ∃ w : specO O O ⟶ GmO O, evalChar C (ULift.up (1 : ℤ)) w = ε.lev n := fun n => by
    have hN : p ^ n ≠ 0 := Nat.one_le_iff_ne_zero.1 (one_le_ppow p n)
    have h : ((ε.lev n : Cˣ) : C) ^ p ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ε.lev_pow, Units.val_one]
    obtain ⟨z, hz⟩ := hv.exists_of_le_one (r := (ε.lev n : C))
      ((pow_le_one_iff_of_nonneg zero_le hN).1
        (show v (ε.lev n : C) ^ p ^ n ≤ 1 by rw [← map_pow, h, map_one]))
    obtain ⟨w, hw⟩ := (GmPoints.unitOf_bijective (O := O) (R := O)).2
      (Units.ofPowEqOne z _ (hv.hom_inj (by rw [map_pow, hz, h, map_one])) hN)
    exact ⟨w, Units.ext (by rw [evalChar_gm, hw, Units.val_ofPowEqOne, hz])⟩
  choose w hw using h1
  refine ⟨Tate.mk w fun n => ⟨gm_ext C hv.hom_inj ?_, gm_ext C hv.hom_inj ?_⟩, Tate.ext hw⟩
  · rw [map_pow, hw, ε.lev_pow, map_one]
  · rw [map_pow, hw, hw, ε.lev_succ]
end GlobalTheory.TorusTateLie
