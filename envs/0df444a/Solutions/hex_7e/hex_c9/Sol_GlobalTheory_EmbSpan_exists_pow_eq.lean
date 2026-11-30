-- Prove2me | solution 1 for GlobalTheory.EmbSpan.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:41.456257+00:00
-- url     : https://prove2.me/submissions/f5645306-7fcf-4891-bb00-b1a18f9f494b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbSpan
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.EmbSpan
theorem _root_.solution {G : Type} [CommGroup G] {r N u v : ℕ} (hN : N = u * v) (hN0 : N ≠ 0) (p : Fin r → G)
    (hp : ∀ i, p i ^ N = 1) (hb : ∀ y : G, y ^ N = 1 → ∃! c : Fin r → ZMod N, ∏ i, p i ^ (c i).val = y)
    (y : G) (hy : y ^ u = 1) : ∃ a : Fin r → ZMod N, (∏ i, p i ^ (a i).val) ^ v = y := by
  have : NeZero N := ⟨hN0⟩
  have hu : u ≠ 0 := fun h => hN0 (by rw [hN, h, zero_mul])
  obtain ⟨c, hc, -⟩ := hb y (by rw [hN, pow_mul, hy, one_pow])
  have h0 : (fun i => (((c i).val * u : ℕ) : ZMod N)) = 0 := by
    refine (hb 1 (one_pow _)).unique ?_ (by simp)
    rw [← hy, ← hc, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ (hp i), pow_mul]
  have hd : ∀ i, v ∣ (c i).val := fun i => by
    have := (ZMod.natCast_eq_zero_iff _ _).1 (congrFun h0 i)
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hu)
      ((dvd_of_eq (hN.trans (mul_comm u v)).symm).trans this)
  refine ⟨fun i => (((c i).val / v : ℕ) : ZMod N), ?_⟩
  rw [← hc, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ (hp i), ← pow_mul, Nat.div_mul_cancel (hd i)]
end GlobalTheory.EmbSpan
