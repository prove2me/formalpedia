-- Prove2me | solution 1 for GlobalTheory.ThetaCoset.exists_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:25.27878+00:00
-- url     : https://prove2.me/submissions/36d1bb2b-2121-440a-8f1b-53915a59124d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Theorems.hex_87.hex_46.Thm_GlobalTheory_ThetaCoset_exists_eq_smul
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoset
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
namespace GlobalTheory.ThetaCoset
theorem _root_.solution {G : Type} [CommGroup G] {r N n : ℕ} (hN : N ≠ 0) (hn : n ∣ N) (p : Fin r → G)
    (hp : ∀ i, p i ^ (N ^ 2) = 1)
    (hb : ∀ y : G, y ^ (N ^ 2) = 1 → ∃! c : Fin r → ZMod (N ^ 2), ∏ i, p i ^ (c i).val = y)
    (a : Fin r → ZMod (N ^ 2)) {z : G} (hz : z ^ n = 1) :
    ∃ c : Fin r → ZMod (N ^ 2), (∏ i, p i ^ ((a + (N / n) • c) i).val) ^ N = (∏ i, p i ^ (a i).val) ^ N * z := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN⟩
  let f : (Fin r → ZMod (N ^ 2)) → G := fun c => ∏ i, p i ^ (c i).val
  have f₀ : f 0 = 1 := Finset.prod_eq_one fun i _ => by rw [Pi.zero_apply, ZMod.val_zero, pow_zero]
  have fa : ∀ c d, f (c + d) = f c * f d := fun c d => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (hp i), pow_add]
  have fs : ∀ (m : ℕ) c, f (m • c) = f c ^ m := fun m c => by
    induction m with
    | zero => rw [zero_smul, f₀, pow_zero]
    | succ m ih => rw [succ_nsmul, fa, ih, pow_succ]
  obtain ⟨c₀, hc₀, -⟩ := hb z (by
    obtain ⟨m, hm⟩ := hn.trans (dvd_pow_self N two_ne_zero)
    rw [hm, pow_mul, hz, one_pow])
  replace hc₀ : f c₀ = z := hc₀
  have h₁ : n • c₀ = 0 := (hb 1 (one_pow _)).unique ((fs n c₀).trans (by rw [hc₀, hz])) f₀
  choose d hd using fun i => exists_eq_smul hN hn (congrFun h₁ i)
  refine ⟨d, ?_⟩
  change f _ ^ N = f a ^ N * z
  rw [fa, mul_pow, ← fs N (_ • d), ← hc₀]
  exact congrArg (fun c => _ * f c) (funext hd)
end GlobalTheory.ThetaCoset
