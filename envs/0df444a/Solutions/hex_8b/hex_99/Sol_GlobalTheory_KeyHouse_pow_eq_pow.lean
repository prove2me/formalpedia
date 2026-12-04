-- Prove2me | solution 1 for GlobalTheory.KeyHouse.pow_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:34.248899+00:00
-- url     : https://prove2.me/submissions/0fe23d1b-8dad-4cf1-a7c8-875db689ffa5

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedKeyInvariantRuleCharZeroStatement
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleExistsOfAlgebraicInvariants
import Theorems.hex_d5.hex_ad.Thm_GlobalTheory_KeyHouse_nonempty_ringHom_complex
import Theorems.hex_2c.hex_59.Thm_GlobalTheory_KeyHouse_g_eq_of_keyPB
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_02.hex_63.Thm_GlobalTheory_KeyNormalExists_exists_normalAt
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyHouse
namespace GlobalTheory.KeyHouse
theorem _root_.solution (hU : ThetaUnifAV) (hD : KeyDesc) {g n n' M M' : ℕ}
    {κ κ' : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ} (h : KaRuleK g n M κ) (h' : KaRuleK g n' M' κ')
    (hn : NormalValue g n κ) (hn' : NormalValue g n' κ') (K : Type) [Field K] [CharZero K] (x : KeyIn K)
    (hx : x.P.g = g) : (κ K x : K) ^ n' = (κ' K x : K) ^ n := by
  obtain ⟨K₀, x₀, hK₀, hx₀⟩ := hD K x
  have hg₀ : x₀.P.g = g := (g_eq_of_keyPB hx₀).symm.trans hx
  obtain ⟨σ⟩ := nonempty_ringHom_complex K₀
  obtain ⟨y, hy⟩ := exists_keyPB_ring x₀ σ
  have hgy : y.P.g = g := (g_eq_of_keyPB hy).trans hg₀
  obtain ⟨⟨τ, Mx, a, b, c, hab, hc, hM, hN⟩, -⟩ := KeyNormalExists.exists_normalAt hU y
  have e : (κ ℂ y : ℂ) ^ n' = (κ' ℂ y : ℂ) ^ n := by
    rw [hn y τ Mx a b c hgy hab hc hM hN, hn' y τ Mx a b c hgy hab hc hM hN, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h.2.1 K₀ ℂ σ x₀ y hg₀ hy, h'.2.1 K₀ ℂ σ x₀ y hg₀ hy, ← map_pow, ← map_pow] at e
  rw [h.2.1 K₀ K _ x₀ x hg₀ hx₀, h'.2.1 K₀ K _ x₀ x hg₀ hx₀, ← map_pow, ← map_pow, σ.injective e]
end GlobalTheory.KeyHouse
